import XuGraph.Chapter01.Longest
import Mathlib.Data.ENat.Lattice

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}

namespace Chain

noncomputable def distance (R : E → V → V → Prop) (x y : V) : ℕ∞ :=
  ⨅ p : Chain R x y, (p.length : ℕ∞)

noncomputable def diameter (R : E → V → V → Prop) : ℕ∞ := ⨆ x, ⨆ y, distance R x y

def Shortest (p : Chain R x y) := p.Path ∧ (p.length : ℕ∞) = distance R x y

theorem distance_le (p : Chain R x y) : distance R x y ≤ p.length :=
  iInf_le _ p

theorem realized (h : Nonempty (Chain R x y)) :
    ∃ p : Chain R x y, (p.length : ℕ∞) = distance R x y :=
  csInf_mem (Set.range_nonempty_iff_nonempty.mpr h)

theorem distance_finite : distance R x y ≠ ⊤ ↔ Nonempty (Chain R x y) := by
  constructor
  · intro h
    by_contra empty
    apply h
    exact iInf_eq_top.mpr (fun p => (empty ⟨p⟩).elim)
  · intro h
    obtain ⟨p,e⟩ := realized h
    exact e ▸ ENat.coe_ne_top _

theorem distance_le_iff {n : ℕ} :
    distance R x y ≤ n ↔ ∃ p : Chain R x y, p.length ≤ n := by
  refine ⟨fun h => ?_,fun ⟨p,h⟩ => p.distance_le.trans (ENat.coe_le_coe.mpr h)⟩
  have ne := ne_top_of_le_ne_top (ENat.coe_ne_top _) h
  obtain ⟨p,e⟩ := realized (distance_finite.mp ne)
  exact ⟨p,ENat.coe_le_coe.mp (e.trans_le h)⟩

theorem shortest_simple (p : Chain R x y) (h : (p.length : ℕ∞) = distance R x y) : p.Simple := by
  obtain ⟨q,nd,v,_⟩ := p.erase_repetitions
  have le := ENat.coe_le_coe.mp (h.trans_le q.distance_le)
  have eq := v.eq_of_length_le (by rw [length_vertices,length_vertices]; omega)
  rw [Simple,← eq]
  exact nd

theorem shortest_exists {ends : E → Sym2 V} (ok : Compatible R ends)
    (h : distance R x y ≠ ⊤) : ∃ p : Chain R x y, p.Shortest := by
  obtain ⟨p,e⟩ := realized (distance_finite.mp h)
  exact ⟨p,p.simple_path ok (p.shortest_simple e),e⟩

theorem distance_self (R : E → V → V → Prop) (x : V) : distance R x x = 0 :=
  le_antisymm (by simpa [length,edges] using (distance_le (R := R) (.nil x))) bot_le

theorem distance_zero : distance R x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨p,e⟩ := (distance_le_iff (n := 0) (R := R) (x := x) (y := y)).mp (by simp [h])
    exact p.zero_endpoints (Nat.eq_zero_of_le_zero e)
  · rintro rfl; exact distance_self _ _

theorem distance_one : distance R x y ≤ 1 ↔ x = y ∨ ∃ e, R e x y := by
  rw [← Nat.cast_one (R := ℕ∞),distance_le_iff]
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | nil => exact .inl rfl
    | cons e step p =>
      have eq := p.zero_endpoints (by change p.length + 1 ≤ 1 at h;omega)
      exact .inr ⟨e,eq ▸ step⟩
  · rintro (rfl | ⟨e,a⟩)
    · exact ⟨.nil _,Nat.zero_le _⟩
    exact ⟨.cons e a (.nil _),le_rfl⟩

theorem triangle (R : E → V → V → Prop) (x y z : V) :
    distance R x z ≤ distance R x y + distance R y z := by
  by_cases h : distance R x y = ⊤
  · simp [h]
  by_cases k : distance R y z = ⊤
  · simp [k]
  obtain ⟨p,hp⟩ := realized (distance_finite.mp h)
  obtain ⟨q,hq⟩ := realized (distance_finite.mp k)
  rw [← hp,← hq,← Nat.cast_add,← append_length]
  exact distance_le _

theorem distance_le_diameter (R : E → V → V → Prop) (x y : V) :
    distance R x y ≤ diameter R := le_iSup₂_of_le x y le_rfl

theorem diameter_le {k : ℕ∞} : diameter R ≤ k ↔ ∀ x y, distance R x y ≤ k :=
  ⟨fun le x y => (distance_le_diameter R x y).trans le,iSup₂_le⟩

theorem diameter_one [Nontrivial V] :
    diameter R = 1 ↔ ∀ x y, x ≠ y → ∃ e, R e x y := by
  constructor
  · exact fun h x y n => (distance_one.mp (diameter_le.mp h.le x y)).resolve_left n
  · intro h
    obtain ⟨u,v,ne⟩ := exists_pair_ne V
    have ge : 1 ≤ distance R u v := by
      apply le_of_not_gt
      intro lt
      exact ne (distance_zero.mp (ENat.lt_one_iff_eq_zero.mp lt))
    exact le_antisymm (diameter_le.mpr fun x y =>
      distance_one.mpr (or_iff_not_imp_left.mpr (h x y))) (ge.trans (distance_le_diameter R u v))

theorem symmetric_distance (s : ∀ ⦃e a b⦄, R e a b → R e b a) :
    distance R x y = distance R y x := by
  have le (u v : V) : distance R u v ≤ distance R v u := by
    apply le_iInf
    intro p
    have h := (p.reverse s).distance_le
    rwa [length,reverse_edges,List.length_reverse] at h
  exact le_antisymm (le _ _) (le _ _)

variable [Fintype V]

theorem distance_bound (h : Nonempty (Chain R x y)) :
    distance R x y ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  obtain ⟨p,hp⟩ := realized h
  have len := List.Nodup.length_le_card (p.shortest_simple hp)
  rw [length_vertices] at len
  rw [← hp,ENat.coe_le_coe]
  omega

theorem diameter_bound (all : ∀ x y, Nonempty (Chain R x y)) :
    diameter R ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) :=
  diameter_le.mpr fun x y => distance_bound (all x y)

theorem diameter_finite : diameter R ≠ ⊤ ↔ ∀ x y, Nonempty (Chain R x y) := by
  refine ⟨fun ne x y => distance_finite.mp (ne_top_of_le_ne_top ne (distance_le_diameter R x y)),
    fun h => ne_top_of_le_ne_top (ENat.coe_ne_top _) (diameter_bound h)⟩

theorem diametral (R : E → V → V → Prop) (ne : Nonempty V) :
    ∃ x y, distance R x y = diameter R := by
  obtain ⟨⟨a,b⟩,_,mx⟩ := Finset.univ.exists_max_image
    (fun p : V × V => distance R p.1 p.2) Finset.univ_nonempty
  exact ⟨a,b,le_antisymm (distance_le_diameter R a b)
    (diameter_le.mpr fun x y => mx (x,y) (Finset.mem_univ _))⟩

end Chain

namespace UGraph
variable (G : UGraph V E)

noncomputable def distance := Chain.distance (fun e x y => G.ends e = s(x,y))
noncomputable def diameter := Chain.diameter (fun e x y => G.ends e = s(x,y))

theorem distance_symm (x y : V) : G.distance x y = G.distance y x :=
  Chain.symmetric_distance (fun _ _ _ r => r.trans (Sym2.eq_swap ..))

theorem diameter_finite [Fintype V] : G.diameter ≠ ⊤ ↔ G.Connected := by
  rw [diameter,Chain.diameter_finite]
  exact ⟨fun h x y => (h x y).elim (fun p => p.reach),
    fun h x y => Chain.of_reach (h x y)⟩

theorem diameter_one [Nontrivial V] :
    G.diameter = 1 ↔ ∀ x y, x ≠ y → G.Adj x y := Chain.diameter_one

end UGraph
namespace DGraph
variable (D : DGraph V E)

noncomputable def distance := Chain.distance (fun e x y => D.ends e = (x,y))
noncomputable def diameter := Chain.diameter (fun e x y => D.ends e = (x,y))

theorem distance_finite (x y : V) : D.distance x y ≠ ⊤ ↔ D.Reaches x y := by
  rw [distance,Chain.distance_finite]
  exact ⟨fun h => h.elim (fun p => p.reach),fun h => Chain.of_reach h⟩

theorem diameter_finite [Fintype V] : D.diameter ≠ ⊤ ↔ D.Strong := by
  rw [diameter,Chain.diameter_finite]
  exact ⟨fun h x y => (h x y).elim (fun p => p.reach),
    fun h x y => Chain.of_reach (h x y)⟩

theorem diameter_one [Nontrivial V] :
    D.diameter = 1 ↔ ∀ x y, x ≠ y → D.Arc x y := Chain.diameter_one

end DGraph
end Xu
