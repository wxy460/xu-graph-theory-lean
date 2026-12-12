import XuGraph.Chapter01.Distance
import XuGraph.Chapter01.Extrema
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Log

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {k n d : ℕ}

namespace Chain

theorem next_shorter (h : distance R x y = ↑(k+1 : ℕ)) :
    ∃ z, (∃ e, R e x z) ∧ distance R z y = k := by
  obtain ⟨p,hp⟩ := realized (distance_finite.mp (show distance R x y ≠ ⊤ by
    rw [h]; exact ENat.coe_ne_top _))
  have len : p.length = k + 1 := Nat.cast_injective (hp.trans h)
  cases p with
  | nil => simp [length,edges] at len
  | @cons a b c e step q =>
    have l : q.length = k := Nat.succ.inj len
    have le : distance R b y ≤ k := l ▸ q.distance_le
    obtain ⟨r,eq⟩ := realized (distance_finite.mp (ne_top_of_le_ne_top (ENat.coe_ne_top _) le))
    have ge := (Chain.cons e step r).distance_le
    rw [h,ENat.coe_le_coe] at ge
    exact ⟨b,⟨e,step⟩,le_antisymm le (eq ▸ ENat.coe_le_coe.mpr (Nat.le_of_succ_le_succ ge))⟩

variable [Fintype V]
open scoped Classical

noncomputable def layer (R : E → V → V → Prop) (y : V) (i : ℕ) :=
  univ.filter (fun x => distance R x y = i)

noncomputable def incoming (R : E → V → V → Prop) (y : V) :=
  univ.filter (fun x => ∃ e, R e x y)

theorem layer_mem : x ∈ layer R y k ↔ distance R x y = k := by simp [layer]

theorem incoming_mem : x ∈ incoming R y ↔ ∃ e, R e x y := by simp [incoming]

theorem layer_zero (R : E → V → V → Prop) (y : V) : #(layer R y 0) = 1 := by
  have eq : layer R y 0 = {y} := by ext z; simp [layer_mem,distance_zero]
  rw [eq,card_singleton]

theorem grow (y : V) (k : ℕ) (f : V → Finset V)
    (cover : ∀ x ∈ layer R y (k+1), ∀ z ∈ layer R y k, x ∈ incoming R z → x ∈ f z)
    (small : ∀ z ∈ layer R y k, #(f z) ≤ d) :
    #(layer R y (k+1)) ≤ #(layer R y k) * d := by
  have sub : layer R y (k+1) ⊆ (layer R y k).biUnion f := by
    intro x hx
    obtain ⟨z,e,hz⟩ := next_shorter (layer_mem.mp hx)
    exact mem_biUnion.mpr ⟨z,layer_mem.mpr hz,cover x hx z (layer_mem.mpr hz) (incoming_mem.mpr e)⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum small).trans (by rw [sum_const,smul_eq_mul])))

theorem grow_basic (y : V) (k : ℕ) (degree : ∀ x, #(incoming R x) ≤ d) :
    #(layer R y (k+1)) ≤ #(layer R y k) * d :=
  grow y k (incoming R) (fun _ _ _ _ h => h) (fun z _ => degree z)

theorem grow_symmetric (y : V) (k : ℕ) (degree : ∀ x, #(incoming R x) ≤ d)
    (sym : ∀ ⦃e a b⦄, R e a b → R e b a) :
    #(layer R y (k+2)) ≤ #(layer R y (k+1)) * (d-1) := by
  let f (z : V) := incoming R z \ layer R y k
  apply grow y (k+1) f
  · intro x hx _ _ h
    refine mem_sdiff.mpr ⟨h,?_⟩
    intro hk
    have := Nat.cast_injective ((layer_mem.mp hx).symm.trans (layer_mem.mp hk))
    omega
  · intro z hz
    obtain ⟨u,⟨e,step⟩,hu⟩ := next_shorter (layer_mem.mp hz)
    have mem : u ∈ incoming R z := incoming_mem.mpr ⟨e,sym step⟩
    have sub : f z ⊆ (incoming R z).erase u := by
      intro w hw
      exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hw).2 (eq.symm ▸ layer_mem.mpr hu),
        (mem_sdiff.mp hw).1⟩
    apply (card_le_card sub).trans
    rw [card_erase_of_mem mem]
    exact Nat.sub_le_sub_right (degree z) _

theorem layer_pow (y : V) (k : ℕ) (degree : ∀ x, #(incoming R x) ≤ d) :
    #(layer R y k) ≤ d^k := by
  induction k with
  | zero => simp [layer_zero]
  | succ k ih =>
    rw [pow_succ]
    exact (grow_basic y k degree).trans (Nat.mul_le_mul_right _ ih)

theorem layer_nonreturn (y : V) (k : ℕ) (degree : ∀ x, #(incoming R x) ≤ d)
    (sym : ∀ ⦃e a b⦄, R e a b → R e b a) :
    #(layer R y (k+1)) ≤ d * (d-1)^k := by
  induction k with
  | zero => simpa [layer_zero] using grow_basic y 0 degree
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact (grow_symmetric y k degree sym).trans (Nat.mul_le_mul_right _ ih)

theorem layer_cover (y : V) (h : diameter R ≤ k) :
    Fintype.card V ≤ ∑ i ∈ range (k+1), #(layer R y i) := by
  have sub : univ ⊆ (range (k+1)).biUnion (layer R y) := by
    intro x _
    have le := diameter_le.mp h x y
    obtain ⟨n,eq⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.coe_ne_top _) le)
    exact mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_iff.mpr (ENat.coe_le_coe.mp
      (eq.trans_le le))),layer_mem.mpr eq.symm⟩
  exact (card_univ.symm.trans_le (card_le_card sub)).trans card_biUnion_le

end Chain

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem DGraph.incoming_bound (D : DGraph V E) (x : V) :
    #(Chain.incoming (fun e a b => D.ends e = (a,b)) x) ≤ D.maxDegree := by
  classical
  let A := univ.filter (fun e => D.head e = x)
  have sub : Chain.incoming (fun e a b => D.ends e = (a,b)) x ⊆ A.image D.tail := by
    intro v hv
    obtain ⟨e,r⟩ := Chain.incoming_mem.mp hv
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd r⟩,congrArg Prod.fst r⟩
  have eq : #A = D.inDegree x := by simp [A,inDegree]
  exact (card_le_card sub).trans (card_image_le.trans (eq.trans_le
    (le_trans (show D.inDegree x ≤ D.maxIn from le_sup' _ (mem_univ _)) (le_max_right _ _))))

theorem UGraph.incoming_degree (G : UGraph V E) (x : V) :
    #(Chain.incoming (fun e a b => G.ends e = s(a,b)) x) ≤ G.degree x := by
  classical
  let A := Chain.incoming (fun e a b => G.ends e = s(a,b)) x
  have witness (v : A) : ∃ e, G.ends e = s(v.val,x) := Chain.incoming_mem.mp v.property
  choose f hf using witness
  have inj : Function.Injective f := by
    intro a b eq
    have same := (hf a).symm.trans ((congrArg G.ends eq).trans (hf b))
    rcases Sym2.eq_iff.mp same with h|h
    · exact Subtype.ext h.1
    exact Subtype.ext (h.1.trans h.2)
  have ge (v : A) : 1 ≤ multiplicity x (G.ends (f v)) := by
    rw [hf]
    simp [multiplicity]
  calc
    #A = ∑ _v : A, 1 := by simp
    _ ≤ ∑ v : A, multiplicity x (G.ends (f v)) := sum_le_sum (fun v _ => ge v)
    _ = ∑ e ∈ univ.image f, multiplicity x (G.ends e) := by rw [sum_image inj.injOn]
    _ ≤ G.degree x := sum_le_sum_of_subset (subset_univ _)

theorem UGraph.incoming_bound (G : UGraph V E) (x : V) :
    #(Chain.incoming (fun e a b => G.ends e = s(a,b)) x) ≤ G.maxDegree :=
  (G.incoming_degree x).trans (le_sup' _ (mem_univ _))

end Xu
