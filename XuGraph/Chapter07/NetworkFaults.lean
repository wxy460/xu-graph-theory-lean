import XuGraph.Chapter04.Whitney
import XuGraph.Chapter01.Moore

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

variable {R : E → V → V → Prop} {T : Finset V} {B : Finset E}

def Survives (T : Finset V) (B : Finset E) (p : Chain R x y) :=
  (∀ v ∈ p.vertices, v ∉ T) ∧ ∀ e ∈ p.edges, e ∉ B

theorem single (s : G.ends e = s(x,y)) (p : G.Walk x y) (n : p.Simple) (h : e ∈ p.edges) :
    p = .cons e s (.nil y) := by
  cases p with
  | nil => exact nomatch h
  | @cons x u y f a q =>
    obtain ⟨t,r⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp h with rfl|h
    · have eq := Sym2.eq_iff.mp (a.symm.trans s)
      obtain rfl : u = y := by grind
      cases q with
      | nil => rfl
      | cons _ _ z => exact ((List.nodup_cons.mp r).1 z.end_mem).elim
    exact (t (q.vertex_of_edge (ends := G.ends) (fun _ _ _ i => i) h (by rw [s];simp))).elim

theorem disjoint (s : G.Simple) {p q : G.Walk x y} (a : p.Simple) (b : q.Simple)
    (h : p.InternallyDisjoint q) (n : p ≠ q) : p.EdgeDisjoint q := by
  apply List.disjoint_left.mpr
  intro e i j
  obtain ⟨⟨u,v⟩,w⟩ := Sym2.mk_surjective (G.ends e)
  change s(u,v) = G.ends e at w
  have t (z : V) (m : z ∈ G.ends e) := h z
    (p.vertex_of_edge (ends := G.ends) (fun _ _ _ r => r) i m)
    (q.vertex_of_edge (ends := G.ends) (fun _ _ _ r => r) j m)
  have d : u ≠ v := fun eq => s.1 e (by rw [UGraph.Loop,← w];exact eq)
  have l := t u (by rw [← w];simp)
  have r := t v (by rw [← w];simp)
  have eq : G.ends e = s(x,y) := by rw [← w,Sym2.eq_iff];grind
  exact n ((single eq p a i).trans (single eq q b j).symm)

theorem avoids {L : List (Chain R x y)} (h : Chain.InnerFamily L) (d : L.Pairwise Chain.EdgeDisjoint)
    (a : x ∉ T) (b : y ∉ T) (size : #T + #B < L.length) :
    ∃ p ∈ L, p.Simple ∧ Survives T B p := by
  by_contra! no
  let used (p : Chain R x y) : (↥T ⊕ ↥B) → Prop
    | .inl v => v.val ∈ p.vertices
    | .inr e => e.val ∈ p.edges
  have bad (i : Fin L.length) : ∃ z, used (L.get i) z := by
    have c := no (L.get i) (List.get_mem _ _) (h.simple _ (List.get_mem _ _))
    unfold Survives at c
    by_contra! f
    exact c ⟨fun v r m => f (.inl ⟨v,m⟩) r,fun e r m => f (.inr ⟨e,m⟩) r⟩
  choose f t using bad
  have pair (i j : Fin L.length) (lt : i < j) (eq : f i = f j) : False := by
    have p := t i
    have q := t j
    rw [← eq] at q
    cases w : f i with
    | inl v =>
      rw [w] at p q
      have l := List.pairwise_iff_get.mp h.apart i j lt v.val p q
      exact l.elim (fun z => a (z ▸ v.property)) (fun z => b (z ▸ v.property))
    | inr e =>
      rw [w] at p q
      exact List.disjoint_left.mp (List.pairwise_iff_get.mp d i j lt) p q
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with l|l|l
    · exact (pair i j l eq).elim
    · exact l
    exact (pair j i l eq.symm).elim
  have r := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_coe] at r
  exact size.not_ge r

variable [Fintype V] [Fintype E]

theorem mixed (s : G.Simple) (a : x ∉ T) (b : y ∉ T) (d : x ≠ y)
    (size : #T + #B < G.vertexConnectivity) :
    ∃ p : G.Walk x y, p.Simple ∧ Survives T B p := by
  obtain ⟨L,l,h⟩ := G.k_family d (k := G.vertexConnectivity) le_rfl
  have z := (h.apart.and h.nodup).imp_of_mem (fun i j k =>
    disjoint s (h.simple _ i) (h.simple _ j) k.1 k.2)
  obtain ⟨p,_,w⟩ := avoids h z a b (l.symm ▸ size)
  exact ⟨p,w⟩

theorem directed_mixed (a : x ∉ T) (b : y ∉ T) (d : x ≠ y)
    (size : #T + #B < D.vertexConnectivity) :
    ∃ p : D.DirectedWalk x y, p.Simple ∧ Survives T B p := by
  obtain ⟨L,l,h⟩ := D.k_family d (k := D.vertexConnectivity) le_rfl
  have z := (h.apart.and h.nodup).imp_of_mem (fun i j k =>
    D.inner_edges (h.simple _ i) (h.simple _ j) k.1 k.2)
  obtain ⟨p,_,w⟩ := avoids h z a b (l.symm ▸ size)
  exact ⟨p,w⟩

end Boxes

end
end Xu
