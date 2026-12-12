import XuGraph.Chapter03.MaximalOuter

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E}

theorem cycleAt_of_adj {W F : Type*} {H : UGraph W F} (φ : W ↪ V)
    (h : ∀ u v, H.Adj u v → G.Adj (φ u) (φ v)) {y : W} {k : ℕ} (a : 3 ≤ k)
    (c : Chain.CycleAt H.step y k) : Chain.CycleAt G.step (φ y) k := by
  obtain ⟨p,i,l⟩ := c
  obtain ⟨q,m,n⟩ := p.map_vertices (T := G.step) φ (fun e u v s => h u v ⟨e,s⟩)
  refine ⟨q,q.reduced_cycle (ends := G.ends) (fun _ _ _ z => z) ?_ (by omega) (by omega),n.trans l⟩
  rw [m,p.first_tail,List.map_cons,List.tail_cons]
  exact i.2.1.map φ.injective

theorem outer_cycle_aux (t : ℕ) :
    ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V] [Fintype E],
      G.order < t → G.MaximalOuterplanar → Chain.VertexPancyclic G.step := by
  induction t with
  | zero => intro V E G _ _ h;exact (Nat.not_lt_zero _ h).elim
  | succ t ih =>
    classical
    intro V E G _ _ n p x k a b
    change k ≤ G.order at b
    have c := a.trans b
    rcases b.eq_or_lt with rfl|l
    · obtain ⟨q,h⟩ := Chain.Hamiltonian.at_vertex (p.hamiltonian c) x
      exact ⟨q,h.1,h.length_eq⟩
    obtain ⟨y,d,m⟩ : ∃ y, G.degree y = 2 ∧ x ≠ y := by
      obtain ⟨v,w,i,j,h⟩ := p.two_ears c
      by_cases e : x = v
      · exact ⟨w,h,e.symm ▸ i⟩
      exact ⟨v,j,e⟩
    have r : ∃ v, v ≠ y := ⟨x,m⟩
    letI := Fintype.ofFinite (G.offVertex y r).verts
    letI := Fintype.ofFinite (G.offVertex y r).edges
    have s := G.drop_order y r
    let z : (G.offVertex y r).verts := ⟨x,m⟩
    have u : k ≤ (G.dropVertex y r).order := by omega
    exact cycleAt_of_adj (H := G.dropVertex y r) (Function.Embedding.subtype _)
      (fun i j => (G.drop_adj y r i j).mp) a
      (ih (G.dropVertex y r) (by omega) (p.erase_ear c d r) z k a u)

theorem MaximalOuterplanar.vertex_pancyclic [Fintype V] [Fintype E]
    (p : G.MaximalOuterplanar) : Chain.VertexPancyclic G.step :=
  outer_cycle_aux (G.order+1) G (Nat.lt_succ_self _) p

theorem MaximalOuterplanar.ear_adj [Fintype V] [Fintype E] [DecidableEq V]
    (p : G.MaximalOuterplanar) (n : 3 ≤ G.order) {x y z : V}
    (r : G.degree x = 2) (m : y ≠ z) (a : G.Adj x y) (b : G.Adj x z) : G.Adj y z := by
  classical
  let u : {v // v ≠ x} := ⟨y,(distinct_adj p.1 a).symm⟩
  let w : {v // v ≠ x} := ⟨z,(distinct_adj p.1 b).symm⟩
  have non : ∃ v, v ≠ x := ⟨y,u.property⟩
  have t := p.erase_ear n r non
  by_contra h
  have l : ¬(G.dropVertex x non).Adj u w := fun j => h ((G.drop_adj x non u w).mp j)
  have k : u ≠ w := fun d => m (congrArg Subtype.val d)
  have e : (G.smooth x non u w).Simple := add_simple t.1 k l
  exact t.2.2 u w k l (p.2.1.minor (G.smooth_minor x non u w a b e) e)

end Xu.UGraph
