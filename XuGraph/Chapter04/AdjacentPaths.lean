import XuGraph.Chapter04.EdgeConnectivity
import XuGraph.Chapter04.PathCodes

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E F : Type*} {x y : V} {k : ℕ}

theorem Chain.simple_subfamily {R : E → V → V → Prop} {T : F → V → V → Prop}
    (d : x ≠ y) (n : ¬ ∃ e, R e x y) (r : Chain.InnerPaths R x y k)
    (step : ∀ ⦃e a b⦄, R e a b → ∃ i, T i a b) :
    ∃ L : List (Chain T x y), L.length = k ∧ Chain.InnerFamily L ∧
      ∀ p ∈ L, ∃ v ∈ p.vertices, v ≠ x ∧ v ≠ y := by
  obtain ⟨M,rfl,_,a,_⟩ := r
  have f (p : Chain R x y) : ∃ q : Chain T x y, q.Simple ∧ q.vertices ⊆ p.vertices ∧
      ∃ v ∈ q.vertices, v ≠ x ∧ v ≠ y := by
    obtain ⟨w,h,i,_⟩ := p.erase_repetitions
    obtain ⟨q,t,_⟩ := Chain.map_vertices (T := T) id step w
    obtain ⟨z,m,b⟩ := w.has_inner d (fun e j => n ⟨e,j⟩)
    simp only [List.map_id] at t
    change Chain T x y at q
    change q.vertices = w.vertices at t
    exact ⟨q,by rw [Simple,t];exact h,by rw [t];exact i.subset,_,by rw [t];exact m,b⟩
  choose g s u b using f
  have apart : (M.map g).Pairwise InternallyDisjoint :=
    List.pairwise_map.mpr (a.imp fun p v i j => p v (u _ i) (u _ j))
  have all (p) (i : p ∈ M.map g) : p.Simple ∧ ∃ v ∈ p.vertices, v ≠ x ∧ v ≠ y := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp i
    exact ⟨s _,b _⟩
  refine ⟨_,List.length_map g,⟨?_,apart,fun p i => (all p i).1⟩,fun p i => (all p i).2⟩
  apply apart.imp_of_mem
  intro p q i j h e
  subst q
  obtain ⟨v,l,r,t⟩ := (all p i).2
  exact (h v l l).elim r t

namespace DGraph
variable (D : DGraph V E) [Fintype E]

def indirect (x y : V) := D.onEdges (univ.filter fun e => D.ends e ≠ (x,y))

theorem indirect_arc {u v} :
    (D.indirect x y).Arc u v ↔ D.Arc u v ∧ (u,v) ≠ (x,y) := by
  constructor
  · rintro ⟨⟨e,m⟩,h⟩
    exact ⟨⟨e,h⟩,fun t => (mem_filter.mp m).2 (h.trans t)⟩
  rintro ⟨⟨e,h⟩,t⟩
  exact ⟨⟨e,mem_filter.mpr ⟨mem_univ _,fun l => t (h.symm.trans l)⟩⟩,h⟩

theorem indirect_missing : ¬ (D.indirect x y).Arc x y :=
  fun h => (D.indirect_arc.mp h).2 rfl

theorem avoid_indirect {S : Finset V} {a b z : V}
    (t : Chain.Avoiding D.step (insert z S) a b) (m : z = x ∨ z = y) :
    Chain.Avoiding (D.indirect x y).step S a b := by
  apply Relation.ReflTransGen.mono _ t
  rintro u v ⟨i,j,r⟩
  simp only [mem_insert,not_or] at i j
  exact ⟨i.2,j.2,D.indirect_arc.mpr ⟨r,fun w => m.elim
    (fun a => i.1 ((congrArg Prod.fst w).trans a.symm))
    (fun b => j.1 ((congrArg Prod.snd w).trans b.symm))⟩⟩

variable [Fintype V]

theorem indirect_paths (d : x ≠ y) (h : D.KConnected (k+1)) :
    Chain.InnerPaths (D.indirect x y).step x y k := by
  rw [(D.indirect x y).inner_iff d (D.indirect_missing)]
  intro S m
  by_contra! b
  obtain ⟨r,t⟩ := D.k_connected_iff.mp h
  have g : (insert x (insert y S)).card < (univ : Finset V).card := by
    rw [card_univ,card_insert_of_notMem (by simp [d,m.1]),card_insert_of_notMem m.2.1]
    unfold order at r
    omega
  obtain ⟨z,_,i⟩ := exists_mem_notMem_of_card_lt_card g
  simp only [mem_insert,not_or] at i
  have a := t (insert y S) (by rw [card_insert_of_notMem m.2.1];omega) x (by simp [d,m.1])
    z (by simp [i.2.1,i.2.2])
  have c := t (insert x S) (by rw [card_insert_of_notMem m.1];omega)
    z (by simp [i.1,i.2.2]) y (by simp [d.symm,m.2.1])
  exact (Chain.separator_iff m.1 m.2.1).mp m
    ((D.avoid_indirect a (.inr rfl)).trans (D.avoid_indirect c (.inl rfl)))

theorem map_family {T : F → V → V → Prop} (d : x ≠ y) (h : D.KConnected k)
    (step : ∀ ⦃a b⦄, D.Arc a b → ∃ e, T e a b) :
    ∃ L : List (Chain T x y), L.length = k ∧ Chain.InnerFamily L := by
  by_cases p : D.Arc x y
  · cases k with
    | zero => exact ⟨[],rfl,by constructor <;> simp⟩
    | succ k =>
      obtain ⟨e,u⟩ := step p
      let a : Chain T x y := .cons e u (.nil _)
      obtain ⟨L,l,g,b⟩ := Chain.simple_subfamily (R := (D.indirect x y).step)
        (T := T) d D.indirect_missing (D.indirect_paths d h) (fun e _ _ i => step ⟨e.val,i⟩)
      have m : a ∉ L := by
        intro i
        obtain ⟨v,j,w,z⟩ := b a i
        simp [a,Chain.vertices,w,z] at j
      refine ⟨a::L,by simp [l],List.nodup_cons.mpr ⟨m,g.nodup⟩,
        List.pairwise_cons.mpr ⟨?_,g.apart⟩,?_⟩
      · intro _ _ v j _
        simpa [a,Chain.vertices] using j
      · intro q t
        rcases List.mem_cons.mp t with rfl|t
        · simp [Chain.Simple,a,Chain.vertices,d]
        exact g.simple _ t
  have r : Chain.InnerPaths D.step x y k := by
    rw [D.inner_iff d p]
    exact fun _ s => Chain.connectivity_iff.mp h |>.2 _ ⟨x,y,s⟩
  obtain ⟨L,l,g,_⟩ := Chain.simple_subfamily (R := D.step) (T := T) d p r (fun e _ _ t => step ⟨e,t⟩)
  exact ⟨L,l,g⟩

theorem k_family (d : x ≠ y) (h : D.KConnected k) :
    ∃ L : List (D.DirectedWalk x y), L.length = k ∧ Chain.InnerFamily L :=
  D.map_family d h (fun _ _ t => t)

end DGraph
end
end Xu
