import XuGraph.Chapter04.PathRemoval

namespace Xu
open Finset

theorem DGraph.tight_arcs {V E : Type*} (D : DGraph V E) {x y : V} (f : V → ℕ)
    (b : ∀ e, f (D.head e) ≤ f (D.tail e)+1) (p : D.DirectedWalk x y) :
    f y ≤ f x+p.length ∧ (f y = f x+p.length → ∀ e ∈ p.edges, f (D.head e) = f (D.tail e)+1) := by
  induction p with
  | nil => exact ⟨le_rfl,fun _ _ m => nomatch m⟩
  | @cons a c d e h p ih =>
    have r := b e
    rw [head,tail,h] at r
    change f c ≤ f a+1 at r
    change f d ≤ f a+(p.length+1) ∧ (f d = f a+(p.length+1) → _)
    refine ⟨by omega,fun t g m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · rw [head,tail,h];change f c = f a+1;omega
    exact ih.2 (by omega) g m

namespace Shortcut
set_option maxHeartbeats 1200000

def D : DGraph (Fin 8) (Fin 9) :=
  ⟨inferInstance,![(0,1),(1,2),(2,7),(0,3),(3,4),(4,2),(1,5),(5,6),(6,7)]⟩

def p : D.DirectedWalk 0 7 := .cons 0 (y := 1) rfl (.cons 1 (y := 2) rfl (.cons 2 rfl (.nil 7)))

def L : List (D.DirectedWalk 0 7) := [
  .cons 0 (y := 1) rfl (.cons 6 (y := 5) rfl (.cons 7 (y := 6) rfl (.cons 8 rfl (.nil 7)))),
  .cons 3 (y := 3) rfl (.cons 4 (y := 4) rfl (.cons 5 (y := 2) rfl (.cons 2 rfl (.nil 7))))]

theorem simple : D.Simple := by
  refine ⟨?_,?_⟩
  · unfold DGraph.Loop
    decide +kernel
  · intro a b; exact (show ∀ a b, D.ends a = D.ends b → a = b by decide +kernel) a b

theorem packing : (L.flatMap Chain.edges).Nodup ∧ ∀ q ∈ L, q.Path ∧ q.length = 4 := by
  refine ⟨by decide,?_⟩
  simp only [L,List.mem_cons,List.not_mem_nil,or_false]
  rintro q (rfl|rfl) <;> unfold Chain.Path Chain.Trail <;> decide

theorem initial : D.localEdge 0 7 = 2 := by
  refine le_antisymm ?_ (D.packing_le_local (by decide)
    ⟨L,rfl,packing.1,fun q i => (packing.2 q i).1⟩)
  refine (D.localEdge_le (S := ↑({0} : Finset (Fin 8))) (by decide) (by decide)).trans ?_
  rw [D.out_fin]
  decide +kernel

def f : Fin 8 → ℕ := ![0,1,2,1,2,2,3,3]
theorem bound : ∀ e, f (D.head e) ≤ f (D.tail e)+1 := by decide +kernel

theorem shortest : p.Shortest := by
  refine ⟨by unfold Chain.Path Chain.Trail;decide,le_antisymm ?_ p.distance_le⟩
  apply le_iInf
  intro q
  exact ENat.coe_le_coe.mpr (show 3 ≤ q.length by
    have t : 3 ≤ 0+q.length := (D.tight_arcs f bound q).1
    omega)

theorem forced (q : D.DirectedWalk 0 7) (h : q.Shortest) :
    q.edges.toFinset = {0,1,2} := by
  have len : q.length = 3 := ENat.coe_inj.mp (h.2.trans shortest.2.symm)
  have tight := (D.tight_arcs f bound q).2 (by rw [len];rfl)
  have hit (S : Finset (Fin 8)) (e : Fin 9) (a : 0 ∈ S) (b : 7 ∉ S)
      (w : ∀ g, D.tail g ∈ S → D.head g ∉ S → f (D.head g) = f (D.tail g)+1 → g = e) :
      e ∈ q.edges.toFinset := by
    obtain ⟨g,m,z⟩ := D.cut_hits q S a b (fun g => f (D.head g) = f (D.tail g)+1 → g = e) w
    rw [← z (tight g m)]
    exact List.mem_toFinset.mpr m
  symm
  apply eq_of_subset_of_card_le
  · have a := hit {0,3,4} 0 (by decide) (by decide) (by decide +kernel)
    have b := hit {0,1,3,4,5,6} 1 (by decide) (by decide) (by decide +kernel)
    have c := hit {0,1,2,3,4,5,6} 2 (by decide) (by decide) (by decide +kernel)
    exact insert_subset a (insert_subset b (singleton_subset_iff.mpr c))
  rw [List.toFinset_card_of_nodup h.1.1]
  exact le_of_eq len

theorem blocked (q : D.DirectedWalk 0 7) (h : q.Shortest) :
    (D.onEdges (D.remaining q)).localEdge 0 7 = 0 := by
  have r : D.remaining q = {3,4,5,6,7,8} := by
    ext e
    simp only [DGraph.remaining,mem_filter,mem_univ,true_and]
    rw [← List.mem_toFinset,forced q h]
    fin_cases e <;> decide
  rw [r]
  refine Nat.eq_zero_of_le_zero (((D.onEdges _).localEdge_le
    (S := ↑({0,2,3,4} : Finset (Fin 8))) (by decide) (by decide)).trans ?_)
  rw [DGraph.out_fin]
  decide +kernel

def upper : D.DirectedWalk 0 7 :=
  .cons 0 (y := 1) rfl (.cons 6 (y := 5) rfl (.cons 7 (y := 6) rfl (.cons 8 rfl (.nil 7))))
def lower : D.DirectedWalk 0 7 :=
  .cons 3 (y := 3) rfl (.cons 4 (y := 4) rfl (.cons 5 (y := 2) rfl (.cons 2 rfl (.nil 7))))

theorem separate :
    (D.onEdges (D.remaining upper)).localEdge 0 7 = 1 ∧
    (D.onEdges (D.remaining lower)).localEdge 0 7 = 1 := by
  have a := D.delete_maximal (by decide) upper [lower] packing.1 initial.symm
  have b := D.delete_maximal (by decide) lower [upper] (by decide) initial.symm
  rw [initial] at a b
  exact ⟨Nat.succ.inj a,Nat.succ.inj b⟩

theorem order_forced (q : D.DirectedWalk 0 7) (h : q.Shortest) :
    q.edges = [0,1,2] := by
  have m : ∀ e ∈ q.edges, e ∈ ({0,1,2} : Finset (Fin 9)) := fun e i =>
    (forced q h) ▸ List.mem_toFinset.mpr i
  have n : q.length = 3 := ENat.coe_inj.mp (h.2.trans shortest.2.symm)
  cases q with
  | @cons _ a _ e t r =>
    have i : e = 0 := (show ∀ u ∈ ({0,1,2} : Finset (Fin 9)), D.tail u = 0 → u = 0 by
        decide +kernel) _ (m e List.mem_cons_self) (congrArg Prod.fst t)
    subst e
    obtain rfl : a = 1 := (congrArg Prod.snd t).symm
    cases r with
    | @cons _ b _ g w s =>
      have j : g = 1 := (show ∀ u ∈ ({0,1,2} : Finset (Fin 9)), D.tail u = 1 → u = 1 by
          decide +kernel) _ (m g (List.mem_cons_of_mem _ List.mem_cons_self)) (congrArg Prod.fst w)
      subst g
      obtain rfl : b = 2 := (congrArg Prod.snd w).symm
      cases s with
      | @cons _ c _ f u l =>
        have k : f = 2 := (show ∀ z ∈ ({0,1,2} : Finset (Fin 9)), D.tail z = 2 → z = 2 by
            decide +kernel) _ (m f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              List.mem_cons_self))) (congrArg Prod.fst u)
        subst f
        cases l with
        | nil => rfl
        | cons => simp [Chain.length,Chain.edges] at n

theorem refutation : 1 ≤ D.localEdge 0 7 ∧
    ¬ ∃ q : D.DirectedWalk 0 7, q.Shortest ∧
      D.localEdge 0 7 - 1 ≤ (D.onEdges (D.remaining q)).localEdge 0 7 := by
  rw [initial]
  exact ⟨by decide,fun ⟨q,h,a⟩ => by rw [blocked q h] at a;omega⟩

end Shortcut
end Xu
