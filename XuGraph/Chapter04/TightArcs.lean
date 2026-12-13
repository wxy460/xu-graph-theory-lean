import XuGraph.Chapter04.FinitePhases

namespace Xu
open Finset
variable {V E : Type*} {x y : V}

theorem DGraph.tight_on_walk (D : DGraph V E) {A : E → Prop} {w : E → ℝ} {π : V → ℝ}
    (h : D.FeasiblePotential A w π) (p : D.DirectedWalk x y)
    (a : D.Allowed A p) (l : π y = π x + p.pathWeight w) :
    ∀ i ∈ p.edges, π (D.head i) = π (D.tail i) + w i := by
  induction p with
  | nil => simp [Chain.edges]
  | @cons x y z e s p ih =>
    have r : D.Allowed A p := fun i b => a i (List.mem_cons_of_mem _ b)
    have t := h e (a e List.mem_cons_self)
    simp only [DGraph.head,DGraph.tail,s] at t
    rw [Chain.weight_cons] at l
    have b := D.potential_lower A w h p r
    intro i m
    rcases List.mem_cons.mp m with g|g
    · subst i
      simp only [DGraph.head,DGraph.tail,s]
      linarith
    exact ih r (by linarith) i g

namespace CostNetwork
variable (C : CostNetwork V E) {f : E → ℝ} {δ : ℝ} {π : V → ℝ}

noncomputable def shifted (δ : ℝ) (i : E × Bool) := C.rate i + δ

theorem shift_weight (δ : ℝ) (p : C.walk x y) :
    p.pathWeight (C.shifted δ) = C.charge p + p.length * δ := by
  induction p with
  | nil => simp [charge,Chain.pathWeight,Chain.edges,Chain.length]
  | cons e s p ih =>
    rw [Chain.weight_cons,ih,charge,charge,Chain.weight_cons]
    simp only [Chain.length,Chain.edges,List.length_cons,Nat.cast_add,Nat.cast_one,shifted]
    ring

def Feasible (δ : ℝ) (π : V → ℝ) (f : E → ℝ) :=
  C.net.graph.paired.FeasiblePotential (C.available f) (C.shifted δ) π

def Exact (δ : ℝ) (π : V → ℝ) (i : E × Bool) :=
  π (C.net.graph.paired.head i) = π (C.net.graph.paired.tail i) + C.shifted δ i

theorem reverse_strict (t : 0 < δ) (i : E × Bool) (e : C.Exact δ π (i.1,!i.2)) :
    π (C.net.graph.paired.head i) < π (C.net.graph.paired.tail i) + C.shifted δ i := by
  rcases i with ⟨j,_|_⟩ <;>
    simp [Exact,DGraph.paired,DGraph.head,DGraph.tail,shifted,rate] at * <;> linarith

open scoped Classical in
noncomputable def tightEdges [Fintype E] (δ : ℝ) (π : V → ℝ) (f : E → ℝ) :=
  univ.filter (fun i => C.available f i ∧ C.Exact δ π i)

theorem tight_mem [Fintype E] {i : E × Bool} :
    i ∈ C.tightEdges δ π f ↔ C.available f i ∧ C.Exact δ π i := by simp [tightEdges]

variable [DecidableEq E] {p : C.walk x y} {s : ℝ}

theorem old_or_flipped (d : 0 ≤ s) (i : E × Bool) (a : C.available (C.revise f p s) i) :
    C.available f i ∨ (i.1,!i.2) ∈ p.edges := by
  apply or_iff_not_imp_right.mpr
  intro k
  rcases i with ⟨i,_|_⟩ <;>
    simp [available,CapacityNetwork.residual,C.directions] at a k ⊢
  · rw [if_neg k] at a
    split at a <;> linarith
  rw [if_neg k] at a
  split at a <;> linarith

theorem exhausted (r : C.net.graph.SignedPath p) {i : E × Bool} (m : i ∈ p.edges)
    (e : C.net.residual f i = s) : ¬ C.available (C.revise f p s) i := by
  subst s
  rcases i with ⟨i,_|_⟩
  · simp [available,CapacityNetwork.residual,C.directions,m,C.net.graph.signed_once r i m]
  have a : (i,false) ∉ p.edges := fun b => C.net.graph.signed_once r i b m
  simp [available,CapacityNetwork.residual,C.directions,m,a]

theorem fewer_tight [Fintype E] (t : 0 < δ) (h : C.Feasible δ π f)
    (a : C.net.OpenRoute f p) (l : π y = π x + p.pathWeight (C.shifted δ))
    (d : 0 ≤ s) (z : ∃ i ∈ p.edges, C.net.residual f i = s) :
    C.Feasible δ π (C.revise f p s) ∧
      (C.tightEdges δ π (C.revise f p s)).card < (C.tightEdges δ π f).card := by
  have u := C.net.graph.paired.tight_on_walk h p a.2 l
  constructor
  · intro i b
    exact (C.old_or_flipped d i b).elim (h i) (fun m => (C.reverse_strict t i (u _ m)).le)
  apply card_lt_card
  constructor
  · intro i m
    obtain ⟨b,e⟩ := C.tight_mem.mp m
    refine C.tight_mem.mpr ⟨?_,e⟩
    exact (C.old_or_flipped d i b).resolve_right (fun j => (C.reverse_strict t i (u _ j)).ne e)
  intro sub
  obtain ⟨i,m,e⟩ := z
  exact C.exhausted a.1 m e (C.tight_mem.mp (sub (C.tight_mem.mpr ⟨a.2 i m,u i m⟩))).1

end CostNetwork
end Xu
