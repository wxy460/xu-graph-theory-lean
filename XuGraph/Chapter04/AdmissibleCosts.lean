import XuGraph.Chapter01.Decomposition
import XuGraph.Chapter02.WeightedPaths
import Mathlib.Data.Real.Basic

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) (A : E → Prop) (w : E → ℝ)
  {x y z : V}

def Allowed (p : D.DirectedWalk x y) := ∀ e ∈ p.edges, A e

def FeasiblePotential (π : V → ℝ) :=
  ∀ e, A e → π (D.head e) ≤ π (D.tail e) + w e

def Conservative :=
  ∀ ⦃v⦄ (p : D.DirectedWalk v v), D.Allowed A p → p.vertices.tail.Nodup → 0 ≤ p.pathWeight w

def NegativeCycle :=
  ∃ v, ∃ p : D.DirectedWalk v v, D.Allowed A p ∧ p.Cycle ∧ p.pathWeight w < 0

theorem potential_lower {π : V → ℝ} (h : D.FeasiblePotential A w π)
    (p : D.DirectedWalk x y) (a : D.Allowed A p) :
    π y ≤ π x + p.pathWeight w := by
  induction p with
  | nil => simp [Chain.pathWeight,Chain.edges]
  | cons e t p ih =>
    have b := h e (a e List.mem_cons_self)
    simp only [head,tail,t] at b
    rw [Chain.weight_cons]
    exact (ih (fun i j => a i (List.mem_cons_of_mem _ j))).trans
      (by rw [← add_assoc];exact add_le_add_left b _)

theorem potential_excludes {π : V → ℝ} (h : D.FeasiblePotential A w π) :
    ¬ D.NegativeCycle A w := by
  rintro ⟨v,p,a,_,b⟩
  linarith [D.potential_lower A w h p a]

theorem conservative_of_no_negative (h : ¬ D.NegativeCycle A w) :
    D.Conservative A w := by
  intro v p a d
  by_contra! k
  have q := d
  rw [D.head_sequence,List.tail_cons] at q
  exact h ⟨v,p,a,⟨rfl,List.Nodup.of_map _ q,(List.dropLast_sublist _).nodup d⟩,k⟩

theorem erase_nonnegative (h : D.Conservative A w) (p : D.DirectedWalk x y)
    (a : D.Allowed A p) :
    ∃ q : D.DirectedWalk x y, D.Allowed A q ∧ q.Simple ∧ q.pathWeight w ≤ p.pathWeight w := by
  obtain ⟨q,L,t,r,l⟩ := p.extract_loops
  have ok : ∀ i ∈ q.edges ++ L.flatMap Chain.LoopPart.edges, A i :=
    fun i j => a i (l.mem_iff.mpr j)
  refine ⟨q,fun i j => ok i (List.mem_append_left _ j),t,?_⟩
  have b (c : D.LoopPart) (u : c ∈ L) : 0 ≤ (c.edges.map w).sum :=
    h c.walk (fun i j => ok i (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨c,u,j⟩))) (r c u).2
  have pos : 0 ≤ ((L.flatMap Chain.LoopPart.edges).map w).sum := by
    clear ok l r
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append]
      exact add_nonneg (b c List.mem_cons_self)
        (ih (fun i j => b i (List.mem_cons_of_mem _ j)))
  unfold Chain.pathWeight
  rw [(l.map w).sum_eq,List.map_append,List.sum_append]
  exact le_add_of_nonneg_right pos

variable [Fintype E]

theorem least_from (h : D.Conservative A w) (B : V → Prop)
    (ne : ∃ v, B v ∧ ∃ p : D.DirectedWalk v y, D.Allowed A p) :
    ∃ v, B v ∧ ∃ p : D.DirectedWalk v y, D.Allowed A p ∧ p.Simple ∧
      ∀ u, B u → ∀ q : D.DirectedWalk u y, D.Allowed A q → p.pathWeight w ≤ q.pathWeight w := by
  classical
  let S := {r | ∃ v, B v ∧ ∃ p : D.DirectedWalk v y,
    D.Allowed A p ∧ p.Simple ∧ p.pathWeight w = r}
  have sub : S ⊆ Set.range (fun l : Finset E => ∑ e ∈ l, w e) := by
    rintro _ ⟨v,_,p,_,t,rfl⟩
    exact ⟨p.edges.toFinset,List.sum_toFinset w (p.simple_path D.compatible t).1⟩
  have z : S.Nonempty := by
    obtain ⟨v,b,p,a⟩ := ne
    obtain ⟨q,c,d,_⟩ := D.erase_nonnegative A w h p a
    exact ⟨_,v,b,q,c,d,rfl⟩
  obtain ⟨_,⟨v,b,p,a,t,rfl⟩,m⟩ := ((Set.finite_range _).subset sub).exists_minimal z
  refine ⟨v,b,p,a,t,?_⟩
  intro u g q i
  obtain ⟨s,c,d,l⟩ := D.erase_nonnegative A w h q i
  refine le_trans (le_of_not_gt ?_) l
  exact fun j => j.not_ge (m ⟨u,g,s,c,d,rfl⟩ j.le)

theorem potential_of_conservative (h : D.Conservative A w) :
    ∃ π, D.FeasiblePotential A w π := by
  have e (x : V) : ∃ d, (∃ v, ∃ p : D.DirectedWalk v x,
      D.Allowed A p ∧ p.pathWeight w = d) ∧
      ∀ u, ∀ q : D.DirectedWalk u x, D.Allowed A q → d ≤ q.pathWeight w := by
    obtain ⟨v,_,p,a,_,l⟩ := D.least_from A w h (fun _ => True)
      (y := x) ⟨x,trivial,.nil _,by simp [Allowed,Chain.edges]⟩
    exact ⟨_,⟨v,p,a,rfl⟩,fun u => l u trivial⟩
  choose π c b using e
  refine ⟨π,fun i k => ?_⟩
  obtain ⟨v,p,a,t⟩ := c (D.tail i)
  have u : D.ends i = (D.tail i,D.head i) := rfl
  have r : D.Allowed A (p.snoc i u) := by
    intro j g
    simp [Chain.snoc,Chain.append_edges,Chain.edges] at g
    exact g.elim (a j) (fun e => e.symm ▸ k)
  simpa [Chain.weight_snoc,t] using b (D.head i) v (p.snoc i u) r

theorem conservative_iff : D.Conservative A w ↔ ¬ D.NegativeCycle A w := by
  refine ⟨fun h => ?_,D.conservative_of_no_negative A w⟩
  obtain ⟨_,t⟩ := D.potential_of_conservative A w h
  exact D.potential_excludes A w t

end Xu.DGraph
