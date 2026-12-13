import XuGraph.Chapter04.TwoCliques

namespace Xu.Parameters.Links
open Finset Sum
open scoped Classical
noncomputable section
variable {d b l : ℕ} (R : Links d b)

theorem count_across (f : Fin l → Fin (d+1)) (g : Fin l → Fin (b+1))
    (inj : ∀ i j, f i = f j → g i = g j → i = j) (r : ∀ x y, R x y ↔ ∃ i, f i = x ∧ g i = y) :
    (R.graph.cutFin (A d b)).card = l := by
  let e (i : Fin l) : R.cliques.edgeSet := ⟨s(inl (f i),inr (g i)),R.cliques.mem_edgeSet.mpr
    ((r _ _).mpr ⟨i,rfl,rfl⟩)⟩
  have ends (i : Fin l) : R.graph.ends (e i) = s(inl (f i),inr (g i)) := rfl
  symm
  rw [← card_fin l]
  apply card_bij (fun i _ => e i)
  · intro i _
    rw [R.graph.mem_cutFin,R.graph.sides (ends i)]
    simp [A]
  · intro i _ j _ w
    have t := congrArg R.graph.ends w
    rw [ends,ends,Sym2.eq_iff] at t
    obtain ⟨u,v⟩ := t.resolve_right (by simp)
    exact inj i j (inl.inj u) (inr.inj v)
  intro a w
  obtain ⟨u,m,v,n,t⟩ := R.graph.mem_cutFin.mp w
  cases u <;> cases v <;> simp [A] at m n
  rename_i x y
  have rxy : R x y := (R.adjacent _ _).mp ⟨a,t⟩
  obtain ⟨i,rfl,rfl⟩ := (r _ _).mp rxy
  exact ⟨i,mem_univ _,R.simple.2 ((ends i).trans t.symm)⟩

theorem in_left {x : Points d b} : x ∈ A d b ↔ ∃ u, x = inl u := by
  cases x <;> simp [A]

theorem in_right {x : Points d b} : x ∈ B d b ↔ ∃ v, x = inr v := by
  cases x <;> simp [B]

theorem across_min (ld : l ≤ d) (lb : l ≤ b) (e : (R.graph.cutFin (A d b)).card = l) :
    R.graph.edgeConnectivity = l := by
  have a : (↑(A d b) : Set (Points d b)).Nonempty := ⟨inl 0,by simp [A]⟩
  have c : (↑(A d b) : Set (Points d b))ᶜ.Nonempty := ⟨inr 0,by simp [A]⟩
  refine le_antisymm ((R.graph.edge_le a c).trans e.le) ?_
  rw [← R.graph.symmetric_edge]
  haveI : Nontrivial (Points d b) := ⟨inl 0,inr 0,by simp⟩
  apply R.graph.symmetric.k_edge_iff.mpr
  intro S h q
  rw [R.graph.symmetric_cut]
  by_cases t : ∃ x y, inl x ∈ S ∧ inl y ∉ S
  · obtain ⟨x,y,i,j⟩ := t
    have w : (A d b).card - 1 = d := by simp [A]
    rw [← w] at ld
    refine ld.trans (R.graph.clique_cut ?_ S (by simp [A]) (by simp [A]) i j)
    intro u m v n p
    obtain ⟨s,rfl⟩ := in_left.mp m
    obtain ⟨r,rfl⟩ := in_left.mp n
    exact (R.adjacent _ _).mpr (show s ≠ r from fun z => p (congrArg _ z))
  by_cases r : ∃ x y, inr x ∈ S ∧ inr y ∉ S
  · obtain ⟨x,y,i,j⟩ := r
    have w : (B d b).card - 1 = b := by simp [B]
    rw [← w] at lb
    refine lb.trans (R.graph.clique_cut ?_ S (by simp [B]) (by simp [B]) i j)
    intro u m v n p
    obtain ⟨s,rfl⟩ := in_right.mp m
    obtain ⟨r,rfl⟩ := in_right.mp n
    exact (R.adjacent _ _).mpr (show s ≠ r from fun z => p (congrArg _ z))
  push Not at t r
  have u : S = A d b ∨ S = (A d b : Set (Points d b))ᶜ := by
    obtain ⟨x,i⟩ := h
    obtain ⟨y,j⟩ := q
    change y ∉ S at j
    cases x <;> cases y
    · exact (j (t _ _ i)).elim
    · left
      ext v
      cases v with
      | inl l => simp [A,t _ l i]
      | inr b => simp [A,show inr b ∉ S from fun m => j (r _ _ m)]
    · right
      ext v
      cases v with
      | inl l => simp [A,show inl l ∉ S from fun m => j (t _ _ m)]
      | inr b => simp [A,r _ b i]
    exact (j (r _ _ i)).elim
  rcases u with rfl|rfl
  · exact e.ge
  have w : R.graph.cutFin (↑(A d b) : Set _)ᶜ = R.graph.cutFin (A d b) := by
    ext
    rw [R.graph.mem_cutFin,R.graph.mem_cutFin,R.graph.complement_cut]
  exact (congrArg card w |>.trans e).ge

end
end Xu.Parameters.Links
