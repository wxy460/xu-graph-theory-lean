import XuGraph.Chapter03.FaryPlot

namespace Xu.Fary
open Set
noncomputable section
variable {V : Type*} {A : V → V → Prop} {P Q : V → ℂ} {S : Set V}
  {x v a b : V} {l h p : List V}

def before (P : V → ℂ) (a b : V) := (P a).re < (P b).re

structure Drawing (A : V → V → Prop) (P : V → ℂ) (S : Set V) (l : List V) : Prop
    extends Plot A P S where
  domain : ∀ v ∈ l, v ∈ S
  sorted : l.Pairwise (before P)
  exposed : ∀ v ∈ l, Visible A P S v

theorem Drawing.smaller (d : Drawing A P S p) (m : l.Sublist p) : Drawing A P S l :=
  ⟨d.toPlot,fun _ i => d.domain _ (m.subset i),d.sorted.sublist m,
    fun _ i => d.exposed _ (m.subset i)⟩

theorem sorted_last (d : (l ++ [a]).Pairwise (before P)) (m : v ∈ l ++ [a]) :
    (P v).re ≤ (P a).re := by
  rcases List.mem_append.mp m with m|m
  · exact le_of_lt ((List.pairwise_append.mp d).2.2 _ m _ List.mem_cons_self)
  rw [List.mem_singleton.mp m]

theorem sorted_first (d : (a :: l).Pairwise (before P)) (m : v ∈ a :: l) :
    (P a).re ≤ (P v).re := by
  rcases List.mem_cons.mp m with rfl|m
  · exact le_rfl
  exact le_of_lt ((List.pairwise_cons.mp d).1 _ m)

theorem peak_order (d : Drawing A P S ((l ++ [a]) ++ p ++ b :: h)) (m : EqOn Q P S)
    (e : (P a).re < (Q x).re) (f : (Q x).re < (P b).re) :
    ((l ++ [a]) ++ x :: b :: h).Pairwise (before Q) := by
  obtain ⟨u,w,_⟩ := List.pairwise_append.mp d.sorted
  have il := (List.pairwise_append.mp u).1
  have eq {v} (i : v ∈ l ++ [a]) := m (d.domain v (List.mem_append_left _
    (List.mem_append_left _ i)))
  have eq' {v} (i : v ∈ b :: h) := m (d.domain v (List.mem_append_right _ i))
  have lt1 {v} (i : v ∈ l ++ [a]) : before Q v x := by
    rw [before,eq i];exact lt_of_le_of_lt (sorted_last il i) e
  have lt2 {v} (i : v ∈ b :: h) : before Q x v := by
    rw [before,eq' i];exact lt_of_lt_of_le f (sorted_first w i)
  apply List.pairwise_append.mpr
  refine ⟨?_,List.pairwise_cons.mpr ⟨fun _ i => lt2 i,?_⟩,?_⟩
  · exact il.imp_of_mem fun i j g => by rw [before,eq i,eq j];exact g
  · exact w.imp_of_mem fun i j g => by rw [before,eq' i,eq' j];exact g
  intro v i y j
  rcases List.mem_cons.mp j with rfl|j
  · exact lt1 i
  exact lt_trans (lt1 i) (lt2 j)

variable [Finite V]

theorem insert_high (w : Plot A P S) (sym : Symmetric A) (n : ¬A x x) (u : x ∉ S)
    (seen : ∀ v ∈ S, A x v → Visible A P S v)
    (T : Set ℝ) (f : T.Infinite) :
    ∃ Q : V → ℂ, Plot A Q (insert x S) ∧ EqOn Q P S ∧ (Q x).re ∈ T ∧ Above P S (Q x) := by
  classical
  obtain ⟨z,j,t⟩ := f.exists_notMem_finite (Set.finite_range fun v => (P v).re)
  obtain ⟨a,k,v⟩ := w.inj.above z
  let Q := Function.update P x a
  have i : Q x = a := Function.update_self _ _ _
  have r : EqOn Q P S := fun t m => Function.update_of_ne (show t ≠ x from fun e => u (e ▸ m)) _ _
  have e : (Q x).re = z := by rw [i,k]
  have h : Above P S (Q x) := i.symm ▸ v
  exact ⟨Q,w.add sym n seen r (fun y _ w1 => t ⟨y,w1.symm.trans e⟩) h,r,e.symm ▸ j,h⟩

theorem Drawing.raise (d : Drawing A P S ((l ++ [a]) ++ p ++ b :: h))
    (sym : Symmetric A) (n : ¬A x x) (u : x ∉ S)
    (near : ∀ v ∈ S, A x v → v = a ∨ v ∈ p ∨ v = b) :
    ∃ Q, Drawing A Q (insert x S) ((l ++ [a]) ++ x :: b :: h) := by
  have v0 (v : V) (i : v ∈ S) (j : A x v) : Visible A P S v := by
    apply d.exposed
    have k := near _ i j
    simp;tauto
  obtain ⟨r,t,k⟩ := List.pairwise_append.mp d.sorted
  have w : before P a b := k a (by simp) b List.mem_cons_self
  obtain ⟨Q,g,m,⟨e,f⟩,z⟩ := insert_high d.toPlot sym n u v0 _ (Set.Ioo_infinite w)
  have s1 := List.pairwise_append.mp r
  have bounds (v : V) (i : v ∈ S) (j : A x v) :
      (P a).re ≤ (P v).re ∧ (P v).re ≤ (P b).re := by
    rcases near _ i j with rfl|y|rfl
    · exact ⟨le_rfl,le_of_lt w⟩
    · exact ⟨le_of_lt (s1.2.2 a (by simp) v y),
        le_of_lt (k v (List.mem_append_right _ y) _ List.mem_cons_self)⟩
    exact ⟨le_of_lt w,le_rfl⟩
  refine ⟨Q,g,?_,peak_order d m e f,?_⟩
  · intro v i
    rcases List.mem_append.mp i with a|a
    · exact .inr (d.domain _ (List.mem_append_left _ (List.mem_append_left _ a)))
    rcases List.mem_cons.mp a with rfl|a
    · exact .inl rfl
    exact .inr (d.domain _ (List.mem_append_right _ a))
  intro v i
  rcases List.mem_append.mp i with y|y
  · have j := List.mem_append_left (b :: h) (List.mem_append_left p y)
    have o := sorted_last s1.1 y
    exact visible_old sym n m g.inj (d.domain v j) (d.exposed v j)
      fun _ i a => .inr ⟨o.trans (bounds _ i a).1,o.trans e.le⟩
  rcases List.mem_cons.mp y with rfl|y
  · exact visible_high z m
  have j := List.mem_append_right ((l ++ [a]) ++ p) y
  have o := sorted_first t y
  exact visible_old sym n m g.inj (d.domain v j) (d.exposed v j)
    fun _ i a => .inl ⟨(bounds _ i a).2.trans o,f.le.trans o⟩

end
end Xu.Fary
