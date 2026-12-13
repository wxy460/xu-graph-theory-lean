import XuGraph.Chapter05.TourBound

namespace Xu.Salesman
open Finset
variable {V I E W : Type*} {G : UGraph I E} {x y : V} {d : V → V → W} {w : E → W}
    {r : List V} {f : I → V} {T : Finset E} {b : W}

theorem omit_vertex (inj : Function.Injective f) (h : ∀ v, (∃ i, f i = v) ↔ v ≠ x)
    (a : Visits x r) :
    ∃ l : List I, l.map f = r ∧ l.Nodup ∧ ∀ i, i ∈ l := by
  have k (q : List V) (t : x ∉ q) : ∃ l : List I, l.map f = q := by
    induction q with
    | nil => exact ⟨[],rfl⟩
    | cons v l ih =>
      obtain ⟨g,z⟩ := ih (fun m => t (List.mem_cons_of_mem v m))
      obtain ⟨i,u⟩ := (h v).mpr (by rintro rfl;exact t List.mem_cons_self)
      exact ⟨i :: g,by rw [List.map_cons,z,u]⟩
  obtain ⟨l,u⟩ := k r (List.nodup_cons.mp a.1).1
  refine ⟨l,u,List.Nodup.of_map f (u.symm ▸ (List.nodup_cons.mp a.1).2),fun i => ?_⟩
  have m : f i ∈ r := (List.mem_cons.mp (a.2 (f i))).resolve_left ((h _).mp ⟨i,rfl⟩)
  rw [← u,List.mem_map] at m
  obtain ⟨j,v,t⟩ := m
  exact inj t ▸ v

theorem split_omit [Fintype V] (n : 3 ≤ Fintype.card V)
    (inj : Function.Injective f) (h : ∀ v, (∃ i, f i = v) ↔ v ≠ x) (a : Visits x r) :
    ∃ i j l, i ≠ j ∧ Visits j (i :: l) ∧ r = (i :: (l ++ [j])).map f := by
  obtain ⟨l,b,u,t⟩ := omit_vertex inj h a
  have e := a.length
  rw [← b,List.length_map] at e
  cases l with
  | nil => simp at e; omega
  | cons i l =>
    have m : l ≠ [] := by rintro rfl;simp at e;omega
    obtain ⟨l,j,q⟩ : ∃ p j, p ++ [j] = l := ⟨_,_,List.dropLast_append_getLast m⟩
    subst_vars
    refine ⟨i,j,l,fun v => (List.nodup_cons.mp u).1 (List.mem_append_right _ (by simp [v])),
      ⟨List.nodup_append_comm.mp (show ((i :: l) ++ [j]).Nodup from u),fun v => ?_⟩,rfl⟩
    exact (List.perm_append_comm (l₁ := [j]) (l₂ := i :: l)).mem_iff.mpr (t v)

variable [AddCommMonoid W] [LinearOrder W]

omit [LinearOrder W] in
theorem map_via (d : V → V → W) (f : I → V) (i j : I) (l : List I) :
    via d (f i) (l.map f) (f j) = via (fun i j => d (f i) (f j)) i l j := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih => rw [List.map_cons,via,via,ih]

theorem one_tree [Fintype I] [Fintype V] [IsOrderedCancelAddMonoid W]
    (n : 3 ≤ Fintype.card V) (inj : Function.Injective f)
    (h : ∀ v, (∃ i, f i = v) ↔ v ≠ x) (c : G.Complete)
    (k : Represents G w (fun i j => d (f i) (f j))) (m : G.MinimumTree w T)
    (low : ∀ i j, i ≠ j → b ≤ d x (f i) + d (f j) x) (a : Visits y r) :
    T.sum w + b ≤ via d y r y := by
  obtain ⟨q,u,z⟩ := reroot d a x
  obtain ⟨i,j,l,v,t,rfl⟩ := split_omit n inj h u
  rw [← z,List.map_cons,List.map_append,List.map_singleton,via,split,via,map_via,
    ← add_assoc,add_comm (d x _),add_assoc]
  exact add_le_add (first_bound c k m t) (low i j v)

end Xu.Salesman
