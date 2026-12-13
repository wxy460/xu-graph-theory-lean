import XuGraph.Chapter05.SwitchMass

namespace Xu
open Set Alternation
variable {V E : Type*} {G : UGraph V E} {M : Set E} {x y : V} {p : G.Walk x y}

namespace Alternation
variable [Finite E]

theorem sat_iff {v : V} : G.Saturated M v ↔ 0 < (incidences G M v).ncard := by
  rw [Nat.pos_iff_ne_zero,← not_iff_not]
  exact unsat_iff.trans (not_not.symm)

theorem Run.delete_ends (r : Run M Mᶜ true false p.edges)
    (t : p.Trail) (l : G.Loopless) (m : G.FreeEdges M) :
    G.FreeEdges (UGraph.switched M p) ∧ M.ncard = (UGraph.switched M p).ncard+1 := by
  have k := r.size t
  simp only [sign,if_true,Bool.false_eq_true,if_false] at k
  refine ⟨free_iff.mpr fun v => ?_,by omega⟩
  have u := r.at_vertex t l v
  have w := free_iff.mp m v
  simp only [sign,if_true,Bool.false_eq_true,if_false] at u
  split_ifs at u <;> omega

theorem Run.move (r : Run M Mᶜ false false p.edges)
    (t : p.Trail) (l : G.Loopless) (m : G.FreeEdges M) (i : G.Unsaturated M x)
    (d : x ≠ y) :
    G.FreeEdges (UGraph.switched M p) ∧ (UGraph.switched M p).ncard = M.ncard ∧
      G.matchedPoints (UGraph.switched M p) = insert x (G.matchedPoints M \ {y}) := by
  have u := unsat_iff.mp i
  have k := r.size t
  refine ⟨free_iff.mpr fun v => ?_,by omega,?_⟩
  · have w := free_iff.mp m v
    have h := r.at_vertex t l v
    by_cases e : x = v
    · subst v;simp [sign,d.symm] at h;omega
    simp [sign,e] at h
    split_ifs at h <;> omega
  ext v
  simp only [UGraph.matchedPoints,mem_setOf_eq,mem_insert_iff,mem_diff,mem_singleton_iff,sat_iff]
  have h := r.at_vertex t l v
  have w := free_iff.mp m v
  by_cases e : x = v
  · subst v;simp [sign,d.symm] at h;simp;omega
  by_cases j : y = v
  · subst v;simp [sign,e] at h;simp [Ne.symm e];omega
  simp [e,j] at h
  simp [Ne.symm e,Ne.symm j,h]

end Alternation

namespace UGraph
variable [Finite E]

theorem Augmenting.increase (h : G.Augmenting M p) (l : G.Loopless) (m : G.FreeEdges M) :
    G.Matching (switched M p) ∧ (switched M p).ncard = M.ncard + 1 ∧
      G.matchedPoints (switched M p) = insert x (insert y (G.matchedPoints M)) := by
  have t := h.1.1.1
  have r := h.run
  obtain ⟨_,d,i,j⟩ := h
  have k := r.size t
  simp [sign] at k
  have b : (switched M p).ncard = M.ncard + 1 := by omega
  have u := unsat_iff.mp i
  have v := unsat_iff.mp j
  refine ⟨FreeEdges.matching (free_iff.mpr ?_) l
    ((ncard_pos (Set.toFinite _)).mp (by omega)),b,?_⟩
  · intro w
    have f := free_iff.mp m w
    have a := r.at_vertex t l w
    by_cases e : x = w
    · subst w;simp [d.symm,sign] at a;omega
    by_cases g : y = w
    · subst w;simp [d,sign] at a;omega
    simp [e,g] at a
    omega
  ext w
  simp only [matchedPoints,mem_setOf_eq,mem_insert_iff,sat_iff]
  have a := r.at_vertex t l w
  by_cases e : x = w
  · subst w;simp [d.symm,sign] at a;simp;omega
  by_cases g : y = w
  · subst w;simp [d,sign] at a;simp;omega
  simp [e,g] at a
  simp [Ne.symm e,Ne.symm g,a]

theorem MaximumMatching.no_augmentation (k : G.MaximumMatching M) :
    ¬G.HasAugmentation M := by
  rintro ⟨x,y,p,t⟩
  obtain ⟨m,b,_⟩ := t.increase k.1.1 k.1.free
  have h := k.2 _ m
  omega

end UGraph
end Xu
