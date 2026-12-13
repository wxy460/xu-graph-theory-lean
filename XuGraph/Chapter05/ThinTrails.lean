import XuGraph.Chapter05.SwitchMass

namespace Xu.Alternation
open Set
open scoped Classical symmDiff
noncomputable section
variable {V E : Type*} {G : UGraph V E} {M N D : Set E} {x y v : V}
  {p : G.Walk x y} {e : E}

def Thin (G : UGraph V E) (D : Set E) :=
  ∀ v, (incidences G D v).ncard ≤ 2

def Whole (G : UGraph V E) (D : Set E) {x y : V} (p : G.Walk x y) :=
  p.Trail ∧ p.edgeSupport ⊆ D ∧ ∀ v ∈ p.vertices, ∀ e ∈ D, G.Inc e v → e ∈ p.edges

variable [Finite E]

theorem thin_diff (m : G.FreeEdges M) (n : G.FreeEdges N) (s : D ⊆ M ∆ N) :
    Thin G D := by
  intro v
  have i : incidences G D v ⊆ incidences G M v ∪ incidences G N v := by
    rintro e ⟨k,a⟩
    exact (symmDiff_subset_union (s k)).imp (fun t => ⟨t,a⟩) (fun t => ⟨t,a⟩)
  have r := (ncard_le_ncard i).trans (ncard_union_le _ _)
  have a := free_iff.mp m v
  have b := free_iff.mp n v
  omega

theorem trail_counts (t : p.Trail) (l : G.Loopless) (v : V) :
    (incidences G p.edgeSupport v).ncard + (if y = v then 1 else 0) =
      2*p.vertices.tail.count v + (if x = v then 1 else 0) := by
  have u (e : E) : UGraph.multiplicity v (G.ends e) = if G.Inc e v then 1 else 0 := by
    simp only [UGraph.Inc,G.pair e,Sym2.mem_iff]
    have h := l.diff e
    simp only [UGraph.multiplicity,Sym2.lift_mk]
    split_ifs <;> grind
  have k := G.walk_incidence_count p v
  rw [← k]
  congr 1
  have h := inc_weight G p.edgeSupport v
  rw [mass_trail t] at h
  rw [Chain.edgeSum]
  exact_mod_cast (show ((p.edges.map (fun e => UGraph.multiplicity v (G.ends e))).sum : ℤ) =
      ((incidences G p.edgeSupport v).ncard : ℤ) by
    simp only [u, Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact h).symm

theorem Thin.bound (d : Thin G D) (s : p.edgeSupport ⊆ D) (v : V) :
    (incidences G p.edgeSupport v).ncard ≤ 2 :=
  (ncard_le_ncard (t := incidences G D v) (fun _ a => ⟨s a.1,a.2⟩)).trans (d v)

theorem Thin.nodup (d : Thin G D) (l : G.Loopless) (t : p.Trail) (s : p.edgeSupport ⊆ D) :
    p.vertices.tail.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro v
  have m := trail_counts t l v
  have k := d.bound s v
  split_ifs at m <;> omega

theorem Thin.simple (d : Thin G D) (l : G.Loopless) (t : p.Trail) (s : p.edgeSupport ⊆ D)
    (a : x ≠ y) : p.Simple := by
  have m := trail_counts t l x
  have k := d.bound s x
  simp [a.symm] at m
  rw [Chain.Simple,p.first_tail,List.nodup_cons]
  refine ⟨fun i => ?_,d.nodup l t s⟩
  have := List.count_pos_iff.mpr i
  omega

theorem Thin.inside (d : Thin G D) (l : G.Loopless) (t : p.Trail) (s : p.edgeSupport ⊆ D)
    (i : v ∈ p.vertices) (a : x ≠ v) (b : y ≠ v) (m : e ∈ D) (j : G.Inc e v) :
    e ∈ p.edges := by
  have q : incidences G p.edgeSupport v ⊆ incidences G D v :=
    fun _ h => ⟨s h.1,h.2⟩
  have w := trail_counts t l v
  have k := d v
  simp [a,b] at w
  rw [p.first_tail] at i
  have pos := List.count_pos_iff.mpr ((List.mem_cons.mp i).resolve_left (Ne.symm a))
  have r := eq_of_subset_of_ncard_le q (by omega)
  have z : e ∈ incidences G p.edgeSupport v := r.symm ▸ (show e ∈ incidences G D v from ⟨m,j⟩)
  exact z.1

end
end Xu.Alternation
