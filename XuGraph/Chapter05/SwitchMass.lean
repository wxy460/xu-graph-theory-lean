import XuGraph.Chapter05.Alternating

namespace Xu.Alternation
open Set
open scoped Classical symmDiff
noncomputable section
variable {V E : Type*} {G : UGraph V E} {M T : Set E} {x y z : V}
  {a b : Bool} {p : G.Walk x y}

def sign (b : Bool) : ℤ := if b then -1 else 1

def signed (M : Set E) (f : E → ℤ) (e : E) := if e ∈ M then -f e else f e

theorem Run.weight (h : Run M Mᶜ a b p.edges) {f : E → ℤ} {g : V → ℤ}
    (r : ∀ e i j, G.step e i j → f e = g i + g j) :
    (p.edges.map (signed M f)).sum = sign a * g x - sign b * g y := by
  induction p generalizing a with
  | nil =>
    change a = b at h
    simp [h,Chain.edges]
  | @cons i j k e t q ih =>
    rw [Chain.edges,List.map_cons,List.sum_cons,ih h.2]
    have u := h.1
    cases a
    · change e ∉ M at u
      simp [signed,u,r e i j t,sign]; ring
    change e ∈ M at u
    simp [signed,u,r e i j t,sign]; ring

variable [Finite E]

def mass (M : Set E) (w : E → ℤ) := ∑ e ∈ (Set.toFinite M).toFinset, w e

theorem mass_univ [Fintype E] (M : Set E) (w : E → ℤ) :
    mass M w = ∑ e, if e ∈ M then w e else 0 := by
  rw [mass,← Finset.sum_filter]
  congr 1
  ext
  simp

theorem difference (M T : Set E) (w : E → ℤ) :
    mass (M ∆ T) w = mass M w + mass T (signed M w) := by
  letI := Fintype.ofFinite E
  simp only [mass_univ,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases h : e ∈ M <;> by_cases u : e ∈ T <;> simp [mem_symmDiff,h,u,signed]

theorem mass_const (M : Set E) (n : ℤ) :
    mass M (fun _ => n) = (M.ncard : ℤ)*n := by
  simp [mass,ncard_eq_toFinset_card M (Set.toFinite M)]

theorem mass_trail (t : p.Trail) (w : E → ℤ) :
    mass p.edgeSupport w = (p.edges.map w).sum := by
  have q : (Set.toFinite p.edgeSupport).toFinset = p.edges.toFinset := by
    ext; simp [Chain.mem_edgeSupport]
  rw [mass,q,List.sum_toFinset _ t]

theorem Run.switch (h : Run M Mᶜ a b p.edges) (t : p.Trail) {f : E → ℤ} {g : V → ℤ}
    (r : ∀ e i j, G.step e i j → f e = g i + g j) :
    mass (UGraph.switched M p) f = mass M f + (sign a * g x - sign b * g y) := by
  rw [UGraph.switched,difference,mass_trail t,h.weight r]

theorem Run.size (h : Run M Mᶜ a b p.edges) (t : p.Trail) :
    2*((UGraph.switched M p).ncard : ℤ) = 2*(M.ncard : ℤ) + sign a - sign b := by
  have k := h.switch (f := fun _ => 2) (g := fun _ => 1) t (by intros;rfl)
  simp only [mass_const,mul_one] at k
  omega

def incidences (G : UGraph V E) (M : Set E) (v : V) := {e ∈ M | G.Inc e v}

theorem inc_weight (G : UGraph V E) (M : Set E) (v : V) :
    mass M (fun e => if G.Inc e v then 1 else 0) =
      ((incidences G M v).ncard : ℤ) := by
  letI := Fintype.ofFinite E
  rw [← mul_one ((incidences G M v).ncard : ℤ),← mass_const]
  simp only [mass_univ,incidences,mem_setOf_eq]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases u : e ∈ M <;> simp [u]

theorem Run.at_vertex (h : Run M Mᶜ a b p.edges) (t : p.Trail)
    (l : G.Loopless) (v : V) :
    ((incidences G (UGraph.switched M p) v).ncard : ℤ) =
    ((incidences G M v).ncard : ℤ) +
      ((if x = v then sign a else 0) - (if y = v then sign b else 0)) := by
  have k := h.switch (f := fun e => if G.Inc e v then 1 else 0)
    (g := fun u => if u = v then 1 else 0) t (by
      intro e i j r
      have d : i ≠ j := fun z => l e (by rw [UGraph.Loop,r,Sym2.mk_isDiag_iff,z])
      simp only [UGraph.Inc,r,Sym2.mem_iff]
      by_cases u : i = v
      · subst i;simp [d.symm]
      by_cases w : j = v
      · subst j;simp [u]
      simp [u,w,Ne.symm u,Ne.symm w])
  simpa only [inc_weight,mul_ite,mul_one,mul_zero] using k

theorem free_iff : G.FreeEdges M ↔ ∀ v, (incidences G M v).ncard ≤ 1 := by
  simp only [ncard_le_one_iff_subsingleton]
  exact ⟨fun h _ _ a _ b => h a.1 b.1 a.2 b.2,fun h _ a _ b v i j => h v ⟨a,i⟩ ⟨b,j⟩⟩

theorem unsat_iff : G.Unsaturated M x ↔ (incidences G M x).ncard = 0 := by
  rw [ncard_eq_zero]
  exact ⟨fun h => eq_empty_iff_forall_notMem.mpr fun e a => h ⟨e,a.1,a.2⟩,
    by rintro h ⟨e,i,j⟩;exact notMem_empty e (h ▸ (show e ∈ incidences G M x from ⟨i,j⟩))⟩

end
end Xu.Alternation
