import XuGraph.Chapter05.MatchedPoints
import XuGraph.Chapter01.OddCycleCounts

namespace Xu.UGraph
open Finset
variable {V E I : Type*} {G : UGraph V E} {M : Set E} {s : Finset E} {k n : ℕ}

theorem perfect_at (l : G.Loopless) : G.PerfectMatching M ↔
    ∀ x, ∃! e, e ∈ M ∧ G.Inc e x := by
  refine ⟨fun h x => ?_,fun h => ?_⟩
  · obtain ⟨e,m,i⟩ := h.2 x trivial
    exact ⟨e,⟨m,i⟩,fun _ g => h.1.free g.1 m g.2 i⟩
  obtain ⟨x⟩ := G.vertices
  obtain ⟨e,⟨m,_⟩,_⟩ := h x
  refine ⟨FreeEdges.matching (fun _ a _ b v i j => (h v).unique ⟨a,i⟩ ⟨b,j⟩) l ⟨e,m⟩,?_⟩
  intro v _
  obtain ⟨f,⟨r,t⟩,_⟩ := h v
  exact ⟨f,r,t⟩

def Resolution (G : UGraph V E) (f : E → I) := ∀ i, G.PerfectMatching {e | f e = i}

theorem resolution_at {f : E → I} (l : G.Loopless) : G.Resolution f ↔
    ∀ i x, ∃! e, f e = i ∧ G.Inc e x := by
  simp only [Resolution,perfect_at l,Set.mem_setOf_eq]

variable [DecidableEq V]

def Factor (G : UGraph V E) (k : ℕ) (s : Finset E) := ∀ x, G.degreeOn s x = k

theorem factor_iff : G.Factor k s ↔ (G.onEdges s).Regular k := by
  classical
  have eq (x : V) : G.degreeOn s x = (G.onEdges s).degree x :=
    sum_subtype s (p := fun e => e ∈ s) (fun _ => Iff.rfl) (fun e => multiplicity x (G.ends e))
  simp only [Factor,Regular,eq]

theorem one_factor (l : G.Loopless) : G.Factor 1 s ↔ G.PerfectMatching (s : Set E) := by
  classical
  rw [perfect_at l,Factor]
  refine forall_congr' fun x => ?_
  have u : G.degreeOn s x = (s.filter (fun e => G.Inc e x)).card := by
    simp only [degreeOn,G.mult_inc l,card_filter]
  rw [u,card_eq_one]
  constructor
  · rintro ⟨e,t⟩
    have a (f : E) : f ∈ s ∧ G.Inc f x ↔ f = e := by rw [← mem_filter (p := fun i => G.Inc i x),t,mem_singleton]
    exact ⟨e,(a e).mpr rfl,fun f h => (a f).mp h⟩
  rintro ⟨e,b,h⟩
  exact ⟨e,by ext f;rw [mem_filter,mem_singleton];exact ⟨h _,by rintro rfl;exact b⟩⟩

variable [Fintype E]

def Factorable (G : UGraph V E) (k : ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : E → Fin n, ∀ i, G.Factor k (univ.filter (fun e => f e = i))

theorem Resolution.factorable [Fintype I] [Nonempty I] {f : E → I} (a : G.Resolution f) :
    G.Factorable 1 := by
  let q := Fintype.equivFin I
  refine ⟨_,Fintype.card_pos,fun e => q (f e),fun i => ?_⟩
  have g := a (q.symm i)
  rw [one_factor g.1.1]
  simpa only [coe_filter,mem_univ,true_and,Equiv.eq_symm_apply] using g

theorem regular_of_partition {f : E → Fin n}
    (t : ∀ i, G.Factor k (univ.filter (fun e => f e = i))) : G.Regular (n*k) := by
  intro x
  have a := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => t i x)
  simp only [degreeOn,sum_filter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  rw [sum_comm] at a
  simpa only [sum_ite_eq,mem_univ,if_true,degree] using a

theorem Factorable.regular (h : G.Factorable k) : ∃ n, 0 < n ∧ G.Regular (n*k) := by
  obtain ⟨n,p,f,t⟩ := h
  exact ⟨n,p,regular_of_partition t⟩

end Xu.UGraph
