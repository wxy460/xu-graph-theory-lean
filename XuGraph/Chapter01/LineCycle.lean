import XuGraph.Chapter01.LineGraph
import XuGraph.Chapter01.Connectivity
import Mathlib.Combinatorics.Hall.Finite

namespace Xu.UGraph
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : UGraph V E)

theorem cycle_assignment (s : G.Simple) (d : G.Regular 2) :
    ∃ f : V ≃ E, ∀ x, G.Inc (f x) x := by
  have hcard : Fintype.card V = Fintype.card E := by
    have := G.regular_count d
    unfold order size at this
    omega
  have hall (S : Finset V) : #S ≤ #(S.biUnion G.incidentEdges) := by
    let T := S.biUnion G.incidentEdges
    have le (e : E) :
        (∑ x ∈ S, multiplicity x (G.ends e)) ≤ if e ∈ T then 2 else 0 := by
      split
      · exact (sum_le_sum_of_subset (subset_univ S)).trans (multiplicity_sum _).le
      · rename_i ne
        apply le_of_eq
        apply sum_eq_zero
        intro x hx
        rw [G.mult_inc s.1]
        exact if_neg (fun m => ne (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,m⟩⟩))
    have count := sum_le_sum (s := univ) (fun e _ => le e)
    rw [sum_comm,← sum_filter] at count
    change (∑ x ∈ S, G.degree x) ≤ _ at count
    simp only [d _,sum_const,smul_eq_mul,
      show univ.filter (fun e => e ∈ T) = T by ext;simp] at count
    change #S ≤ #T
    omega
  obtain ⟨f,inj,inc⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,hcard⟩),
    fun x => (mem_filter.mp (inc x)).2⟩

theorem line_iso_of_regular (s : G.Simple) (d : G.Regular 2) :
    Nonempty (G.toSimpleGraph s ≃g G.line) := by
  obtain ⟨f,inc⟩ := G.cycle_assignment s d
  have chooseEnd {x y : V} {e : E} (h : G.ends e = s(x,y)) : f x = e ∨ f y = e := by
    obtain ⟨z,rfl⟩ := f.surjective e
    have m : z ∈ G.ends (f z) := inc z
    rw [h,Sym2.mem_iff] at m
    rcases m with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨⟨f,?_⟩⟩
  intro x y
  change G.line.Adj (f x) (f y) ↔ (G.toSimpleGraph s).Adj x y
  constructor
  · rintro ⟨ne,z,hx,hy⟩
    have xy : x ≠ y := fun eq => ne (congrArg f eq)
    have zx : z = x ∨ z = y := by
      by_contra! t
      have count := (G.incident_card s.1 z).trans (d z)
      have sub : {f x,f y,f z} ⊆ G.incidentEdges z := by
        simp only [insert_subset_iff,singleton_subset_iff,incidentEdges,mem_filter,mem_univ,true_and]
        exact ⟨hx,hy,inc z⟩
      have le := card_le_card sub
      rw [count] at le
      simp [ne,f.injective.ne t.1.symm,f.injective.ne t.2.symm] at le
    rcases zx with rfl|rfl
    · exact ⟨f y,(Sym2.mem_and_mem_iff xy).mp ⟨hy,inc y⟩⟩
    · exact ⟨f x,(Sym2.mem_and_mem_iff xy).mp ⟨inc x,hx⟩⟩
  · intro a
    refine ⟨f.injective.ne a.ne,?_⟩
    obtain ⟨e,h⟩ := a
    rcases chooseEnd h with h' | h' <;> subst e
    · exact ⟨y,by unfold Inc; rw [h];simp,inc y⟩
    · exact ⟨x,inc x,by unfold Inc; rw [h];simp⟩

theorem regular_of_line_iso (s : G.Simple)
    (i : G.toSimpleGraph s ≃g G.line) : G.Regular 2 := by
  classical
  have card : G.order = G.size := Fintype.card_congr i.toEquiv
  have total : (∑ e, G.line.degree e) = ∑ x, G.degree x :=
    (Fintype.sum_equiv i.toEquiv _ _ fun x => (G.simple_degree s x).trans (i.degree_eq x).symm).symm
  rw [G.line.sum_degrees_eq_twice_card_edges,G.handshaking] at total
  have eq : (∑ x, 4 * G.degree x) = ∑ x, ((G.degree x)^2+4) := by
    rw [← mul_sum,G.handshaking,sum_add_distrib,← G.line_size s,sum_const,card_univ,smul_eq_mul]
    unfold order at card
    omega
  have le (x : V) (_ : x ∈ univ) : 4 * G.degree x ≤ (G.degree x)^2+4 := by
    nlinarith [sq_nonneg ((G.degree x : ℤ)-2)]
  intro x
  have z := (sum_eq_sum_iff_of_le le).mp eq x (mem_univ _)
  nlinarith

def CycleGraph := G.Connected ∧ G.Regular 2

theorem line_iso_iff (s : G.Simple) (c : G.Connected) :
    Nonempty (G.toSimpleGraph s ≃g G.line) ↔ G.CycleGraph :=
  ⟨fun ⟨i⟩ => ⟨c,G.regular_of_line_iso s i⟩,fun h => G.line_iso_of_regular s h.2⟩

end Xu.UGraph
