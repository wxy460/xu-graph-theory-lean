import XuGraph.Chapter01.Tournaments
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LineGraph

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y : V} {e f : E}

def line : SimpleGraph E where
  Adj := G.EdgeAdj
  symm _ _ h := by
    obtain ⟨ne,z,a,b⟩ := h
    exact ⟨ne.symm,z,b,a⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem line_order [Fintype E] : Fintype.card E = G.size := rfl

theorem line_adj (a : G.ends e = s(x,y)) :
    G.line.Adj e f ↔ e ≠ f ∧ (G.Inc f x ∨ G.Inc f y) := by
  change G.EdgeAdj e f ↔ _
  unfold EdgeAdj Inc
  rw [a]
  simp only [Sym2.mem_iff,or_and_right,exists_or,exists_eq_left]

theorem line_star (x : V) :
    G.line.induce {e | G.Inc e x} = ⊤ := by
  ext a b
  exact ⟨fun h => fun eq => h.1 (congrArg Subtype.val eq),
    fun ne => ⟨fun eq => ne (Subtype.ext eq),x,a.property,b.property⟩⟩

theorem incident_unique (s : G.Simple) (ne : x ≠ y) (ex : G.Inc e x) (ey : G.Inc e y)
    (fx : G.Inc f x) (fy : G.Inc f y) : e = f :=
  s.2 (((Sym2.mem_and_mem_iff ne).mp ⟨ex,ey⟩).trans
    ((Sym2.mem_and_mem_iff ne).mp ⟨fx,fy⟩).symm)

instance [DecidableEq V] (x : V) : DecidablePred (fun e => G.Inc e x) :=
  fun _ => inferInstanceAs (Decidable (_ ∈ G.ends _))

instance [Fintype V] [DecidableEq V] [DecidableEq E] : DecidableRel G.line.Adj :=
  fun _ _ => by change Decidable (G.EdgeAdj _ _); unfold EdgeAdj Inc; infer_instance

variable [DecidableEq V]

theorem mult_inc (loops : ∀ a, ¬ G.Loop a) (x : V) (e : E) :
    multiplicity x (G.ends e) = if G.Inc e x then 1 else 0 := by
  have ne := loops e
  unfold Loop at ne
  change multiplicity x (G.ends e) = if x ∈ G.ends e then 1 else 0
  generalize G.ends e = p at ne ⊢
  induction p using Sym2.inductionOn with
  | _ a b =>
    change a ≠ b at ne
    by_cases ha : a = x
    · subst a
      simp [multiplicity,ne,Ne.symm ne]
    by_cases hb : b = x
    · subst b
      simp [multiplicity,ha]
    simp [multiplicity,ha,hb,Ne.symm ha,Ne.symm hb]

variable [Fintype E]

def incidentEdges (x : V) := univ.filter fun e => G.Inc e x

theorem incident_card (loops : ∀ a, ¬ G.Loop a) (x : V) :
    #(G.incidentEdges x) = G.degree x := by
  rw [incidentEdges,card_filter,degree]
  exact sum_congr rfl fun e _ => (G.mult_inc loops x e).symm

variable [Fintype V] [DecidableEq E]

theorem line_degree_add (s : G.Simple) (a : G.ends e = s(x,y)) :
    G.line.degree e + 2 = G.degree x + G.degree y := by
  have ne : x ≠ y := by
    have no := s.1 e
    unfold Loop at no
    rw [a] at no
    exact no
  obtain ⟨ex,ey⟩ := (Sym2.mem_and_mem_iff ne).mpr a
  change G.Inc e x at ex
  change G.Inc e y at ey
  have two : (2 : ℕ) = ∑ f, if e = f then 2 else 0 := by simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,
    card_filter,two,degree,degree,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  rw [G.mult_inc s.1,G.mult_inc s.1]
  by_cases eq : e = f
  · subst f
    rw [if_neg (G.line.loopless.irrefl _),if_pos rfl,if_pos ex,if_pos ey]
  rw [if_neg eq,add_zero]
  have iff := (G.line_adj (f := f) a).trans (and_iff_right eq)
  have dis : ¬ (G.Inc f x ∧ G.Inc f y) :=
    fun h => eq (G.incident_unique s ne ex ey h.1 h.2)
  split_ifs <;> first | rfl | tauto

theorem line_degree (s : G.Simple) (e : E) : G.line.degree e = G.edgeDegree e := by
  obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
  have a : G.ends e = s(x,y) := eq.symm
  rw [edgeDegree,a]
  change G.line.degree e = G.degree x + G.degree y - 2
  rw [← G.line_degree_add s a,Nat.add_sub_cancel]

theorem line_minDegree [Nonempty E] (s : G.Simple) : G.line.minDegree = G.minEdgeDegree := by
  obtain ⟨e,he⟩ := G.line.exists_minimal_degree_vertex
  apply le_antisymm
  · apply le_inf'
    intro f _
    rw [← G.line_degree s]
    exact G.line.minDegree_le_degree _
  · rw [he,G.line_degree s]
    exact inf'_le _ (mem_univ _)

theorem line_regular {d : ℕ} (s : G.Simple) (r : G.Regular d) :
    G.line.IsRegularOfDegree (2*d-2) := by
  intro e
  rw [G.line_degree s,edgeDegree]
  induction G.ends e using Sym2.inductionOn with
  | _ a b => simp [r a,r b,two_mul]

theorem line_size (s : G.Simple) :
    2 * G.line.edgeFinset.card + 2 * G.size = ∑ x, (G.degree x)^2 := by
  have localSum (e : E) :
      G.line.degree e + 2 = ∑ x, multiplicity x (G.ends e) * G.degree x := by
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
    have a : G.ends e = s(x,y) := eq.symm
    rw [G.line_degree_add s a,a]
    simp [multiplicity,add_mul,sum_add_distrib]
  rw [← G.line.sum_degrees_eq_twice_card_edges,show 2 * G.size = ∑ _e : E, 2 by
    simp [size,mul_comm],← sum_add_distrib]
  simp_rw [localSum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul,sq]; rfl

end Xu.UGraph
