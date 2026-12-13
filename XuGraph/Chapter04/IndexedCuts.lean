import XuGraph.Chapter04.CommonArcs
import XuGraph.Chapter04.Mader
import XuGraph.Chapter04.FlowTable

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {x y : V}

theorem cut_hits (p : D.DirectedWalk x y) (S : Finset V) (i : x ∈ S) (j : y ∉ S)
    (P : E → Prop) (h : ∀ e, D.tail e ∈ S → D.head e ∉ S → P e) :
    ∃ e ∈ p.edges, P e := by
  obtain ⟨e,m,u,b,v,d,t⟩ := p.leave (S := (S : Set V)) i j
  exact ⟨e,m,h e (by rw [tail,t];exact b) (by rw [head,t]; exact d)⟩

theorem cut_forces (p : D.DirectedWalk x y) (S : Finset V) (i : x ∈ S) (j : y ∉ S) (a : E)
    (h : ∀ e, D.tail e ∈ S → D.head e ∉ S → e = a) : a ∈ p.edges := by
  obtain ⟨_,t,rfl⟩ := D.cut_hits p S i j (· = a) h
  exact t

variable [Fintype E] [DecidableEq V]

def crossingCount (S : Finset V) := #{e | D.tail e ∈ S ∧ D.head e ∉ S}

theorem out_fin (S : Finset V) : D.outSize S = D.crossingCount S := by
  classical
  rw [outSize,← card_filter,crossingCount]
  congr 1
  ext e
  simp [Leaves]

theorem in_fin (S : Finset V) : D.inSize S = D.reverse.crossingCount S := by
  rw [← D.reverse_out,DGraph.out_fin]

def acrossCount (S : Finset V) := #{e | ¬ (D.tail e ∈ S ↔ D.head e ∈ S)}

theorem across_fin (S : Finset V) : (D.underlying.cutFin S).card = D.acrossCount S := by
  apply congrArg Finset.card
  ext e
  have t : D.underlying.ends e = s(D.tail e,D.head e) := rfl
  simp [D.underlying.mem_cutFin,D.underlying.sides t]

end Xu.DGraph
