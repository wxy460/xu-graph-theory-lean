import XuGraph.Chapter07.EvenSteps

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

theorem network_count (d : a ≠ b) (c : V) :
    #(AN a b c) = Fintype.card V - 1 := by
  have t : #(univ.erase c) = Fintype.card V - 1 := by simp
  rw [← t,eq_comm]
  have m (i : V) (h : i ∈ univ.erase c) : c ≠ i := Ne.symm (mem_erase.mp h).1
  refine card_bij (fun i h => ⟨swap a b * swap c i,
    mul_mem_alternatingGroup_of_isSwap ⟨a,b,d,rfl⟩ ⟨c,i,m i h,rfl⟩⟩) ?_ ?_ ?_
  · exact fun i h => an_mem.mpr ⟨i,m i h,rfl⟩
  · intro i _ j _ p
    exact swap_injective_of_left c (mul_left_cancel (congrArg Subtype.val p))
  intro p h
  obtain ⟨i,l,k⟩ := an_mem.mp h
  exact ⟨i,mem_erase.mpr ⟨l.symm,mem_univ _⟩,Subtype.ext k.symm⟩

def cross (a b : V) := ({a,b} : Finset V) ×ˢ ((univ.erase a).erase b)

theorem cross_iff : (i,j) ∈ cross a b ↔ (i = a ∨ i = b) ∧ a ≠ j ∧ b ≠ j := by
  simp [cross,ne_comm, and_comm]

theorem different (h : (i,j) ∈ cross a b) : i ≠ j := by
  obtain ⟨rfl|rfl,t,r⟩ := cross_iff.mp h
  · exact t
  exact r

theorem cross_size (d : a ≠ b) : #(cross a b) = 2 * (Fintype.card V - 2) := by
  rw [cross,card_product,card_erase_of_mem (mem_erase.mpr ⟨d.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Nat.sub_sub]
  simp [d]

theorem graph_count (d : a ≠ b) : #(AG a b) = 2 * (Fintype.card V - 2) := by
  rw [← cross_size d,eq_comm]
  refine card_bij (fun z h => ⟨swap a b * swap z.1 z.2,
    mul_mem_alternatingGroup_of_isSwap ⟨a,b,d,rfl⟩ ⟨_,_,different h,rfl⟩⟩) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    obtain ⟨p,q,r⟩ := cross_iff.mp h
    exact ag_mem.mpr ⟨i,j,p,q,r,rfl⟩
  · rintro ⟨i,j⟩ h ⟨x,y⟩ t w
    have l : swap i j = swap x y := mul_left_cancel (congrArg Subtype.val w)
    rcases Swaps.same_endpoints (different h) l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    obtain ⟨p,q,r⟩ := cross_iff.mp h
    have u := (cross_iff.mp t).1
    exact (u.elim (Ne.symm q) (Ne.symm r)).elim
  intro p h
  obtain ⟨i,j,w,e,f,l⟩ := ag_mem.mp h
  exact ⟨(i,j),cross_iff.mpr ⟨w,e,f⟩,Subtype.ext l.symm⟩

def network (a b c : V) (e : a ≠ c) (f : b ≠ c) :=
  undirected (AN a b c) (network_excludes e f) (network_inv e f)

def graph (a b : V) (d : a ≠ b) := undirected (AG a b) (graph_excludes d) (graph_inv a b)

theorem an (d : a ≠ b) (e : a ≠ c) (f : b ≠ c) :
    (network a b c e f).Connected ∧ (network a b c e f).Regular (Fintype.card V - 1) ∧
    (network a b c e f).order = (Fintype.card V).factorial / 2 := by
  have : Nontrivial V := ⟨a,b,d⟩
  exact ⟨(network_connected _ _).mpr (network_gen d _),
    (network_count d c) ▸ network_reg (network_excludes e f) (network_inv e f),card_alternatingGroup⟩

theorem ag (d : a ≠ b) :
    (graph a b d).Connected ∧ (graph a b d).Regular (2 * (Fintype.card V - 2)) ∧
    (graph a b d).order = (Fintype.card V).factorial / 2 := by
  have : Nontrivial V := ⟨a,b,d⟩
  exact ⟨(network_connected _ _).mpr (graph_gen d),
    (graph_count d) ▸ network_reg (graph_excludes d) (graph_inv a b),card_alternatingGroup⟩

end Alternating

end Cayley

end
end Xu
