import XuGraph.Chapter04.SmallConnectivity
import XuGraph.Chapter03.ContractibleEdge
import XuGraph.Chapter03.MinorModels

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y : V} {e : E}

theorem preimage_merge (n : x ≠ y) :
    identifyEnds n ⁻¹' ({⟨x,n⟩} : Set {v // v ≠ y})ᶜ = away x y := by
  ext u
  by_cases a : u = y
  · simp [a,identify_self,away]
  simp [identify_other n a,away,a,Subtype.ext_iff]

theorem preimage_other (n : x ≠ y) (S : Finset {v // v ≠ y}) (h : ⟨x,n⟩ ∉ S) :
    identifyEnds n ⁻¹' (S : Set {v // v ≠ y})ᶜ = (↑(S.image Subtype.val) : Set V)ᶜ := by
  ext u
  simp only [Set.mem_preimage,Set.mem_compl_iff,mem_coe,mem_image]
  apply not_congr
  constructor
  · intro i
    by_cases a : u = y
    · rw [a,identify_self] at i
      contradiction
    exact ⟨_,i,congrArg Subtype.val (identify_other n a)⟩
  rintro ⟨z,j,rfl⟩
  rwa [identify_val]

variable [Fintype V]

theorem ThreeConnected.after_contract (t : G.ThreeConnected) (p : 5 ≤ G.order)
    (n : x ≠ y) (i : G.ends e = s(x,y)) (r : G.Robust (UGraph.away x y)) :
    (G.contractEdge e n i).KConnected 3 := by
  apply (G.contractEdge e n i).k_joined.mpr
  constructor
  · unfold order at p ⊢
    have q := Fintype.card_subtype_compl (fun z => z = y)
    simp only [Fintype.card_unique] at q
    change Fintype.card {z // z ≠ y} = _ at q
    omega
  intro S m
  have surj : Function.Surjective (identifyEnds n) := fun u => ⟨u.val,identify_val n u⟩
  rw [← Set.image_preimage_eq (S : Set {v // v ≠ y})ᶜ surj]
  apply Joined.image _ (identify_adj n i)
  by_cases h : (⟨x,n⟩ : {v // v ≠ y}) ∈ S
  · let w : {v // v ≠ y} := ⟨x,n⟩
    have b := card_erase_of_mem (show w ∈ S from h)
    have a : S = insert w (S.erase w) := (insert_erase h).symm
    rcases (show (S.erase w).card = 0 ∨ (S.erase w).card = 1 by omega) with d|d
    · rw [a,card_eq_zero.mp d,insert_empty_eq,coe_singleton,preimage_merge]
      exact r.2.1
    obtain ⟨z,g⟩ := card_eq_one.mp d
    rw [a,g]
    have u : identifyEnds n ⁻¹' (↑({w,z} : Finset {v // v ≠ y}) : Set {v // v ≠ y})ᶜ =
        UGraph.away x y \ {z.val} := by
      ext v
      by_cases c : v = y
      · simp [c,identify_self,w,UGraph.away]
      simp [identify_other n c,UGraph.away,c,Subtype.ext_iff,w]
    rw [u]
    exact r.2.2 _
  rw [preimage_other n S h]
  exact (G.k_joined.mp (G.three_connected.mpr t)).2 _ (lt_of_le_of_lt card_image_le m)

theorem tutte_contraction (G : UGraph V E) (h : G.KConnected 3) (p : 5 ≤ G.order) :
    ∃ (e : E) (x y : V) (n : x ≠ y) (i : G.ends e = s(x,y)),
      3 ≤ (G.contractEdge e n i).vertexConnectivity := by
  have t := G.three_connected.mp h
  obtain ⟨x,y,n,⟨e,i⟩,r⟩ := t.contractible
  exact ⟨e,x,y,n,i,t.after_contract p n i r⟩

end Xu.UGraph
