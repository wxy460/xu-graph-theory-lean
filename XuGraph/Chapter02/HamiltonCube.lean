import XuGraph.Chapter02.CubePartition
import XuGraph.Chapter01.HamiltonParts

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E)

theorem cube_path_on (S : Finset V) (j : G.Joined S) {x y : V} (a : x ∈ S) (b : y ∈ S)
    (only : x = y → ∀ v ∈ S, v = x) :
    ∃ p : (G.powerGraph 3).Walk x y, p.Simple ∧ ∀ z, z ∈ p.vertices ↔ z ∈ S := by
  classical
  induction S using Finset.strongInductionOn generalizing x y with
  | _ S ih =>
    by_cases n : x = y
    · subst y
      refine ⟨.nil x,List.nodup_singleton _,fun z => ?_⟩
      rw [Chain.vertices,List.mem_singleton]
      exact ⟨fun e => e.symm ▸ a,only rfl z⟩
    obtain ⟨A,B,l,r,eq,d,i,k,ax,by',u,au,v,bv,⟨e,f⟩,s,t⟩ := G.cube_partition S j a b n
    obtain ⟨p,nd,hp⟩ := ih A l i ax au s
    obtain ⟨q,nq,hq⟩ := ih B r k bv by' t
    refine ⟨p.append (.cons e f q),?_,?_⟩
    · rw [Chain.Simple,Chain.splice_vertices,List.nodup_append']
      exact ⟨nd,nq,fun z m h => disjoint_left.mp d ((hp z).mp m) ((hq z).mp h)⟩
    intro z
    rw [Chain.splice_vertices,List.mem_append,hp,hq,← eq,mem_union]

theorem joined_univ (c : G.Connected) : G.Joined Set.univ :=
  G.joined_of_reach id G.Adj (fun _ => Set.mem_univ _) (fun x _ => ⟨x,rfl⟩) (fun _ _ a => a) c

variable [Fintype V]

theorem cube_hamilton_connected (c : G.Connected) :
    Chain.HamiltonConnected (G.powerGraph 3).step := by
  intro x y n
  obtain ⟨p,nd,mem⟩ := G.cube_path_on univ (by rw [coe_univ];exact G.joined_univ c)
    (mem_univ x) (mem_univ y) (fun e => (n e).elim)
  exact ⟨p,⟨p.simple_path (ends := (G.powerGraph 3).ends) (fun _ _ _ h => h) nd,
    fun z => (mem z).mpr (mem_univ z)⟩,nd⟩

theorem cube_hamiltonian (c : G.Connected) (n : 3 ≤ G.order) : (G.powerGraph 3).Hamiltonian := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V from lt_of_lt_of_le
    (show 1 < 3 by decide) n)
  obtain ⟨x⟩ := G.vertices
  obtain ⟨z,ne⟩ := exists_ne x
  obtain ⟨y,_,le,s⟩ := G.near_endpoint (G.joined_univ c) (Set.mem_univ x) (Set.mem_univ x)
  have d : x ≠ y := fun e => ne (s e z (Set.mem_univ _))
  obtain ⟨p,⟨_,all⟩,nd⟩ := G.cube_hamilton_connected c y x d.symm
  exact (G.powerGraph 3).close_span n p nd all (G.power_adj.mpr ⟨d,le.trans (by norm_num)⟩)

end Xu.UGraph
