import XuGraph.Chapter03.HamiltonPiece
import XuGraph.Chapter03.TutteFragment
import XuGraph.Chapter03.GridTutte

namespace Xu.Grid
open Finset
set_option maxHeartbeats 4800000

def piece (i : Fin 3) : Fin 15 ↪ Fin 46 where
  toFun x := ⟨15*i.val + x.val,by omega⟩
  inj' := by intro x y h; apply Fin.ext;exact Nat.add_left_cancel (congrArg Fin.val h)

def spoke (i : Fin 3) : Fin 69 := ⟨66+i.val,by omega⟩

theorem tutte_pieces :
    (∀ (i : Fin 3) (e : Fin 21), (graph tutteE).ends ⟨21*i.val + e.val,by omega⟩ =
      ((graph fragmentE).ends e).map (piece i)) ∧
    (∀ i, (graph tutteE).ends (spoke i) = s(45,piece i 0)) ∧
    (∀ i : Fin 3, (graph tutteE).ends ⟨63+i.val,by omega⟩ = s(piece i 4,piece (i+1) 6)) := by
  decide +kernel

theorem piece_edges : ∀ (i : Fin 3) (e : Fin 69), e ≠ spoke i →
    (∃ a, (graph tutteE).ends e = ((graph fragmentE).ends a).map (piece i)) ∨
    ((∀ v, piece i v ∈ (graph tutteE).ends e → v = 6 ∨ v = 4) ∧
      (∀ a b, (graph tutteE).ends e ≠ s(piece i a,piece i b))) := by
  decide +kernel

theorem missing_spoke {C : Finset (Fin 69)} (h : (graph tutteE).HamiltonEdges C) :
    ∃ i, spoke i ∉ C := by
  by_contra! all
  let S := univ.image spoke
  have s : S ⊆ C := by
    intro e m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact all i
  have d : (graph tutteE).degreeOn S 45 = 3 := by unfold S;decide +kernel
  have l : (graph tutteE).degreeOn S 45 ≤ (graph tutteE).degreeOn C 45 :=
    sum_le_sum_of_subset s
  have b := ((graph tutteE).cycle_degree h.1).2 45
  omega

theorem fragment_forces {V E : Type*} [Fintype V] {G : UGraph V E} {C : Finset E}
    (h : G.HamiltonEdges C) (φ : Fin 15 ↪ V) (o : (Set.range φ)ᶜ.Nonempty) (z : E)
    (shape : ∀ e, e ≠ z → (∃ a, G.ends e = ((graph fragmentE).ends a).map φ) ∨
      ((∀ v, φ v ∈ G.ends e → v = 6 ∨ v = 4) ∧ (∀ a b, G.ends e ≠ s(φ a,φ b)))) :
    z ∈ C := by
  by_contra m
  apply fragment_no_path
  apply UGraph.hamilton_fragment φ h.spans (by decide) ⟨0,by decide,by decide⟩ o
  · rintro u a b v ⟨e,t⟩
    change G.ends e.val = s(φ u,v) at t
    rcases shape e (fun l => m (l ▸ e.property)) with ⟨f,w⟩|k
    · have z : v ∈ ((graph fragmentE).ends f).map (φ) := by rw [← w,t];simp
      obtain ⟨j,_,eq⟩ := Sym2.mem_map.mp z
      exact ⟨_,eq⟩
    exact ((k.1 u (by rw [t];simp)).elim a b).elim
  rintro u v ⟨e,t⟩
  rcases shape e (fun l => m (l ▸ e.property)) with ⟨f,w⟩|k
  · exact ⟨f,Sym2.map.injective (φ).injective (w.symm.trans t)⟩
  exact (k.2 u v t).elim

theorem tutte_spokes {C : Finset (Fin 69)} (h : (graph tutteE).HamiltonEdges C)
    (i : Fin 3) : spoke i ∈ C := by
  apply fragment_forces h (piece i) _ _ (piece_edges i)
  refine ⟨45,?_⟩
  rintro ⟨u,e⟩
  have n := congrArg Fin.val e
  change 15 * i.val + u.val = 45 at n
  omega

theorem tutte_nonhamiltonian : (graph tutteE).NonHamiltonian := by
  intro ham
  obtain ⟨C,c⟩ := UGraph.hamilton_edges_iff.mp ham
  obtain ⟨i,m⟩ := missing_spoke c
  exact m (tutte_spokes c i)

end Xu.Grid
