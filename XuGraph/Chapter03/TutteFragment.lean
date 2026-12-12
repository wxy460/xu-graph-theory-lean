import XuGraph.Chapter03.AugmentedRims
import XuGraph.Chapter03.FaceSigns
import XuGraph.Chapter03.GridFragment
import XuGraph.Chapter01.HamiltonEdge

namespace Xu.Grid
open Finset
set_option maxHeartbeats 1400000

def fours (σ : Fin 9 → ℤ) := σ 1 + σ 2
def fives (σ : Fin 9 → ℤ) := σ 3 + σ 4 + σ 5 + σ 6 + σ 7

theorem augmentedLengths : ∀ i, (augmentedRims i).route.length =
    ![3,4,4,5,5,5,5,5,8] i := by decide +kernel

theorem augmented_equation (σ : Fin 9 → ℤ)
    (h : ∑ i, (((augmentedRims i).route.length : ℤ) - 2) * σ i = 0) :
    σ 0 + 2 * fours σ + 3 * fives σ + 6 * σ 8 = 0 := by
  simp only [augmentedLengths,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ] at h
  unfold fours fives
  push_cast at h
  linarith

theorem augmented_special : 21 ∈ (augmentedRims 0).edges ∧ 21 ∈ (augmentedRims 8).edges ∧
    ∀ e, 0 ∈ (graph augmentedE).ends e → e ∈ (augmentedRims 1).edges ∧
      e ∈ (augmentedRims 8).edges := by decide +kernel

def Changes (C : Finset (Fin 22)) (σ : Fin 9 → ℤ) :=
  ∀ i k, i ≠ k → ∀ e ∈ C, e ∈ (augmentedRims i).edges → e ∈ (augmentedRims k).edges →
    σ i + σ k = 0

theorem augmented_sides {C : Finset (Fin 22)} {σ : Fin 9 → ℤ} (m : 21 ∈ C)
    (a : σ 0 = 1) (b : Changes C σ) : σ 0 = 1 ∧ σ 8 = -1 := by
  have ⟨u,v,_⟩ := augmented_special
  have q := b 0 8 (by decide) 21 m u v
  omega

theorem augmented_reduced (σ : Fin 9 → ℤ)
    (eq : σ 0 + 2 * fours σ + 3 * fives σ + 6 * σ 8 = 0) (k : σ 0 = 1 ∧ σ 8 = -1) :
    2 * fours σ + 3 * fives σ = 5 := by omega

theorem augmented_fours {C : Finset (Fin 22)} {σ : Fin 9 → ℤ}
    (h : (graph augmentedE).HamiltonEdges C) (b : Changes C σ)
    (v : σ 8 = -1) (a : σ 2 = 1 ∨ σ 2 = -1) : fours σ = 0 ∨ fours σ = 2 := by
  obtain ⟨e,m,i⟩ := h.incident 0
  obtain ⟨u,w⟩ := augmented_special.2.2 e i
  have q := b 1 8 (by decide) e m u w
  unfold fours
  omega

theorem augmented_excludes {C : Finset (Fin 22)} (h : (graph augmentedE).HamiltonEdges C) :
    21 ∉ C := by
  intro m
  let R := drawing augmentedOK
  have c := UGraph.hamilton_connected _ (UGraph.hamilton_edges_iff.mpr ⟨C,h⟩)
  obtain ⟨g,p,d⟩ := augmentedFaces R c
  obtain ⟨σ,a,u,b,w⟩ := R.signs h g 0
  simp only [d] at w
  simp only [p] at b
  have s := augmented_sides m a b
  have q := augmented_reduced σ (augmented_equation σ w) s
  have r := augmented_fours h b s.2 (u 2)
  omega

theorem fragment_sub : ∀ e, (graph augmentedE).ends e.castSucc = (graph fragmentE).ends e :=
  by decide +kernel

theorem fragment_no_path : ¬Chain.HamiltonPath (graph fragmentE).step 6 4 := by
  rintro ⟨p,⟨_,all⟩,nd⟩
  obtain ⟨q,t⟩ := p.copy_vertices (S := (graph augmentedE).step) (by
    rintro x y ⟨e,m⟩
    exact ⟨e.castSucc,(fragment_sub e).trans m⟩)
  have simple : q.Simple := by rw [Chain.Simple,t];exact nd
  have cover (v : Fin 15) : v ∈ q.vertices := by rw [t];exact all v
  have l := q.span_length simple cover
  rw [Fintype.card_fin] at l
  have e : (graph augmentedE).step 21 4 6 := rfl
  let r := Chain.cons 21 e q
  have cycle : r.IsCycle := Chain.cycle_cons (ends := (graph augmentedE).ends)
    (fun _ _ _ b => b) e q simple (by omega)
  have ham : (graph augmentedE).HamiltonEdges r.edges.toFinset :=
    ⟨⟨4,r,cycle,fun _ => List.mem_toFinset⟩,by rw [List.toFinset_card_of_nodup cycle.2.2];exact l⟩
  exact augmented_excludes ham (List.mem_toFinset.mpr List.mem_cons_self)

end Xu.Grid
