import XuGraph.Chapter07.AdjacencyGroup
import XuGraph.Chapter01.GraphSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Zero

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

open Matrix Module

namespace Spectrum
variable [Fintype V] [DecidableEq V] {A B C : Matrix V V ℂ}

theorem simple_action (n : A.charpoly.roots.Nodup) (b : Commute B A) {r : ℂ}
    (h : r ∈ A.charpoly.roots) {v : V → ℂ} (u : v ≠ 0) (i : A *ᵥ v = r • v) :
    ∃ t : ℂ, t • v = B *ᵥ v := by
  have d := LinearMap.finrank_eigenspace_le A.toLin' r
  rw [Matrix.charpoly_toLin',← Polynomial.count_roots,Multiset.count_eq_one_of_mem n h] at d
  have s : Submodule.span ℂ {v} = Module.End.eigenspace A.toLin' r := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ (rfl : _ = v)
      exact Module.End.mem_eigenspace_iff.mpr i
    rw [finrank_span_singleton u]
    exact d
  apply Submodule.mem_span_singleton.mp
  rw [s,Module.End.mem_eigenspace_iff,toLin'_apply, mulVec_mulVec,← b.eq,← mulVec_mulVec,i,
    mulVec_smul]

theorem commute_of_distinct (n : A.charpoly.roots.Nodup) (b : Commute B A) (c : Commute C A) :
    Commute B C := by
  let J := ↥A.charpoly.roots.toFinset
  have mem (r : J) : r.val ∈ A.charpoly.roots := Multiset.mem_toFinset.mp r.property
  choose v u i using fun r : J => eigenpair A (mem r)
  have free := Module.End.eigenvectors_linearIndependent' A.toLin' (fun r : J => r.val)
    Subtype.val_injective v (fun r => ⟨Module.End.mem_eigenspace_iff.mpr (i r),u r⟩)
  have size : Fintype.card J = Fintype.card V := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup n,root_count]
  rcases isEmpty_or_nonempty V with z|t
  · exact (Subsingleton.elim (B*C) (C*B))
  haveI : Nonempty J := Fintype.card_pos_iff.mp (by rw [size];exact Fintype.card_pos)
  have span := free.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi,size])
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply LinearMap.ext_on_range span
  intro r
  obtain ⟨x,hx⟩ := simple_action n b (mem r) (u r) (i r)
  obtain ⟨y,hy⟩ := simple_action n c (mem r) (u r) (i r)
  simp only [LinearMap.comp_apply,toLin'_apply,← hx,← hy,Matrix.mulVec_smul,smul_smul,mul_comm]

theorem permutation_commute {A : Matrix V V ℕ} (n : (spectrum A).Nodup)
    (p q : Equiv.Perm V) (i : Commute (permMatrix ℕ p) A) (j : Commute (permMatrix ℕ q) A) :
    p * q = q * p := by
  let φ : Matrix V V ℕ →+* Matrix V V ℂ := (Nat.castRingHom ℂ).mapMatrix
  have t := (commute_of_distinct (A := liftNat A) n (i.map φ) (j.map φ)).eq
  rw [← map_mul,← map_mul] at t
  ext x
  have u := congrArg (fun M : Matrix V V ℂ => M x (p (q x))) t
  change (↑((permMatrix ℕ p * permMatrix ℕ q) x (p (q x))) : ℂ) =
    ↑((permMatrix ℕ q * permMatrix ℕ p) x (p (q x))) at u
  rw [perm_left,perm_left] at u
  by_contra e
  have z : q (p x) ≠ p (q x) := Ne.symm e
  simp [permMatrix,z] at u

end Spectrum

variable [Fintype V] [DecidableEq V] [Fintype E]

theorem DGraph.aut_abelian {D : DGraph V E} (s : D.Simple) (n : (Spectrum.spectrum D.adjMatrix).Nodup)
    (p q : D.pointGroup) : p * q = q * p :=
  Subtype.ext (Spectrum.permutation_commute n p.val q.val ((mem_pointGroup s _).mp p.property)
    ((mem_pointGroup s _).mp q.property))

theorem UGraph.aut_abelian (s : G.Simple) (n : (Spectrum.spectrum G.adjMatrix).Nodup)
    (p q : G.pointGroup) : p * q = q * p :=
  Subtype.ext (Spectrum.permutation_commute n p.val q.val ((mem_pointGroup s _).mp p.property)
    ((mem_pointGroup s _).mp q.property))

end
end Xu
