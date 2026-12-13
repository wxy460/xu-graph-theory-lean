import XuGraph.Chapter04.CoreCuts
import XuGraph.Chapter04.PairedFlow

namespace Xu
open Finset
open scoped Classical

variable {V E : Type*}

structure SymmetricCut (c : Set V → ℕ) : Prop where
  compl : ∀ S, c Sᶜ = c S
  submod : ∀ S T, c (S ∩ T) + c (S ∪ T) ≤ c S + c T

namespace SymmetricCut
variable {c : Set V → ℕ} (h : SymmetricCut c) {S T : Set V} {x y z : V}

include h in
theorem diff (S T : Set V) : c (S \ T) + c (T \ S) ≤ c S + c T := by
  have a := h.submod S Tᶜ
  rw [h.compl T,← h.compl (S ∪ Tᶜ),Set.compl_union,compl_compl] at a
  rw [Set.inter_comm Sᶜ] at a
  exact a

def Smallest (c : Set V → ℕ) (x y : V) (S : Set V) :=
  y ∈ S ∧ x ∉ S ∧ ∀ T : Set V, y ∈ T → x ∉ T →
    c S ≤ c T ∧ (T ⊆ S → c S = c T → S = T)

include h in
theorem nested (u : Smallest c x y S) (v : Smallest c x z T) (m : y ∈ T) :
    S ⊆ T := by
  obtain ⟨a,b⟩ := u.2.2 (S ∩ T) ⟨u.1,m⟩ (fun i => u.2.1 i.1)
  have k := (v.2.2 (S ∪ T) (.inr v.1) (fun i => i.elim u.2.1 v.2.1)).1
  exact fun i t => ((b Set.inter_subset_left (by have := h.submod S T;omega)) ▸
    t : i ∈ S ∩ T).2

include h in
theorem laminar (u : Smallest c x y S) (v : Smallest c x z T) :
    S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
  by_cases m : y ∈ T
  · exact .inl (h.nested u v m)
  by_cases n : z ∈ S
  · exact .inr (.inl (h.nested v u n))
  obtain ⟨a,b⟩ := u.2.2 (S \ T) ⟨u.1,m⟩ (fun i => u.2.1 i.1)
  have k := (v.2.2 (T \ S) ⟨v.1,n⟩ (fun i => v.2.1 i.1)).1
  exact .inr (.inr (Set.disjoint_left.mpr fun i t =>
    ((b Set.diff_subset (by have := h.diff S T;omega)) ▸ t : i ∈ S \ T).2))

variable [Fintype V]

theorem smallest_exists (c : Set V → ℕ) (d : x ≠ y) : ∃ S, Smallest c x y S := by
  let F := univ.filter (fun T : Set V => y ∈ T ∧ x ∉ T)
  obtain ⟨U,m,w⟩ := F.exists_min_image c ⟨{y},by simp [F,d]⟩
  obtain ⟨S,n,s⟩ := (F.filter (fun T => c T = c U)).exists_min_image Set.ncard
    ⟨U,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨i,j⟩ := mem_filter.mp n
  obtain ⟨p,q⟩ := (mem_filter.mp i).2
  refine ⟨S,p,q,fun T a b => ?_⟩
  have t : T ∈ F := mem_filter.mpr ⟨mem_univ _,a,b⟩
  exact ⟨j.le.trans (w _ t),fun sub eq => (Set.eq_of_subset_of_ncard_le sub
    (s T (mem_filter.mpr ⟨t,eq.symm.trans j⟩))).symm⟩

noncomputable def pieces (c : Set V → ℕ) (x : V) (k : ℕ) :=
  maximalSets (fun S => c S < k ∧ ∃ y, Smallest c x y S)

variable {k : ℕ}

theorem covered (a : y ∈ S) (b : x ∉ S) (m : c S < k) : ∃ T ∈ pieces c x k, y ∈ T := by
  obtain ⟨W,w⟩ := smallest_exists c (show x ≠ y from fun e => b (e.symm ▸ a))
  obtain ⟨T,t,f⟩ := maximal_cover (P := fun T => c T < k ∧ ∃ y, Smallest c x y T)
    (S := W) ⟨lt_of_le_of_lt (w.2.2 S a b).1 m,y,w⟩
  exact ⟨T,t,f w.1⟩

theorem misses (i : S ∈ pieces c x k) : x ∉ S := by
  obtain ⟨_,v⟩ := (maximal_mem.mp i).1.2
  exact v.2.1

include h in
theorem apart (i : S ∈ pieces c x k) (j : T ∈ pieces c x k) (ne : S ≠ T) :
    Disjoint S T := by
  obtain ⟨_,p⟩ := (maximal_mem.mp i).1.2
  obtain ⟨_,q⟩ := (maximal_mem.mp j).1.2
  exact ((h.laminar p q).resolve_left (fun u =>
    ne ((maximal_mem.mp i).2 T (maximal_mem.mp j).1 u))).resolve_left
      fun u => ne ((maximal_mem.mp j).2 S (maximal_mem.mp i).1 u).symm

end SymmetricCut

theorem UGraph.cut_symmetric [Fintype E] (G : UGraph V E) :
    SymmetricCut (fun S => (G.cutFin S).card) := by
  constructor
  · intro S
    congr 1
    ext e
    obtain ⟨⟨a,b⟩,r⟩ := Sym2.mk_surjective (G.ends e)
    simp [G.mem_cutFin,G.sides (show G.ends e = s(a,b) from r.symm)]
    tauto
  intro S T
  simpa only [G.symmetric_cut] using G.symmetric.submodular_out S T

end Xu
