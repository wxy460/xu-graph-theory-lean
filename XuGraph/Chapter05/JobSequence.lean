import XuGraph.Chapter05.DiagonalList
import XuGraph.Chapter01.Redei

namespace Xu.Assignment.Jobs

open Finset
variable {n : ℕ} {W : Type*}
abbrev Order (n : ℕ) := Fin (n+1) → Fin (n+1)
variable {p : Order n} {t : Board (n+1) W}

def cost [AddCommMonoid W] (t : Board (n+1) W) (p : Order n) :=
  ∑ i : Fin n, t (p i.castSucc) (p i.succ)

def Best [AddCommMonoid W] [LE W] (t : Board (n+1) W) (p : Order n) :=
  IsDiagonal p ∧ ∀ q, IsDiagonal q → cost t p ≤ cost t q

theorem best_exists [AddCommMonoid W] [LinearOrder W] (t : Board (n+1) W) :
    ∃ p, Best t p := by
  have H : ∀ p : Order n, p ∈ (orders (n+1)).toFinset ↔ IsDiagonal p := by
    simp [mem_orders]
  obtain ⟨p,a,b⟩ := exists_min_image _ (cost t) ⟨id,(H id).mpr Function.bijective_id⟩
  exact ⟨p,(H p).mp a,fun q h => b q ((H q).mpr h)⟩

theorem unit_bound [AddCommMonoid W] [One W] [PartialOrder W] [AddLeftMono W]
    (low : ∀ i j, i ≠ j → 1 ≤ t i j) (h : IsDiagonal p) :
    n • (1 : W) ≤ cost t p := by
  simpa only [sum_const,card_univ,Fintype.card_fin] using
    (sum_le_sum (s := univ) (f := fun _ : Fin n => (1 : W))
      (g := fun i => t (p i.castSucc) (p i.succ)) fun i _ =>
        low _ _ (h.1.ne Fin.castSucc_lt_succ.ne))

def Arc [LE W] (t : Board (n+1) W) (x y : Fin (n+1)) :=
  x ≠ y ∧ t x y ≤ t y x

def Follows [LE W] (t : Board (n+1) W) (p : Order n) :=
  ∀ i : Fin n, Arc t (p i.castSucc) (p i.succ)

instance [LE W] [DecidableLE W] : Decidable (Follows t p) := by
  unfold Follows Arc
  infer_instance

theorem chain_iff [LE W] : (List.ofFn p).IsChain (Arc t) ↔ Follows t p := by
  rw [List.isChain_iff_getElem]
  simp only [List.length_ofFn,List.getElem_ofFn]
  constructor
  · intro h i
    exact h i.val (Nat.succ_lt_succ i.isLt)
  intro h i hi
  exact h ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem preferred_exists [LinearOrder W] (t : Board (n+1) W) :
    ∃ p, IsDiagonal p ∧ Follows t p := by
  let R := fun _ : Unit => Arc t
  have total : Chain.Comparable R := by
    intro a b d
    rcases le_total (t a b) (t b a) with u|u
    · exact .inl ⟨(),d,u⟩
    · exact .inr ⟨(),Ne.symm d,u⟩
  obtain ⟨a,b,q,h,m⟩ := Chain.span total univ univ_nonempty
  have e : q.vertices.Perm (List.finRange (n+1)) := by
    rw [List.perm_ext_iff_of_nodup h (List.nodup_finRange _)]
    simp [m]
  have s : q.vertices.IsChain (Arc t) := by
    clear h m e
    induction q with
    | nil => simp [Chain.vertices]
    | @cons a b c e r q ih =>
      cases q with
      | nil => exact .cons_cons r ih
      | cons => exact .cons_cons r ih
  refine ⟨decode q.vertices,mem_orders.mp (List.mem_map.mpr
    ⟨_,List.mem_permutations'.mpr e,rfl⟩),chain_iff.mp ?_⟩
  rwa [ofFn_decode (by simpa using e.length_eq)]

def pair (p : Order n) (i : Fin n) : Edge (n+1) := (p i.castSucc,p i.succ)

def transitions (p : Order n) := univ.image (pair p)

theorem step_mem (p : Order n) (i : Fin n) : pair p i ∈ transitions p :=
  mem_image_of_mem _ (mem_univ _)

theorem transitions_free (h : IsDiagonal p) :
    (net (n+1)).FreeEdges (↑(transitions p)) := by
  rw [Ports.free]
  constructor
  · intro e he f hf eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    exact congrArg _ (Fin.castSucc_injective _ (h.1 eq))
  intro e he f hf eq
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  exact congrArg _ (Fin.succ_injective _ (h.1 eq))

theorem transitions_inj (h : IsDiagonal p) : Function.Injective (pair p) :=
  fun _ _ u => Fin.castSucc_injective _ (h.1 (congrArg Prod.fst u))

theorem transitions_card (h : IsDiagonal p) : (transitions p).card = n := by
  rw [transitions,card_image_of_injective _ (transitions_inj h),card_univ,Fintype.card_fin]

theorem transitions_weight [AddCommMonoid W] (t : Board (n+1) W) (h : IsDiagonal p) :
    weight t (transitions p) = cost t p := by
  rw [weight,transitions,sum_image (transitions_inj h).injOn]
  rfl

def Reduced (s z : Fin (n+1)) (M : Finset (Edge (n+1))) :=
  (net (n+1)).FreeEdges (↑M) ∧ M.image Prod.fst = univ.erase z ∧
    M.image Prod.snd = univ.erase s

theorem reduced (h : IsDiagonal p) :
    Reduced (p 0) (p (Fin.last n)) (transitions p) := by
  refine ⟨transitions_free h,?_,?_⟩
  · ext x
    obtain ⟨i,rfl⟩ := h.2 x
    simp only [transitions,image_image,Function.comp_apply,mem_image,mem_univ,true_and,
      mem_erase,and_true,pair,h.1.eq_iff]
    rcases i.eq_castSucc_or_eq_last with ⟨k,rfl⟩|rfl
    · exact iff_of_true ⟨k,rfl⟩ (h.1.ne (Fin.castSucc_ne_last k))
    simp [Fin.castSucc_ne_last]
  ext x
  obtain ⟨i,rfl⟩ := h.2 x
  simp only [transitions,image_image,Function.comp_apply,mem_image,mem_univ,true_and,
    mem_erase,and_true,pair,h.1.eq_iff]
  cases i using Fin.cases with
  | zero => simp [Fin.succ_ne_zero]
  | succ k => exact iff_of_true ⟨k,rfl⟩ (h.1.ne (Fin.succ_ne_zero k))

theorem all_arcs [LE W] :
    Follows t p ↔ ∀ e ∈ transitions p, Arc t e.1 e.2 := by
  refine ⟨fun h e m => ?_,fun h i => h _ (step_mem _ i)⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact h i

end Xu.Assignment.Jobs
