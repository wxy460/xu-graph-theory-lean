import XuGraph.Chapter06.ListPaint

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E}

namespace ListPaint
variable {R D : V → V → Prop} {L : V → Finset ℕ} {c : V → ℕ} {S : Finset V}

structure Kernel (D : V → V → Prop) (S T : Finset V) : Prop where
  within : T ⊆ S
  independent : ∀ x ∈ T, ∀ y ∈ T, ¬ D x y
  absorbs : ∀ x ∈ S, x ∉ T → ∃ y ∈ T, D x y

def KernelPerfect (D : V → V → Prop) := ∀ S : Finset V, ∃ T, Kernel D S T

theorem Kernel.nonempty {T : Finset V} (p : Kernel D S T) (u : S.Nonempty) :
    T.Nonempty := by
  obtain ⟨x,m⟩ := u
  by_cases t : x ∈ T
  · exact ⟨x,t⟩
  obtain ⟨y,r,_⟩ := p.absorbs x m t
  exact ⟨y,r⟩

theorem kernel_on (orient : ∀ x y, R x y → D x y ∨ D y x) (p : KernelPerfect D)
    (S : Finset V) (room : ∀ x ∈ S, (S.filter (D x)).card < (L x).card) :
    ∃ c, PickOn R S L c := by
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with z|⟨a,m⟩
    · exact ⟨fun _ => 0,by simp [PickOn,z]⟩
    obtain ⟨i,u⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (room a m))
    let A := S.filter fun x => i ∈ L x
    obtain ⟨T,t⟩ := p A
    obtain ⟨v,hv⟩ := t.nonempty ⟨a,mem_filter.mpr ⟨m,u⟩⟩
    have sub : S \ T ⊂ S :=
      ⟨sdiff_subset,fun q => (mem_sdiff.mp (q (mem_filter.mp (t.within hv)).1)).2 hv⟩
    let M (x : V) := (L x).erase i
    have size : ∀ x ∈ S \ T, ((S \ T).filter (D x)).card < (M x).card := by
      intro x hx
      obtain ⟨b,j⟩ := mem_sdiff.mp hx
      have o := room x b
      have f := filter_subset_filter (D x) sub.1
      unfold M
      by_cases mem : i ∈ L x
      · obtain ⟨y,g,d⟩ := t.absorbs x (mem_filter.mpr ⟨b,mem⟩) j
        have k : ((S \ T).filter (D x)).card < (S.filter (D x)).card :=
          card_lt_card ⟨f,fun q => (mem_sdiff.mp (mem_filter.mp (q (mem_filter.mpr
            ⟨(mem_filter.mp (t.within g)).1,d⟩))).1).2 g⟩
        rw [card_erase_of_mem mem]
        omega
      rw [erase_eq_of_notMem mem]
      exact (card_le_card f).trans_lt o
    obtain ⟨f,b,g⟩ := ih _ sub size
    have avoid (x : V) (m : x ∈ S) (q : x ∉ T) : f x ≠ i :=
      (mem_erase.mp (b x (mem_sdiff.mpr ⟨m,q⟩))).1
    refine ⟨fun x => if x ∈ T then i else f x,?_,?_⟩
    · intro x hx
      by_cases m : x ∈ T
      · simpa [m] using (mem_filter.mp (t.within m)).2
      simpa [m] using (mem_erase.mp (b x (mem_sdiff.mpr ⟨hx,m⟩))).2
    intro x hx y hy e
    by_cases j : x ∈ T
    · by_cases k : y ∈ T
      · exact ((orient x y e).elim (t.independent _ j _ k) (t.independent _ k _ j)).elim
      simpa [j,k] using (avoid y hy k).symm
    by_cases k : y ∈ T
    · simpa [j,k] using avoid x hx j
    simpa [j,k] using g _ (mem_sdiff.mpr ⟨hx,j⟩) _ (mem_sdiff.mpr ⟨hy,k⟩) e

theorem kernel_lemma [Fintype V] (orient : ∀ x y, R x y → D x y ∨ D y x) (p : KernelPerfect D)
    (small : ∀ x, (univ.filter (D x)).card < k) : Choosable R k := by
  intro L h
  obtain ⟨c,v⟩ := kernel_on orient p univ (L := L) (fun x _ => (small x).trans_le (h x))
  exact ⟨c,v.univ⟩

theorem bip_kernel (side : V → Bool) (cross : ∀ x y, D x y → side x ≠ side y) :
    KernelPerfect D := by
  intro S
  let A := S.filter fun x => side x = true
  let B (U : Finset V) := S.filter fun y => side y = false ∧ ∀ x ∈ U, ¬ D y x
  let ok (U : Finset V) := ∀ x ∈ A, x ∉ U → ∃ y ∈ B U, D x y
  have m : A ∈ A.powerset.filter ok :=
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fun _ t j => (j t).elim⟩
  obtain ⟨U,i,least⟩ := exists_min_image _ Finset.card ⟨A,m⟩
  have u := mem_powerset.mp (mem_filter.mp i).1
  have cover := (mem_filter.mp i).2
  have fresh (x : V) (a : x ∈ U) (y : V) (b : y ∈ B U) (d : D x y) : False := by
    have mono : B U ⊆ B (U.erase x) := by
      intro z j
      obtain ⟨q,r,o⟩ := mem_filter.mp j
      exact mem_filter.mpr ⟨q,r,fun w p => o w (mem_erase.mp p).2⟩
    refine (card_erase_lt_of_mem a).not_ge (least (U.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans u),?_⟩))
    intro z p q
    by_cases h : z = x
    · exact ⟨y,mono b,h.symm ▸ d⟩
    obtain ⟨w,c,t⟩ := cover _ p fun k => q (mem_erase.mpr ⟨h,k⟩)
    exact ⟨w,mono c,t⟩
  refine ⟨U ∪ B U,union_subset (u.trans (filter_subset _ _)) (filter_subset _ _),?_,?_⟩
  · intro x j y k d
    rcases mem_union.mp j with a|a <;> rcases mem_union.mp k with b|b
    · exact cross _ _ d ((mem_filter.mp (u a)).2.trans (mem_filter.mp (u b)).2.symm)
    · exact fresh _ a _ b d
    · exact (mem_filter.mp a).2.2 y b d
    exact cross _ _ d ((mem_filter.mp a).2.1.trans (mem_filter.mp b).2.1.symm)
  intro x a b
  cases z : side x with
  | true =>
    obtain ⟨y,q,d⟩ := cover x (mem_filter.mpr ⟨a,z⟩) (fun j => b (mem_union_left _ j))
    exact ⟨y,mem_union_right _ q,d⟩
  | false =>
    by_contra! bad
    exact b (mem_union_right _ (mem_filter.mpr ⟨a,z,fun y i => bad y (mem_union_left _ i)⟩))

end ListPaint

end Xu.UGraph
