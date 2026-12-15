import XuGraph.Chapter04.LevelSlots

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}

def refineBy (c : Finset ℕ) : List Cell → List Cell
  | [] => []
  | (d,s)::gs => block (d-1) (s ∩ c) ++ (block d (s \ c) ++ refineBy c gs)

def Feasible (n : ℕ) (c : Finset ℕ) (gs : List Cell) :=
  ∀ g ∈ gs, g.1 ≤ n ∧ (g.1 = 0 → Disjoint g.2 c) ∧ (g.1 = n → g.2 ⊆ c)

theorem pieces (s c : Finset ℕ) : s ∩ c ∪ (s \ c) = s := by
  ext j
  simp only [mem_inter,mem_union,mem_sdiff]
  tauto

theorem parts_size (s c : Finset ℕ) : #(s ∩ c) + #(s \ c) = #s := by
  have h : Disjoint (s ∩ c) (s \ c) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp b).2 (mem_inter.mp a).2
  rw [← card_union_of_disjoint h,pieces]

@[simp] theorem pool_refine (c : Finset ℕ) (gs : List Cell) : pool (refineBy c gs) = pool gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [refineBy,pool_append,pool_block,ih,← union_assoc,pieces,pool]

theorem separate_refine (h : separate gs) (c : Finset ℕ) : separate (refineBy c gs) := by
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    rw [separate] at h
    rw [refineBy,add_block,add_block,pool_append,pool_block,pool_refine]
    refine ⟨disjoint_left.mpr ?_,h.2.1.mono_left sdiff_subset,(ih h.2.2)⟩
    intro v u l
    rcases mem_union.mp l with l|l
    · exact (mem_sdiff.mp l).2 (mem_inter.mp u).2
    exact disjoint_left.mp h.2.1 (mem_inter.mp u).1 l

theorem rangeSet (i n : ℕ) : (List.range' i n).toFinset = Ico i (i+n) := by
  ext j
  simp only [List.mem_toFinset,List.mem_range',one_mul,mem_Ico]
  constructor
  · rintro ⟨k,h,rfl⟩
    omega
  · intro h
    exact ⟨j-i,by omega,by omega⟩

theorem divide_exists (h : separate gs) (e : Feasible n c gs) (i : ℕ) :
    ∃ ns, (ns,shape (refineBy c gs)) ∈ divide n i #(pool gs ∩ c) (shape gs) ∧
      ns.Nodup ∧ (∀ j ∈ ns, i ≤ j) ∧ ∀ p, arranged p i (refineBy c gs) →
        arranged p i gs ∧ ns.toFinset = (pool gs ∩ c).image p := by
  induction gs generalizing i with
  | nil => exact ⟨[],by simp [pool,shape,divide,refineBy],by simp,by simp,fun _ h => ⟨h,by simp [pool]⟩⟩
  | cons g gs ih =>
    obtain ⟨d,s⟩ := g
    rw [separate] at h
    have f : d ≤ n ∧ (d = 0 → Disjoint s c) ∧ (d = n → s ⊆ c) := e _ List.mem_cons_self
    have hq : Disjoint (s ∩ c) (pool gs ∩ c) := h.2.1.mono inter_subset_left inter_subset_left
    have hc : #((s ∪ pool gs) ∩ c) = #(s ∩ c) + #(pool gs ∩ c) := by
      rw [union_inter_distrib_right,card_union_of_disjoint hq]
    have hs := parts_size s c
    obtain ⟨ys,mv,nd,low,ok⟩ := ih h.2.2 (fun g a => e g (List.mem_cons_of_mem _ a)) (i+#s)
    refine ⟨List.range' i #(s ∩ c) ++ ys,?_,?_,?_,?_⟩
    · have hm : #(s ∩ c) ∈ List.range (min #s #((s ∪ pool gs) ∩ c) + 1) := by
        rw [List.mem_range]; omega
      have v : ((d == 0 && #(s ∩ c) != 0) || (d == n && #(s ∩ c) != #s)) = false := by
        have e0 (a : d = 0) : #(s ∩ c) = 0 := by rw [disjoint_iff_inter_eq_empty.mp (f.2.1 a),card_empty]
        have en (a : d = n) : #(s ∩ c) = #s := by rw [inter_eq_left.mpr (f.2.2 a)]
        simp only [Bool.or_eq_false_iff,Bool.and_eq_false_iff,beq_eq_false_iff_ne,bne_eq_false_iff_eq]
        grind
      have sg : shape ((d,s)::gs) = (d,#s)::shape gs := rfl
      rw [sg,pool,divide,if_neg (by simpa using not_lt_of_ge f.1)]
      refine List.mem_flatMap.mpr ⟨_,hm,?_⟩
      rw [v]
      simp only [Bool.false_eq_true,if_false,hc,Nat.add_sub_cancel_left]
      refine List.mem_map.mpr ⟨_,mv,?_⟩
      simp only [refineBy,shape_append,shape_block,List.append_assoc]
      rw [show #s - #(s ∩ c) = #(s \ c) by omega]
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_range',nd,?_⟩
      intro a ha b hb
      rw [← List.mem_toFinset,rangeSet,mem_Ico] at ha
      have := low b hb
      omega
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · rw [← List.mem_toFinset,rangeSet,mem_Ico] at h
        exact h.1
      exact le_trans (Nat.le_add_right _ _) (low _ h)
    intro p ord
    rw [refineBy,arrange_block,arrange_block] at ord
    obtain ⟨l,r,z⟩ := ord
    have eq : i + #(s ∩ c) + #(s \ c) = i + #s := by omega
    rw [eq] at z
    obtain ⟨k,v⟩ := ok p z
    constructor
    · refine ⟨?_,k⟩
      simpa only [pieces] using mergeRanks hs l r
    rw [List.toFinset_append,rangeSet,v,pool,union_inter_distrib_right,image_union,l]

end Xu.Tiling.LevelSearch.Reduced
