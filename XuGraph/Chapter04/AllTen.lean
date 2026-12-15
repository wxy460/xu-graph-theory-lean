import XuGraph.Chapter04.AllTenProfiles
import XuGraph.Chapter04.FrameMoment
import XuGraph.Chapter04.TilePart

namespace Xu.Tiling
open LevelSearch Template Frame
namespace Frame
variable {n m : ℕ} {I : Type} [Fintype I] {R : Squared I} {P : Template n}
    {a b : Bands} {d e : ℝ} {f : Motion}

theorem similar_figure (p : R.Perfect) (sz : R.order = n) (h : R.Projection a d)
    (g : R.swap.Projection b e) (c : P.covers f a b) (t : Valid P) (k : 2 ≤ n) :
    R.Similar (figure P t k) := by
  obtain ⟨z,w⟩ := reindex p sz h g c
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at c
  have s := congrArg (Int.cast (R := ℝ)) c.1.1.2
  have r := congrArg (Int.cast (R := ℝ)) c.1.2
  refine ⟨d⁻¹,f.swap,f.lr,f.ud,z,inv_pos.mpr h.positive,?_,?_,w⟩
  · change (P.width : ℝ) = _
    simpa only [Int.cast_natCast,Int.cast_ite,h.wide,h.high,mul_ite,inv_mul_cancel_left₀
      h.positive.ne'] using s
  change (P.height : ℝ) = _
  simpa only [Int.cast_natCast,Int.cast_ite,h.wide,h.high,mul_ite,inv_mul_cancel_left₀
    h.positive.ne'] using r

theorem locate_figure {T : Fin m → Template n} {C : List Bands} (p : R.Perfect)
    (sz : R.order = n) (t : ∀ i, Valid (T i)) (l : 2 ≤ n)
    (c : combine T C C) (av : a ∈ C) (bv : b ∈ C)
    (h : R.Projection a d) (g : R.swap.Projection b e) :
    ∃ i, R.Similar (figure (T i) (t i) l) := by
  simp only [combine,List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at c
  obtain s|⟨i,_,u,_,v⟩ := c a av b bv
  · simp [h.compatible g] at s
  exact ⟨i,similar_figure p sz h g v _ _⟩

end Frame
namespace AllTen

set_option maxRecDepth 12000
set_option maxHeartbeats 90000000
set_option Elab.async false

def examples : Fin 14 → Template 10 := fun i =>
  #v[⟨57,55,fun i => #v[⟨0,0,15⟩,⟨0,15,13⟩,⟨0,28,27⟩,⟨13,15,2⟩,⟨13,17,11⟩,⟨15,0,17⟩,⟨24,17,8⟩,⟨24,25,3⟩,⟨27,25,30⟩,⟨32,0,25⟩][i]⟩,
     ⟨65,32,fun i => #v[⟨0,0,9⟩,⟨0,9,8⟩,⟨0,17,15⟩,⟨8,9,1⟩,⟨8,10,7⟩,⟨9,0,10⟩,⟨15,10,4⟩,⟨15,14,18⟩,⟨19,0,14⟩,⟨33,0,32⟩][i]⟩,
     ⟨65,32,fun i => #v[⟨0,0,14⟩,⟨0,14,18⟩,⟨14,0,10⟩,⟨14,10,4⟩,⟨18,10,7⟩,⟨18,17,15⟩,⟨24,0,9⟩,⟨24,9,1⟩,⟨25,9,8⟩,⟨33,0,32⟩][i]⟩,
     ⟨65,33,fun i => #v[⟨0,0,9⟩,⟨0,9,10⟩,⟨0,19,14⟩,⟨9,0,8⟩,⟨9,8,1⟩,⟨10,8,7⟩,⟨10,15,4⟩,⟨14,15,18⟩,⟨17,0,15⟩,⟨32,0,33⟩][i]⟩,
     ⟨65,33,fun i => #v[⟨0,0,15⟩,⟨0,15,18⟩,⟨15,0,8⟩,⟨15,8,7⟩,⟨18,15,4⟩,⟨18,19,14⟩,⟨22,8,1⟩,⟨22,9,10⟩,⟨23,0,9⟩,⟨32,0,33⟩][i]⟩,
     ⟨65,47,fun i => #v[⟨0,0,22⟩,⟨0,22,25⟩,⟨22,0,19⟩,⟨22,19,3⟩,⟨25,19,11⟩,⟨25,30,17⟩,⟨36,19,5⟩,⟨36,24,6⟩,⟨41,0,24⟩,⟨42,24,23⟩][i]⟩,
     ⟨105,104,fun i => #v[⟨0,0,33⟩,⟨0,33,26⟩,⟨0,59,45⟩,⟨26,33,7⟩,⟨26,40,19⟩,⟨33,0,28⟩,⟨33,28,12⟩,⟨45,28,16⟩,⟨45,44,60⟩,⟨61,0,44⟩][i]⟩,
     ⟨111,98,fun i => #v[⟨0,0,41⟩,⟨0,41,57⟩,⟨41,0,26⟩,⟨41,26,15⟩,⟨56,26,11⟩,⟨56,37,4⟩,⟨57,41,3⟩,⟨57,44,54⟩,⟨60,37,7⟩,⟨67,0,44⟩][i]⟩,
     ⟨115,94,fun i => #v[⟨0,0,34⟩,⟨0,34,60⟩,⟨34,0,19⟩,⟨34,19,15⟩,⟨49,19,4⟩,⟨49,23,11⟩,⟨53,0,23⟩,⟨60,23,16⟩,⟨60,39,55⟩,⟨76,0,39⟩][i]⟩,
     ⟨130,61,fun i => #v[⟨0,0,25⟩,⟨0,25,36⟩,⟨25,0,16⟩,⟨25,16,9⟩,⟨34,16,7⟩,⟨34,23,2⟩,⟨36,23,5⟩,⟨36,28,33⟩,⟨41,0,28⟩,⟨69,0,61⟩][i]⟩,
     ⟨130,61,fun i => #v[⟨0,0,28⟩,⟨0,28,33⟩,⟨28,0,16⟩,⟨28,16,7⟩,⟨28,23,5⟩,⟨33,23,2⟩,⟨33,25,36⟩,⟨35,16,9⟩,⟨44,0,25⟩,⟨69,0,61⟩][i]⟩,
     ⟨130,69,fun i => #v[⟨0,0,25⟩,⟨0,25,16⟩,⟨0,41,28⟩,⟨16,25,9⟩,⟨16,34,7⟩,⟨23,34,2⟩,⟨23,36,5⟩,⟨25,0,36⟩,⟨28,36,33⟩,⟨61,0,69⟩][i]⟩,
     ⟨130,69,fun i => #v[⟨0,0,33⟩,⟨0,33,36⟩,⟨33,0,28⟩,⟨33,28,5⟩,⟨36,33,2⟩,⟨36,35,9⟩,⟨36,44,25⟩,⟨38,28,7⟩,⟨45,28,16⟩,⟨61,0,69⟩][i]⟩,
     ⟨130,79,fun i => #v[⟨0,0,34⟩,⟨0,34,45⟩,⟨34,0,23⟩,⟨34,23,11⟩,⟨45,23,12⟩,⟨45,35,44⟩,⟨57,0,35⟩,⟨89,35,3⟩,⟨89,38,41⟩,⟨92,0,38⟩][i]⟩][i]

theorem correct : ∀ i, Valid (examples i) := by
  unfold Valid Certificate DistinctSizes CheckAt
  decide +kernel

theorem different : Function.Injective (code ∘ examples) := by
  unfold Function.Injective
  decide +kernel

theorem joined : combine examples candidates candidates := by decide +kernel

theorem profile_size : candidates.length = 50 := by decide +kernel

theorem matching : ((candidates.product candidates).filter
    fun p => compatible p.1 p.2).length = 112 := by decide +kernel

theorem eligible : (candidates.filter fun a =>
    candidates.any (compatible a)).length = 48 := by decide +kernel

theorem vertical {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 10) :
    ∃ b ∈ candidates, ∃ d, R.Projection b d := by
  obtain ⟨b,l,d,h⟩ := Squared.project_one (keep := kept) p k
    (fun i lo hi => found i lo (by omega))
  exact ⟨b,List.contains_iff_mem.mp l,d,h⟩

noncomputable def form (i : Fin 14) := figure (examples i) (correct i) (by decide)

theorem perfect (i : Fin 14) : (form i).Perfect :=
  figure_perfect _ (correct i) _

theorem signatures (i : Fin 14) : code (examples i) = index (form i) :=
  code_index _ (correct i) _

theorem apart (i j : Fin 14) (h : (form i).Similar (form j)) : i = j := by
  apply different
  simp only [Function.comp_apply,signatures,index_similar h]

theorem exhaust {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 10) :
    ∃ i, R.Similar (form i) := by
  obtain ⟨a,av,d,h⟩ := vertical p k
  obtain ⟨b,bv,e,g⟩ := vertical (R := R.swap) p k
  exact locate_figure p k correct (by decide) joined av bv h g

theorem count : Squared.Count 10 14 (fun R => R.Perfect) :=
  ⟨form,perfect,apart,fun _ p => exhaust p (by simp [Squared.order])⟩

set_option synthInstance.maxSize 2048 in
theorem all_simple_or_compound (i : Fin 14) :
    (form i).Simple ↔ i ∈ ([0,5,6,7,8,13] : List (Fin 14)) := by
  have k : (form i).Simple ↔ GridBoxes (examples i).piece (examples i).width (examples i).height :=
    grid_iff_boxes _ _ _ (by decide) (correct i).1
  rw [k]
  clear k
  revert i
  unfold GridBoxes
  decide +kernel

def interior (i : Fin 14) : Template 9 :=
  ⟨(examples i).width - (examples i).height,(examples i).height,
    fun j => (examples i).piece j.castSucc⟩

theorem adjoined (i : Fin 14) (c : (form i).Compound) :
    Valid (interior i) ∧ ((examples i).piece 9).s = (examples i).height ∧
      ((examples i).piece 9).x = (interior i).width ∧ ((examples i).piece 9).y = 0 := by
  have l : i ∉ ([0,5,6,7,8,13] : List (Fin 14)) := fun h => (all_simple_or_compound i).2 h c
  clear c
  revert i
  unfold Valid Certificate DistinctSizes CheckAt
  decide +kernel

def sameSizes (i j : Fin 14) :=
  (examples i).width = (examples j).width ∧ (examples i).height = (examples j).height ∧
    ∀ t, ∃ u, ((examples i).piece t).s = ((examples j).piece u).s

theorem four_pairs : ∀ i ∈ ([1,3,9,11] : List (Fin 14)), sameSizes i (i+1) ∧
    sameSizes (i+1) i ∧ ¬ (form i).Similar (form (i+1)) := by
  have k : ∀ i ∈ ([1,3,9,11] : List (Fin 14)), sameSizes i (i+1) ∧
      sameSizes (i+1) i ∧ i ≠ i+1 := by
    unfold sameSizes
    decide +kernel
  intro i l
  obtain ⟨a,b,d⟩ := k i l
  exact ⟨a,b,fun h => d (apart i _ h)⟩

theorem compound_example : (form 1).Compound ∧ ¬ (form 1).SquarePart := by
  have a : ¬ (form 1).Simple := by rw [all_simple_or_compound];decide
  refine ⟨not_not.mp a,fun h => ?_⟩
  have j := Squared.squarePart_size (perfect 1) h
  simp [Squared.order] at j

theorem literal : Squared.Count 10 14 (fun R => R.Perfect ∧ ¬ R.SquarePart) := by
  refine ⟨form,fun j => ⟨perfect j,?_⟩,apart,fun _ p => exhaust p.1 (by simp [Squared.order])⟩
  intro h
  have j := Squared.squarePart_size (perfect j) h
  simp [Squared.order] at j

theorem exclude_six :
    ¬ Squared.Count 10 6 (fun R => R.Perfect) ∧
    ¬ Squared.Count 10 6 (fun R => R.Perfect ∧ ¬ R.SquarePart) := by
  constructor
  · intro h
    have l := cardinal_lower correct (by decide) different perfect h
    omega
  · intro h
    have f (i : Fin 14) : (form i).Perfect ∧ ¬ (form i).SquarePart := by
      refine ⟨perfect i,fun t => ?_⟩
      have j := Squared.squarePart_size (perfect i) t
      simp [Squared.order] at j
    have l := cardinal_lower correct (by decide) different f h
    omega

end AllTen
end Xu.Tiling
