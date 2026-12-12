import XuGraph.Chapter01.PrimitiveTournaments

namespace Xu.DGraph
open Finset

def fiveBits (ab cd : Bool) : Matrix (Fin 5) (Fin 5) Bool :=
  !![false,true,true,false,false;
     false,false,ab,false,true;
     false,!ab,false,true,false;
     true,true,false,false,cd;
     true,false,true,!cd,false]

theorem five_not_full : ∀ ab cd : Bool,
    let M := fiveBits ab cd
    ¬∀ i j, ∃ u v, M i u = true ∧ M u v = true ∧ M v j = true := by
  decide +kernel

variable {V E : Type*} [Fintype V] (D : DGraph V E)

theorem small_out_pair (t : D.Tournament) (n : D.order ≤ 6) (h : D.AllAt 3) :
    ∃ x a b, D.Arc x a ∧ D.Arc x b ∧ a ≠ b ∧ ∀ y, D.Arc x y → y = a ∨ y = b := by
  classical
  letI := Fintype.ofInjective D.ends (D.tournament_simple t).2
  have small : ∃ x, D.outDegree x ≤ 2 := by
    by_contra! large
    have le : ∑ _x : V, 3 ≤ ∑ x, D.outDegree x :=
      sum_le_sum fun x _ => large x
    rw [sum_const,card_univ,smul_eq_mul,D.degree_sums.1] at le
    change D.order*3 ≤ D.size at le
    have count := D.tournament_size t
    have pos : 0 < D.order := Fintype.card_pos_iff.mpr D.vertices
    nlinarith [Nat.mul_lt_mul_of_pos_left (show D.order-1 < 6 by omega) pos]
  obtain ⟨x,hx⟩ := small
  rw [D.out_card (D.tournament_simple t)] at hx
  obtain ⟨a,xa,_⟩ := D.walk_succ.mp (h x x)
  obtain ⟨b,xb,w⟩ := D.walk_succ.mp (h x a)
  have ne : a ≠ b := by
    rintro rfl
    exact absurd (D.tournament_no_short_return t (by decide) w) (by decide)
  have sub : ({a,b} : Finset V) ⊆ univ.filter (D.Arc x) := by
    intro y hy
    rw [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _,xa⟩
    exact mem_filter.mpr ⟨mem_univ _,xb⟩
  have eq := eq_of_subset_of_card_le sub (hx.trans (by simp [ne]))
  refine ⟨x,a,b,xa,xb,ne,fun y m => ?_⟩
  simpa only [mem_insert,mem_singleton] using
    (show y ∈ ({a,b} : Finset V) by rw [eq];exact mem_filter.mpr ⟨mem_univ _,m⟩)

set_option maxHeartbeats 800000 in
theorem no_third_power (t : D.Tournament) (n : D.order ≤ 5) : ¬ D.AllAt 3 := by
  classical
  intro h
  obtain ⟨x,a,b,xa,xb,ab,out⟩ := D.small_out_pair t (by omega) h
  have step (u v : V) (other : ∀ y, D.Arc x y → y = u ∨ y = v) :
      ∃ c, D.Arc v c ∧ D.Arc c u := by
    obtain ⟨y,xy,p⟩ := D.walk_succ.mp (h x u)
    rcases other y xy with rfl|rfl
    · exact absurd (D.tournament_no_short_return t (by decide) p) (by decide)
    obtain ⟨c,yc,q⟩ := D.walk_succ.mp p
    exact ⟨c,yc,D.walk_one.mp q⟩
  obtain ⟨c,bc,ca⟩ := step a b out
  obtain ⟨d,ad,db⟩ := step b a (fun y m => (out y m).symm)
  have irr (i : V) : ¬D.Arc i i := fun z => D.arc_ne_tournament t z rfl
  have na := D.arc_ne_tournament t xa
  have nb := D.arc_ne_tournament t xb
  have nc : x ≠ c := fun e => D.tournament_asymm t xb (e.symm ▸ bc)
  have nd : x ≠ d := fun e => D.tournament_asymm t xa (e.symm ▸ ad)
  have ac := (D.arc_ne_tournament t ca).symm
  have ad' := D.arc_ne_tournament t ad
  have bc' := D.arc_ne_tournament t bc
  have bd := (D.arc_ne_tournament t db).symm
  have cd : c ≠ d := fun e => D.tournament_asymm t bc (e.symm ▸ db)
  let S : Finset V := {x,a,b,c,d}
  have card : S.card = 5 := by simp [S,na,nb,nc,nd,ab,ac,ad',bc',bd,cd]
  have full : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,card];exact n)
  let f : Fin 5 → V := ![x,a,b,c,d]
  have onto : Function.Surjective f := by
    intro i
    have m : i ∈ S := full.symm ▸ mem_univ i
    simp only [S,mem_insert,mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    exact ⟨4,rfl⟩
  let g (u v) := decide (D.Arc u v)
  let M := fiveBits (g a b) (g c d)
  have xc : ¬D.Arc x c := fun z => (out c z).elim ac.symm bc'.symm
  have xd : ¬D.Arc x d := fun z => (out d z).elim ad'.symm bd.symm
  have rev (i j : V) : D.Arc i j → ¬D.Arc j i := D.tournament_asymm t
  have lift (i j) : D.Arc (f i) (f j) → M i j = true := by
    fin_cases i <;> fin_cases j <;>
      simp [M,fiveBits,g,f,irr,xc,xd,rev _ _ xa,rev _ _ xb,rev _ _ bc,rev _ _ ca,
        rev _ _ ad,rev _ _ db] <;> exact rev _ _
  apply five_not_full (g a b) (g c d)
  intro i j
  obtain ⟨u,a,p⟩ := D.walk_succ.mp (h (f i) (f j))
  obtain ⟨v,b,w⟩ := D.walk_succ.mp p
  obtain ⟨k,rfl⟩ := onto u
  obtain ⟨l,rfl⟩ := onto v
  exact ⟨k,l,lift _ _ a,lift _ _ b,lift _ _ (D.walk_one.mp w)⟩

end Xu.DGraph
