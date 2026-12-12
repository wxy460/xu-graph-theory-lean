import XuGraph.Chapter01.FiveTournament

namespace Xu
namespace DGraph
open Matrices
variable {V E : Type*} (D : DGraph V E) (a : V)

noncomputable def duplicateArcs (x y : Option V) : Bool := by
  classical
  exact decide (D.Arc (x.getD a) (y.getD a) ∨ x = none ∧ y = some a)

noncomputable abbrev duplicate := diagram (D.duplicateArcs a)

theorem duplicate_arc (x y : Option V) :
    (D.duplicate a).Arc x y ↔ D.Arc (x.getD a) (y.getD a) ∨ x = none ∧ y = some a := by
  classical
  simp [duplicate,diagram_arc,duplicateArcs]

theorem duplicate_tournament (t : D.Tournament) : (D.duplicate a).Tournament := by
  apply diagram_tournament
  · intro x y h g
    rw [← diagram_arc,← show D.duplicate a = diagram (D.duplicateArcs a) from rfl,
      duplicate_arc] at h g
    rcases h with b | ⟨rfl,rfl⟩
    · rcases g with c | ⟨rfl,rfl⟩
      · exact D.tournament_asymm t b c
      exact D.arc_ne_tournament t b rfl
    rcases g with c | ⟨bad,_⟩
    · exact D.arc_ne_tournament t c rfl
    contradiction
  intro x y ne
  rw [← diagram_arc,← diagram_arc,← show D.duplicate a = diagram (D.duplicateArcs a) from rfl,
      duplicate_arc,duplicate_arc]
  by_cases e : x.getD a = y.getD a
  · cases x <;> cases y <;> simp_all
  exact (D.comparable t _ _ e).imp Or.inl Or.inl

theorem duplicate_lift {k : ℕ} (pos : 0 < k) (x y : Option V)
    (w : D.WalkAt (x.getD a) (y.getD a) k) : (D.duplicate a).WalkAt x y k := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    by_cases p : k = 0
    · subst k
      exact (D.duplicate a).walk_one.mpr
        ((D.duplicate_arc a x y).mpr (.inl (D.walk_one.mp w)))
    obtain ⟨z,r,q⟩ := D.walk_succ.mp w
    exact (D.duplicate a).walk_succ.mpr
      ⟨some z,(D.duplicate_arc a x _).mpr (.inl r),ih (by omega) _ q⟩

variable [Fintype V]

theorem all_returns (t : D.Tournament) (s : D.Strong) (n : 5 ≤ D.order)
    (k : ℕ) (p : 3 ≤ k) : D.WalkAt a a k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases le : k ≤ 5
    · obtain ⟨q,_,e⟩ := D.moon t s a k p (le.trans n)
      exact ⟨q,e⟩
    obtain ⟨q,_,e⟩ := D.moon t s a 3 le_rfl (by change 3 ≤ D.order;omega)
    have w := (ih (k-3) (by omega) (by omega)).join (show D.WalkAt a a 3 from ⟨q,e⟩)
    rwa [Nat.sub_add_cancel p] at w

theorem duplicate_project (t : D.Tournament) (s : D.Strong) (n : 5 ≤ D.order)
    (k : ℕ) (y : Option V) (w : (D.duplicate a).WalkAt (some a) y k) :
    D.WalkAt a (y.getD a) k := by
  induction k generalizing y with
  | zero =>
    obtain rfl := (D.duplicate a).walk_zero_iff.mp w
    exact D.walk_zero a
  | succ k ih =>
    obtain ⟨z,p,q⟩ := (D.duplicate a).walk_add.mp w
    have r := ih _ p
    rcases (D.duplicate_arc a _ _).mp ((D.duplicate a).walk_one.mp q) with e | ⟨rfl,rfl⟩
    · exact r.join (D.walk_one.mpr e)
    have pos : 0 < k := Nat.pos_of_ne_zero (by
      rintro rfl
      exact Option.some_ne_none a ((D.duplicate a).walk_zero_iff.mp p))
    have ge := D.tournament_no_short_return t pos (x := a) r
    exact D.all_returns a t s n _ (by omega)

theorem enlarge (t : D.Tournament) (p : D.Primitive) (n : 5 ≤ D.order) :
    ∃ x, (D.duplicate x).Primitive ∧ (D.duplicate x).exponent = D.exponent := by
  have big := D.tournament_exponent_lower t p
  have bad : ¬D.AllAt (D.exponent-1) :=
    fun h => absurd (D.exponent_le (by omega) h) (by omega)
  unfold AllAt at bad
  push Not at bad
  obtain ⟨x,y,fail⟩ := bad
  obtain ⟨pos,h⟩ := D.exponent_spec p
  have all : (D.duplicate x).AllAt D.exponent := fun i j => D.duplicate_lift x pos i j (h _ _)
  exact ⟨x,⟨_,pos,all⟩,(D.duplicate x).exponent_eq pos all (fun _ e =>
    fail (D.duplicate_project x t (D.primitive_strong p) n _ (some y) (e _ _)))⟩

end DGraph

namespace TournamentPowers

variable {n m k : ℕ}

theorem Realized.succ (r : Realized n k) (lo : 5 ≤ n) : Realized (n+1) k := by
  obtain ⟨V,E,inst,D,rfl,t,h,rfl⟩ := r
  obtain ⟨x,p,e⟩ := D.enlarge t h lo
  exact ⟨_,_,inferInstance,D.duplicate x,Fintype.card_option,D.duplicate_tournament x t,p,e⟩

theorem Realized.larger (r : Realized n k) (lo : 5 ≤ n) (ge : n ≤ m) : Realized m k := by
  induction m,ge using Nat.le_induction with
  | base => exact r
  | succ m _ ih => exact ih.succ (by omega)

theorem order_six_and_above (n k : ℕ) (lo : 6 ≤ n) :
    Realized n k ↔ 3 ≤ k ∧ k ≤ n+2 := by
  constructor
  · rintro ⟨V,E,inst,D,rfl,t,h,rfl⟩
    exact ⟨D.tournament_exponent_lower t h,(D.exponent_large t (D.primitive_strong h) (by omega)).2⟩
  rintro ⟨s,b⟩
  by_cases big : 7 ≤ k
  · have e := (last (k-2) (by omega)).larger (m := n) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  interval_cases k
  · exact (realizes six_counterexample).larger (by decide) lo
  · exact five_four.larger (by decide) (by omega)
  · exact six_five.larger (by decide) lo
  · exact five_six.larger (by decide) (by omega)

theorem both_extensions (lo : 5 ≤ n) (a : 3 ≤ k) (b : k ≤ n+2)
    (h : Realized n k) : Realized (n+1) k ∧ Realized (n+1) (k+1) :=
  ⟨h.succ lo,(order_six_and_above _ _ (by omega)).mpr ⟨by omega,by omega⟩⟩

end TournamentPowers
end Xu
