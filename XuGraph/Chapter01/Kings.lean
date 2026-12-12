import XuGraph.Chapter01.Diameter
import XuGraph.Chapter01.LineDistance
import Mathlib.Tactic.FinCases

namespace Xu
open Finset
variable {V E : Type*}

theorem Chain.distance_two {R : E → V → V → Prop} {x y : V} :
    distance R x y ≤ 2 ↔ x = y ∨ (∃ e, R e x y) ∨
      ∃ z, (∃ e, R e x z) ∧ (∃ e, R e z y) := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (distance_le_iff (n := 2)).mp (by simpa using h)
    cases p with
    | nil => exact .inl rfl
    | @cons _ z _ e a p =>
      change p.length + 1 ≤ 2 at hp
      have le : distance R z y ≤ 1 :=
        p.distance_le.trans (by rw [← Nat.cast_one (R := ℕ∞),ENat.coe_le_coe];omega)
      rcases distance_one.mp le with rfl | arc
      · exact .inr (.inl ⟨e,a⟩)
      · exact .inr (.inr ⟨z,⟨e,a⟩,arc⟩)
  · rintro (rfl | a | ⟨z,a,b⟩)
    · simp [distance_self]
    · exact (distance_one.mpr (.inr a)).trans (by norm_num)
    · rw [show (2 : ℕ∞) = 1+1 by norm_num]
      exact (triangle _ x z y).trans (add_le_add (distance_one.mpr (.inr a))
        (distance_one.mpr (.inr b)))

namespace DGraph
variable (D : DGraph V E) {x y : V}

def King (x : V) := ∀ y, D.distance x y ≤ 2

theorem king_iff (x : V) :
    D.King x ↔ ∀ y, x = y ∨ D.Arc x y ∨ ∃ z, D.Arc x z ∧ D.Arc z y :=
  forall_congr' fun _ => Chain.distance_two

theorem tournament_simple (t : D.Tournament) : D.Simple := by
  refine ⟨fun e h => t.1.1 e h,fun a b h => t.1.2 ?_⟩
  exact congrArg (fun p : V × V => s(p.1,p.2)) h

theorem tournament_asymm (t : D.Tournament) (a : D.Arc x y) : ¬ D.Arc y x := by
  obtain ⟨e,he⟩ := a
  rintro ⟨f,hf⟩
  have eq : e = f := t.1.2 ((D.compatible he).trans
    (Sym2.eq_swap.trans (D.compatible hf).symm))
  subst f
  exact (D.tournament_simple t).1 e ((congrArg Prod.fst he).trans (congrArg Prod.snd hf).symm)

def Covers (y x : V) := ∀ z, D.Arc x z → D.Arc y z

theorem cover_exists (t : D.Tournament) (h : ¬D.King x) :
    ∃ y, D.Arc y x ∧ D.Covers y x := by
  rw [king_iff] at h
  push Not at h
  obtain ⟨y,ne,nxy,ht⟩ := h
  refine ⟨y,((D.underlying_adj _ _).mp (t.2 _ _ ne)).resolve_left nxy,?_⟩
  intro z arc
  have neq : y ≠ z := fun e => nxy (e ▸ arc)
  exact ((D.underlying_adj _ _).mp (t.2 _ _ neq)).resolve_right (ht z arc)

variable [Fintype E] [DecidableEq V]

theorem out_card (s : D.Simple) (x : V) [Fintype V] [DecidablePred (D.Arc x)] :
    D.outDegree x = #{y | D.Arc x y} := by
  unfold outDegree
  rw [← card_filter]
  apply card_bij (fun e _ => D.head e)
  · exact fun e h => mem_filter.mpr ⟨mem_univ _,e,Prod.ext (mem_filter.mp h).2 rfl⟩
  · intro a ha b hb h
    exact s.2 (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h)
  · intro y hy
    obtain ⟨e,eq⟩ := (mem_filter.mp hy).2
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩

variable [Fintype V]

theorem cover_out_lt (t : D.Tournament) (a : D.Arc y x) (h : D.Covers y x) :
    D.outDegree x < D.outDegree y := by
  classical
  rw [D.out_card (D.tournament_simple t),D.out_card (D.tournament_simple t)]
  apply card_lt_card
  refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,h z (mem_filter.mp hz).2⟩,?_⟩
  intro sub
  have p := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,a⟩))).2
  exact D.tournament_asymm t p p

theorem king_of_max (t : D.Tournament) (h : D.outDegree x = D.maxOut) : D.King x := by
  by_contra bad
  obtain ⟨y,a,c⟩ := D.cover_exists t bad
  exact (D.cover_out_lt t a c).not_ge (h.symm ▸ (show D.outDegree y ≤ D.maxOut
    from le_sup' D.outDegree (mem_univ y)))

theorem king_covers (t : D.Tournament) (x : V) : ∃ y, D.King y ∧ D.Covers y x := by
  classical
  let S := univ.filter (fun y => D.Covers y x)
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,fun _ a => a⟩
  obtain ⟨y,hy,top⟩ := S.exists_max_image D.outDegree ⟨x,hx⟩
  have c := (mem_filter.mp hy).2
  refine ⟨y,?_,c⟩
  by_contra bad
  obtain ⟨z,a,d⟩ := D.cover_exists t bad
  exact (D.cover_out_lt t a d).not_ge
    (top z (mem_filter.mpr ⟨mem_univ _,fun u r => d u (c u r)⟩))

theorem third_king (t : D.Tournament) (hx : D.King x) (hy : D.King y) (ne : x ≠ y) :
    ∃ z, D.King z ∧ z ≠ x ∧ z ≠ y := by
  have aux (u v : V) (hu : D.King u) (a : D.Arc v u) :
      ∃ z, D.King z ∧ z ≠ u ∧ z ≠ v := by
    rcases (D.king_iff _).mp hu v with e | b | ⟨w,uw,wv⟩
    · subst v; exact (D.tournament_asymm t a a).elim
    · exact (D.tournament_asymm t a b).elim
    obtain ⟨z,hz,c⟩ := D.king_covers t w
    have zv := c v wv
    exact ⟨z,hz,fun e => D.tournament_asymm t a (e ▸ zv),
      fun e => by subst z; exact D.tournament_asymm t zv zv⟩
  rcases (D.underlying_adj _ _).mp (t.2 x y ne) with a | a
  · obtain ⟨z,hz,p,q⟩ := aux y x hy a
    exact ⟨z,hz,q,p⟩
  · exact aux x y hx a

end DGraph
end Xu
