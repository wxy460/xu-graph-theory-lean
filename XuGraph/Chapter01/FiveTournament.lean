import XuGraph.Chapter01.TournamentWitnesses

namespace Xu
namespace DGraph
open TournamentPowers Matrices
variable {V E : Type*} [Fintype V] (D : DGraph V E)

set_option maxHeartbeats 700000 in
theorem five_label (t : D.Tournament) (s : D.Strong) (n : D.order = 5) :
    ∃ (a b c d e : Bool) (f : Fin 5 ≃ V),
      ∀ x y, (diagram (chords a b c d e)).Arc x y ↔ D.Arc (f x) (f y) := by
  classical
  obtain ⟨i⟩ := D.vertices
  obtain ⟨p,_,e⟩ := D.moon t s i 5 (by decide) n.ge
  obtain ⟨j,a,w⟩ := D.walk_succ.mp (show D.WalkAt i i 5 from ⟨p,e⟩)
  obtain ⟨k,b,w⟩ := D.walk_succ.mp w
  obtain ⟨l,c,w⟩ := D.walk_succ.mp w
  obtain ⟨m,d,w⟩ := D.walk_succ.mp w
  have z := D.walk_one.mp w
  have skip {u v w : V} (r : D.Arc u v) (q : D.Arc v w) : u ≠ w :=
    fun h => D.tournament_asymm t r (h.symm ▸ q)
  have ik := skip a b
  have jl := skip b c
  have km := skip c d
  have li := skip d z
  have mj := skip z a
  let f : Fin 5 → V := ![i,j,k,l,m]
  have inj : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [f,ik,jl,km,li,mj,ik.symm,jl.symm,km.symm,li.symm,mj.symm,
        D.arc_ne_tournament t a,D.arc_ne_tournament t b,D.arc_ne_tournament t c,
        D.arc_ne_tournament t d,D.arc_ne_tournament t z,(D.arc_ne_tournament t a).symm,
        (D.arc_ne_tournament t b).symm,(D.arc_ne_tournament t c).symm,
        (D.arc_ne_tournament t d).symm,(D.arc_ne_tournament t z).symm]
  let g : Fin 5 ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(Fintype.card_fin 5).trans n.symm⟩)
  let r (x y : V) := decide (D.Arc x y)
  have opp {x y : V} (ne : x ≠ y) : ¬ D.Arc x y ↔ D.Arc y x :=
    ⟨(D.comparable t x y ne).resolve_left,D.tournament_asymm t⟩
  have irr (x : V) : ¬ D.Arc x x := fun h => D.arc_ne_tournament t h rfl
  refine ⟨r i k,r j l,r k m,r l i,r m j,g,fun x y => ?_⟩
  rw [diagram_arc]
  change _ ↔ D.Arc (f x) (f y)
  fin_cases x <;> fin_cases y <;>
    simp [chords,f,r,irr,a,b,c,d,z,D.tournament_asymm t a,D.tournament_asymm t b,
      D.tournament_asymm t c,D.tournament_asymm t d,D.tournament_asymm t z,
      opp ik,opp jl,opp km,opp li,opp mj]

theorem five_excludes_five (t : D.Tournament) (s : D.Strong) (n : D.order = 5) :
    D.exponent ≠ 5 := by
  obtain ⟨a,b,c,d,e,f,eq⟩ := D.five_label t s n
  have same := (diagram (chords a b c d e)).all_equiv D f eq
  have p := (D.exponent_large t s n.ge).1
  intro h
  have full₅ := (D.exponent_spec p).2
  rw [h,← same,← full_iff] at full₅
  have full₄ := (same 4).mp ((full_iff _ _).mp (chords_four a b c d e full₅))
  have le := D.exponent_le (by decide) full₄
  omega

theorem five_possibilities (t : D.Tournament) (s : D.Strong) (n : D.order = 5) :
    D.exponent = 4 ∨ D.exponent = 6 ∨ D.exponent = 7 := by
  obtain ⟨p,le⟩ := D.exponent_large t s n.ge
  have ge := D.tournament_exponent_lower t p
  have no₅ := D.five_excludes_five t s n
  have no₃ : D.exponent ≠ 3 := by
    intro h
    exact D.no_third_power t n.le (h ▸ (D.exponent_spec p).2)
  omega
end DGraph

namespace TournamentPowers
theorem last (n : ℕ) (h : 5 ≤ n) : Realized n (n+2) := by
  haveI : NeZero n := ⟨by omega⟩
  exact ⟨_,_,inferInstance,SlowTournaments.T n,Fintype.card_fin _,
    SlowTournaments.tournament n,SlowTournaments.extremal n h⟩

theorem order_five (k : ℕ) : Realized 5 k ↔ k = 4 ∨ k = 6 ∨ k = 7 := by
  constructor
  · rintro ⟨V,E,inst,D,n,t,h,rfl⟩
    exact D.five_possibilities t (D.primitive_strong h) n
  rintro (rfl|rfl|rfl)
  · exact five_four
  · exact five_six
  exact last 5 (by decide)

end TournamentPowers
end Xu
