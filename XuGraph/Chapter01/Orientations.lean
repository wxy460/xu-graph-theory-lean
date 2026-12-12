import XuGraph.Chapter01.Counting

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E)

noncomputable def extend (b : {e // ¬ G.Loop e} → Bool) (e : E) : Bool := by
  classical
  exact if h : ¬ G.Loop e then b ⟨e, h⟩ else false

theorem orient_eq (b c : E → Bool) :
    G.orient b = G.orient c ↔ ∀ e, ¬ G.Loop e → b e = c e := by
  have diag (e : E) : G.Loop e ↔ (G.ends e).out.1 = (G.ends e).out.2 := by
    unfold Loop
    conv => lhs; arg 1; rw [← (G.ends e).out_eq]
    rfl
  constructor
  · intro h e he
    rw [diag] at he
    have same := congrArg (fun D : DGraph V E => D.ends e) h
    change (if b e then (G.ends e).out.swap else (G.ends e).out) =
      (if c e then (G.ends e).out.swap else (G.ends e).out) at same
    cases hb : b e <;> cases hc : c e <;> simp [hb, hc, Prod.ext_iff, he] at same ⊢
  · intro h
    apply DGraph.ext
    funext e
    change (if b e then (G.ends e).out.swap else (G.ends e).out) =
      (if c e then (G.ends e).out.swap else (G.ends e).out)
    by_cases he : G.Loop e
    · rw [diag] at he
      cases b e <;> cases c e <;> simp [Prod.ext_iff, he]
    rw [h e he]

theorem orientations_general [Fintype E] :
    Nat.card {D // G.IsOrientation D} = 2 ^ Nat.card {e // ¬ G.Loop e} := by
  classical
  let f : ({e // ¬ G.Loop e} → Bool) → {D // G.IsOrientation D} :=
    fun b => ⟨G.orient (G.extend b), G.orient_valid _⟩
  have inj : Function.Injective f := by
    intro b c eq
    have h := (G.orient_eq _ _).mp (congrArg Subtype.val eq)
    funext e
    simpa [extend, e.property] using h e e.property
  have surj : Function.Surjective f := by
    rintro ⟨D, hD⟩
    have opt (e : E) : ∃ b, G.symmetric.ends (e, b) = D.ends e := by
      have eq : s((G.ends e).out.1, (G.ends e).out.2) = s((D.ends e).1, (D.ends e).2) :=
        (G.ends e).out_eq.trans (congrArg (fun H : UGraph V E => H.ends e) hD.symm)
      rcases Sym2.eq_iff.mp eq with h | h
      · exact ⟨false, Prod.ext h.1 h.2⟩
      · exact ⟨true, Prod.ext h.2 h.1⟩
    choose b hb using opt
    refine ⟨fun e => b e, Subtype.ext ?_⟩
    apply Eq.trans _ (show G.orient b = D from DGraph.ext (funext hb))
    apply (G.orient_eq _ _).mpr
    intro e he
    simp [extend, he]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_bool, Nat.card_eq_fintype_card]

theorem orient_injective (hl : ∀ e, ¬G.Loop e) : Function.Injective G.orient :=
  fun b c h => funext fun e => (G.orient_eq b c).mp h e (hl e)

theorem orientations [Fintype E] (hl : ∀ e, ¬G.Loop e) :
    Nat.card {D // G.IsOrientation D} = 2 ^ G.size := by
  rw [G.orientations_general, Nat.card_congr (Equiv.subtypeUnivEquiv hl),
    Nat.card_eq_fintype_card]
  rfl

end Xu.UGraph
