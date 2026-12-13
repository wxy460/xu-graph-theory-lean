import XuGraph.Chapter07.CayleyPrimePowers

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

namespace Six

abbrev Board := Bool × Fin 3

variable [Finite G] [Finite V] [MulAction G V] {x : V}

theorem orbit_three (sz : Nat.card V = 6) (t : Full G x) (P : Sylow 3 G) (y : V) :
    (stabilizer P y).index = 3 := by
  have i := (t.change y).sylow (d := 1) P (by rw [sz];decide)
  have b : (stabilizer P y).index ≤ 6 := by rw [index_stabilizer,← sz];exact Set.ncard_le_card _
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp P.isPGroup'
  obtain ⟨k,_,l⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (show (stabilizer P y).index ∣ 3^n from e ▸ (stabilizer P y).index_dvd_card)
  rcases k with _|(_|k)
  · rw [l] at i;exact False.elim ((by decide : ¬3^1 ∣ 3^0) i)
  · exact l
  have a : 3^2 ≤ 3^(k+2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [l] at b
  exact ((by decide : ¬3^2 ≤ 6) (a.trans b)).elim

omit [Finite V] [Finite G] in
theorem move_both {y : V} (a : (stabilizer G x).index = 3)
    (b : (stabilizer G y).index = 3) : ∃ g : G, g • x ≠ x ∧ g • y ≠ y := by
  have one (z : V) (e : (stabilizer G z).index = 3) : ∃ g : G, g • z ≠ z := by
    by_contra! n
    have h : stabilizer G z = ⊤ := top_unique fun g _ => mem_stabilizer_iff.mpr (n g)
    rw [h,index_top] at e
    contradiction
  obtain ⟨g,r⟩ := one x a
  obtain ⟨h,s⟩ := one y b
  by_cases u : g • y = y
  · by_cases v : h • x = x
    · refine ⟨g*h,by rwa [mul_smul,v],?_⟩
      rw [mul_smul]
      exact fun k => s (MulAction.injective g (k.trans u.symm))
    exact ⟨h,v,s⟩
  exact ⟨g,r,u⟩

omit [Finite V] in
theorem cube_fixes (pG : IsPGroup 3 G) (a : (stabilizer G x).index = 3) (g : G) :
    g^3 • x = x := by
  haveI := normal_index pG a
  have h : Nat.card (G ⧸ stabilizer G x) = 3 := (stabilizer G x).index_eq_card.symm.trans a
  apply mem_stabilizer_iff.mp
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' _ (g ^ 3) = _
  rw [map_pow,← h]
  exact pow_card_eq_one'

omit [Finite V] [Finite G] in
theorem three_places {g : G} (a : g • x ≠ x) (b : g^3 • x = x) :
    Function.Injective fun i : Fin 3 => (g ^ i.val) • x := by
  have c : g • (g • (g • x)) = x := by simpa [pow_succ,mul_smul] using b
  have d : g • (g • x) ≠ x := fun h => a ((congrArg (g • ·) h).symm.trans c)
  have e : g • (g • x) ≠ g • x := fun h => a (MulAction.injective g h)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ,mul_smul,a,a.symm,d,d.symm,e,e.symm]

theorem label_orbits (sz : Nat.card V = 6) (t : Full G x) (P : Sylow 3 G) :
    ∃ (g : P) (f : Board ≃ V), ∀ b i, f (b,i+1) = g • f (b,i) := by
  have a := orbit_three sz t P
  obtain ⟨y,h⟩ : ∃ y, y ∉ orbit P x := by
    by_contra! n
    have r := a x
    rw [index_stabilizer,Set.eq_univ_of_forall n,Set.ncard_univ,sz] at r
    contradiction
  obtain ⟨g,b,c⟩ := move_both (a x) (a y)
  let v : Bool → V := fun z => if z then y else x
  let f (u : Board) := g ^ u.2.val • v u.1
  have d (i j : Fin 3) : f (false,i) ≠ f (true,j) := by
    intro eq
    apply h
    refine ⟨(g ^ j.val)⁻¹ * g ^ i.val,?_⟩
    dsimp only
    rw [mul_smul,inv_smul_eq_iff]
    exact eq
  have inj : Function.Injective f := by
    rintro ⟨_|_,i⟩ ⟨_|_,j⟩ u
    · exact Prod.ext rfl (three_places b (cube_fixes P.isPGroup' (a x) g) u)
    · exact (d i j u).elim
    · exact (d j i u.symm).elim
    exact Prod.ext rfl (three_places c (cube_fixes P.isPGroup' (a y) g) u)
  letI := Fintype.ofFinite V
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [← Nat.card_eq_fintype_card (α := V),sz];decide⟩
  refine ⟨g,Equiv.ofBijective f bij,fun z i => ?_⟩
  change g ^ (i+1 : Fin 3).val • v z = g • g ^ i.val • v z
  have w := cube_fixes P.isPGroup' (a (v z)) g
  fin_cases i <;> simp [pow_succ,mul_smul] at w ⊢
  exact w.symm

end Six

end Cayley.Small

end
end Xu
