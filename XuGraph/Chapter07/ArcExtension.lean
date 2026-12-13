import XuGraph.Chapter07.ArcAction

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

theorem lift_permutation (f : E → V) (q : Equiv.Perm E)
    (h : ∀ i j, f i = f j ↔ f (q i) = f (q j)) :
    ∃ p : Equiv.Perm V, (∀ i, p (f i) = f (q i)) ∧ ∀ x ∉ Set.range f, p x = x := by
  let u : V → V := fun x => if hx : x ∈ Set.range f then f (q hx.choose) else x
  have fixed (x) (a : x ∉ Set.range f) : u x = x := dif_neg a
  have eq (i : E) : u (f i) = f (q i) := by
    let a : f i ∈ Set.range f := ⟨i,rfl⟩
    exact (dif_pos a).trans ((h _ _).mp a.choose_spec)
  have inj : Function.Injective u := by
    intro x y t
    by_cases a : x ∈ Set.range f
    · obtain ⟨i,rfl⟩ := a
      rw [eq] at t
      by_cases b : y ∈ Set.range f
      · obtain ⟨j,rfl⟩ := b
        rw [eq] at t
        exact (h i j).mpr t
      exact (b ⟨_,t.trans (fixed y b)⟩).elim
    rw [fixed x a] at t
    by_cases b : y ∈ Set.range f
    · obtain ⟨j,rfl⟩ := b
      exact (a ⟨_,(eq j).symm.trans t.symm⟩).elim
    exact t.trans (fixed y b)
  have sur : Function.Surjective u := by
    intro x
    by_cases a : x ∈ Set.range f
    · obtain ⟨i,rfl⟩ := a
      obtain ⟨j,rfl⟩ := q.surjective i
      exact ⟨_,eq j⟩
    exact ⟨_,fixed x a⟩
  exact ⟨Equiv.ofBijective u ⟨inj,sur⟩,eq,fixed⟩

namespace DGraph
variable {D : DGraph V E}

theorem EdgeIso.extend {q : Equiv.Perm E} (h : D.EdgeIso D q) :
    ∃ p : Equiv.Perm V, D.Induced D p q ∧ ∀ x, D.Bare x → p x = x := by
  obtain ⟨p,e,b⟩ := lift_permutation D.endpoint (Equiv.prodCongr q (Equiv.refl Bool)) h.eq
  exact ⟨p,fun a => Prod.ext (e (a,false)).symm (e (a,true)).symm,
    fun x i => b x fun ⟨j,r⟩ => i j r⟩

theorem edgeGroup_iff (s : D.Simple) (q : Equiv.Perm E) :
    q ∈ edgeGroup s ↔ D.EdgeIso D q := by
  constructor
  · rintro ⟨p,rfl⟩
    exact edgeAction_edge s p
  intro h
  obtain ⟨p,hp,_⟩ := h.extend
  exact ⟨⟨p,hp.point⟩,(edgeAction_ends s _).unique s hp⟩

end DGraph

end
end Xu
