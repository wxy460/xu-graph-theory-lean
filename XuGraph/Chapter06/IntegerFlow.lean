import XuGraph.Chapter02.IntegralCycles
import XuGraph.Chapter02.SignedEdges

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph

variable [Fintype E]

def IntegerFlow (D : DGraph V E) (f : E → ℤ) :=
  D.CycleVector fun i => (f i : ℝ)

def KFlow (D : DGraph V E) (k : ℕ) (f : E → ℤ) :=
  D.IntegerFlow f ∧ ∀ e, |f e| < (k : ℤ)

def NZFlow (D : DGraph V E) (k : ℕ) (f : E → ℤ) :=
  D.KFlow k f ∧ ∀ e, f e ≠ 0

def PositiveFlow (D : DGraph V E) (k : ℕ) (f : E → ℤ) :=
  D.KFlow k f ∧ ∀ e, 0 < f e

theorem KFlow.mono (h : D.KFlow k f) (l : k ≤ m) : D.KFlow m f :=
  ⟨h.1,fun i => (h.2 i).trans_le (by exact_mod_cast l)⟩

theorem NZFlow.mono (h : D.NZFlow k f) (l : k ≤ m) : D.NZFlow m f :=
  ⟨h.1.mono l,h.2⟩

theorem NZFlow.two [Nonempty E] (h : D.NZFlow k f) : 2 ≤ k := by
  obtain ⟨i⟩ := ‹Nonempty E›
  have a := abs_lt.mp (h.1.2 i)
  have c := h.2 i
  omega

theorem PositiveFlow.nz (h : D.PositiveFlow k f) : D.NZFlow k f :=
  ⟨h.1,fun e => (h.2 e).ne'⟩

theorem IntegerFlow.cuts [Fintype V] (h : D.IntegerFlow f) (S : Set V) :
    (∑ i, if D.Leaves S i then f i else 0) = ∑ i, if D.Enters S i then f i else 0 := by
  have q := D.cycle_iff_all_cuts.mp h S
  apply Int.cast_injective (α := ℝ)
  simpa [outWeight,inWeight] using q

theorem IntegerFlow.bridge [Fintype V] (h : D.IntegerFlow f) (b : D.underlying.Bridge e) : f e = 0 :=
  Int.cast_eq_zero.mp (D.bridge_vanish h b)

theorem IntegerFlow.odd [DecidableEq V] (h : D.IntegerFlow f) :
    D.underlying.EvenOn (univ.filter fun i => Odd (f i)) := D.odd_support_even f h

theorem NZFlow.no_bridge [Fintype V] (h : D.NZFlow k f) (e : E) :
    ¬D.underlying.Bridge e := fun b => h.2 e (h.1.1.bridge b)

theorem two_iff [Fintype V] [DecidableEq V] :
    (∃ f, D.NZFlow 2 f) ↔ D.underlying.EvenGraph := by
  rw [← D.unit_iff_even]
  constructor
  · rintro ⟨f,⟨v,b⟩,h⟩
    exact ⟨f,v,fun i => by have := h i; have := abs_lt.mp (b i); omega⟩
  rintro ⟨f,v,h⟩
  exact ⟨f,⟨v,fun i => by have := h i; rw [abs_lt];omega⟩,fun i => by have := h i; omega⟩

variable [DecidableEq V]

def netFlux (D : DGraph V E) (f : E → ℤ) (x : V) : ℤ :=
  ∑ i, D.incidence x i * f i

theorem integer_iff : D.IntegerFlow f ↔ ∀ v, D.netFlux f v = 0 := D.integral_balance f

theorem netFlux_sums (v : V) :
    D.netFlux f v = (∑ i, if D.tail i = v then f i else 0) -
      ∑ i, if D.head i = v then f i else 0 := by
  simp [netFlux,incidence,sub_mul,sum_sub_distrib,ite_mul]

theorem netFlux_cut (S : Finset V) :
    ∑ v ∈ S, D.netFlux f v = ∑ i, ((if D.tail i ∈ S then f i else 0) -
      (if D.head i ∈ S then f i else 0)) := by
  simp only [netFlux_sums,← sum_sub_distrib]
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem sum_netFlux [Fintype V] : ∑ v, D.netFlux f v = 0 := by
  simp [netFlux_cut]

end DGraph

namespace UGraph
variable [Fintype E]
def HasKFlow (G : UGraph V E) (k : ℕ) := ∃ D : DGraph V E, G.IsOrientation D ∧ ∃ f, D.KFlow k f

def HasNZFlow (G : UGraph V E) (k : ℕ) := ∃ D : DGraph V E, G.IsOrientation D ∧ ∃ f, D.NZFlow k f

def HasPositiveFlow (G : UGraph V E) (k : ℕ) :=
  ∃ D : DGraph V E, G.IsOrientation D ∧ ∃ f, D.PositiveFlow k f

theorem HasNZFlow.mono (h : G.HasNZFlow k) (l : k ≤ m) : G.HasNZFlow m := by
  obtain ⟨D,o,f,b⟩ := h
  exact ⟨D,o,f,b.mono l⟩

theorem HasNZFlow.no_bridge [Fintype V] (h : G.HasNZFlow k) (e : E) : ¬G.Bridge e := by
  obtain ⟨D,rfl,f,t⟩ := h
  exact t.no_bridge e

end UGraph

end
end Xu
