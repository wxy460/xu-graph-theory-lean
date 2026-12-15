import XuGraph.Chapter07.HSOrbit

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

def frame : List V := [12,9,4,23,3,2,1,0]

def holds (p : Perm V) (s : ℕ) := ∀ x, s.testBit x.val = true → p (x : V) = x

def first : ℕ := 8393247
def second : ℕ := 358907925136572665565727
def third : ℕ := 1267648545998809353201035247615

theorem initial {p : Perm V} (h : p ∈ anchors group frame) : holds p first :=
  fun x hx => h.2 _ ((by decide +kernel : ∀ v : V, first.testBit v.val = true → v ∈ frame) x hx)

theorem agree {p : Perm V} (g : p ∈ group) {s : ℕ} (l : s < 2^100) (h : holds p s) (x : V) :
    rows x &&& s = rows (p x) &&& s := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and]
  by_cases d : i < 100
  · cases hi : s.testBit i with
    | false => simp
    | true =>
      have e := (preserves _).mp g x ⟨i,d⟩
      rw [h ⟨i,d⟩ hi] at e
      simp only [Bool.and_true]
      exact e
  rw [Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (by decide)
    (le_of_not_gt d)))]
  simp

def succeeds (s t : ℕ) := ∀ x : V, t.testBit x.val = true → s.testBit x.val = false →
    ∀ y : V, rows x &&& s = rows y &&& s → x = y

instance (s t : ℕ) : Decidable (succeeds s t) := by unfold succeeds; infer_instance

theorem lift {p : Perm V} (g : p ∈ group) {s t : ℕ} (l : s < 2^100) (r : succeeds s t)
    (h : holds p s) : holds p t := by
  intro x hx
  cases b : s.testBit x.val
  · exact (r _ hx b (p x) (agree g l h x)).symm
  exact h x b

set_option maxHeartbeats 8000000 in
theorem signatures :
    succeeds first second ∧ succeeds second third ∧
      ∀ x y : V, third.testBit x.val = false → rows x &&& third = rows y &&& third → x = y := by
  decide +kernel

theorem determined {p : Perm V} (h : p ∈ anchors group frame) : p = 1 := by
  have g : p ∈ group := h.1
  have a := lift g (by decide : first < 2^100) signatures.1 (initial h)
  have b := lift g (by decide : second < 2^100) signatures.2.1 a
  ext x : 1
  cases e : third.testBit x.val
  · exact (signatures.2.2 _ (p x) e (agree g (by decide) b x)).symm
  exact b x e

theorem trivial : Nat.card (anchors group frame) = 1 := by
  rw [show anchors group frame = ⊥ from eq_bot_iff.mpr (fun _ h => Subgroup.mem_bot.mpr (determined h))]
  simp

end HigmanSims

end
end Xu
