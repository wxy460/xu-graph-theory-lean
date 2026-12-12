import XuGraph.Chapter01.PrimitiveMatrices
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

namespace Xu.Matrices

variable {V : Type*}

def binaryMatrix (f : V → V → Bool) : Matrix V V ℝ :=
  Matrix.of fun x y => if f x y then 1 else 0

theorem binaryMatrix_binary (f : V → V → Bool) : Binary (binaryMatrix f) := by
  intro x y
  simp only [binaryMatrix,Matrix.of_apply]
  split <;> simp

theorem encode (f : V → V → Bool) (x y : V) :
    0 < binaryMatrix f x y ↔ f x y = true := by
  cases e : f x y <;> simp [binaryMatrix,e]

variable [Nonempty V]

abbrev diagram (f : V → V → Bool) := associated (binaryMatrix f)

theorem diagram_arc (f : V → V → Bool) (x y : V) :
    (diagram f).Arc x y ↔ f x y = true :=
  (associated_matches _ _ _).symm.trans (encode f x y)

theorem diagram_tournament (f : V → V → Bool)
    (asymm : ∀ x y, f x y = true → f y x ≠ true)
    (total : ∀ x y, x ≠ y → f x y = true ∨ f y x = true) :
    (diagram f).Tournament := by
  have arc (a : {p : V × V // 0 < binaryMatrix f p.1 p.2}) :=
    (encode f _ _).mp a.property
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a e
    change a.val.1 = a.val.2 at e
    exact asymm _ _ (arc a) (by simpa only [e] using arc a)
  · intro a b e
    change s(a.val.1,a.val.2) = s(b.val.1,b.val.2) at e
    rcases Sym2.eq_iff.mp e with ⟨l,r⟩|⟨l,r⟩
    · exact Subtype.ext (Prod.ext l r)
    exact (asymm _ _ (arc a) (by rw [l,r];exact arc b)).elim
  · intro x y ne
    rw [DGraph.underlying_adj,DGraph.Adj,diagram_arc,diagram_arc]
    exact total _ _ ne

variable [Fintype V] [DecidableEq V]

theorem binary_primitive (f : V → V → Bool) :
    Primitive (binaryMatrix f) ↔ (diagram f).Primitive :=
  primitive_iff _ (binary_nonnegative _ (binaryMatrix_binary f)) (associated_matches _)

theorem binary_exponent (f : V → V → Bool) :
    exponent (binaryMatrix f) = (diagram f).exponent :=
  exponent_eq _ (binary_nonnegative _ (binaryMatrix_binary f)) (associated_matches _)

omit [Nonempty V] in
theorem pattern_count : Fintype.card (V → V → Bool) = 2 ^ (Fintype.card V ^ 2) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,pow_two (Fintype.card V),pow_mul]

def exponentSet (V : Type*) [Fintype V] [DecidableEq V] :=
  {k | ∃ A : Matrix V V ℝ, Primitive A ∧ exponent A = k}

theorem finite_exponents : (exponentSet V).Finite := by
  refine (Set.finite_range fun f : V → V → Bool => exponent (binaryMatrix f)).subset ?_
  rintro k ⟨A,h,rfl⟩
  let f := fun x y => decide (A x y ≠ 0)
  have e : ∀ x y, A x y = 0 ↔ binaryMatrix f x y = 0 := by
    intro x y
    by_cases b : A x y = 0 <;> simp [binaryMatrix,f,b]
  exact ⟨f,(pattern A h.1 (binary_nonnegative _ (binaryMatrix_binary f)) e).2.symm⟩

end Xu.Matrices
