import XuGraph.Chapter07.CliqueExtensionFields
import XuGraph.Chapter07.CliqueTransitive
import XuGraph.Chapter07.CliqueSmallFields

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

def supported (q : ℕ) : Bool := decide (q.primeFactors.card = 1)

theorem supported_iff [NeZero n] (P : Choice n) :
    supported (n+1) = true ↔ HasModel (graph P (clique (Fin n))).Adj := by
  rw [iff_power,isPrimePow_iff_card_primeFactors_eq_one,supported,decide_eq_true_eq]

def orders := (List.range 11).map (· + 2)

def actions : List (ℕ × List (List (List ℕ))) :=
  [(2,fq2.list),(3,fq3.list),(4,fq4.list),(5,fq5.list),(7,fq7.list),
    (8,fq8.list),(9,fq9.list),(11,fq11.list)]

theorem covered : orders.filter supported = actions.map Prod.fst := by decide +kernel

theorem not_covered : orders.filter (!supported ·) = [6,10,12] := by decide +kernel

def reindex (x y i : ℕ) :=
  if i = x then y else if i = y then x else i

theorem one_swap {q : ℕ} (x y i : Fin q) :
    reindex x.val y.val i.val = (Equiv.swap x y i).val := by
  by_cases e : i = x
  · subst i
    simp [reindex]
  by_cases a : i = y
  · subst i
    simp [reindex,e,← Fin.ext_iff]
  simp [reindex,← Fin.ext_iff,e,a,Equiv.swap_apply_of_ne_of_ne]

def swapTwo (q x y u v : ℕ) :=
  (List.range q).map fun i => reindex (reindex x u y) v (reindex x u i)

theorem lookup_swap {q : ℕ} (p t : Dart (Fin q)) (i : Fin q) :
    (swapTwo q p.base.val p.tip.val t.base.val t.tip.val)[i.val]? = some (send p t i).val := by
  simp [swapTwo,i.isLt,one_swap,send]
  congr!

end Double

end Replacement

end
end Xu
