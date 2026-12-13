import XuGraph.Chapter06.Kempe
import XuGraph.Chapter03.GridDrawing

namespace Xu.KempeAudit
open UGraph
variable {V E : Type*} [Nonempty V] [DecidableEq V]
  (A : E → V × V) (u : V) (c : V → Fin 4) (x y : V)

def member (v : V) := v ≠ u ∧ (c v = c x ∨ c v = c y)

instance (v : V) : Decidable (member u c x y v) := by unfold member;infer_instance

def reached : List E → List V
  | [] => [x]
  | e :: l => (A e).1 :: (A e).2 :: reached l

def accepts : List E → Bool
  | [] => decide (member u c x y x)
  | e :: l => accepts l &&
      decide (member u c x y (A e).1 ∧ member u c x y (A e).2) &&
      decide ((A e).1 ∈ reached A x l ∨ (A e).2 ∈ reached A x l)

abbrev Valid (l : List E) :=
  accepts A u c x y l = true ∧
  ∀ e, member u c x y (A e).1 → member u c x y (A e).2 →
    ((A e).1 ∈ reached A x l ↔ (A e).2 ∈ reached A x l)

theorem inside {l : List E} (h : accepts A u c x y l = true) {z : V}
    (m : z ∈ reached A x l) : z ∈ (Grid.graph A).island (twoColors u c (c x) (c y)) x := by
  induction l generalizing z with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact (Grid.graph A).island_self (show member u c z y z from of_decide_eq_true h)
  | cons e l ih =>
    simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
    have a : ∀ {r}, r ∈ reached A x l → r ∈ (Grid.graph A).island (twoColors u c (c x) (c y)) x :=
      fun m => ih h.1.1 m
    have b : (Grid.graph A).Adj (A e).1 (A e).2 := ⟨e,rfl⟩
    simp only [reached,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact h.2.elim a (fun j => island_step (a j) h.1.2.1 ((Grid.graph A).adj_symm b))
    · exact h.2.elim (fun j => island_step (a j) h.1.2.2 b) a
    exact a m

omit [Nonempty V] [DecidableEq V] in
theorem start (l : List E) : x ∈ reached A x l := by
  induction l <;> simp_all [reached]

theorem exact_component {l : List E} (h : Valid A u c x y l) (z : V) :
    z ∈ (Grid.graph A).island (twoColors u c (c x) (c y)) x ↔ z ∈ reached A x l := by
  refine ⟨fun k => k.2 (· ∈ reached A x l) ?_ (start A x l), inside A u c x y h.1⟩
  rintro a i b j ⟨e,t⟩
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.2 e i j
  exact (h.2 e j i).symm

def change (l : List E) (z : V) :=
  if z ∈ reached A x l then Equiv.swap (c x) (c y) (c z) else c z

theorem is_swap {l : List E} (h : Valid A u c x y l) :
    change A c x y l = (Grid.graph A).interchange u c x y := by
  classical
  funext z
  simp only [change,interchange,exact_component A u c x y h]

abbrev Partial :=
  ∀ e, (A e).1 ≠ u → (A e).2 ≠ u → c (A e).1 ≠ c (A e).2

omit [DecidableEq V] in
theorem partial_ok (p : Partial A u c) : (Grid.graph A).ProperOn {u}ᶜ c := by
  rintro a i b j ⟨e,t⟩
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p e i j
  exact (p e j i).symm

omit [DecidableEq V] in
theorem total_ok (p : ∀ e, c (A e).1 ≠ c (A e).2) : (Grid.graph A).Proper 4 c := by
  rintro a b ⟨e,t⟩
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p e
  exact (p e).symm

end Xu.KempeAudit
