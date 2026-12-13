import XuGraph.Chapter07.CirculantConnectivity

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Circulant

def mates (x : Fin 8) : Finset (Fin 8) := {x,x+4}

def opposite (x : Fin 8) : Finset (Fin 8) := {x+1,x+3,x+5,x+7}

def relatives (x y : Fin 8) := decide (y-x ∈ steps jumps)

theorem eight_arc (x y : Fin 8) : eight.symmetric.Arc x y ↔ relatives x y = true := by
  rw [eight.paired_arc,graph_arcs no_zero,arc,relatives,decide_eq_true_eq]

theorem mates_size (x : Fin 8) : (mates x).card = 2 ∧ (opposite x).card = 4 := by
  revert x
  decide +kernel

theorem mates_fringe (x : Fin 8) : eight.symmetric.fringe (mates x) = opposite x := by
  ext y
  rw [DGraph.mem_fringe,mates]
  simp only [eight_arc,mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left]
  revert x y
  decide +kernel

theorem mates_internal (x : Fin 8) :
    eight.symmetric.outBlock (mates x) x = 1 ∧
    ∀ y ∈ opposite x, eight.symmetric.inBlock (mates x) y = 2 := by
  have e : eight.symmetric.Arc = fun i j => relatives i j = true :=
    funext fun _ => funext fun _ => propext (eight_arc _ _)
  unfold DGraph.outBlock DGraph.inBlock
  simp only [e]
  revert x
  decide +kernel

theorem mates_sides (x : Fin 8) : eight.symmetric.KSides (mates x) (mates (x+2)) := by
  have h := figure715
  have c := h.2.2.2.2.2.1
  refine ⟨⟨card_pos.mp (by rw [(mates_size _).1];decide),
    card_pos.mp (by rw [(mates_size _).1];decide),?_,?_⟩,eight.symmetric_strong.mpr h.2.1,?_⟩
  · revert x;decide +kernel
  · intro i a j b k
    have f : ∀ u i, i ∈ mates u → ∀ j ∈ mates (u+2), relatives i j = false := by decide +kernel
    exact Bool.false_ne_true ((f x i a j b).symm.trans ((eight_arc _ _).mp k))
  rw [(mates_size _).1,(mates_size _).1,eight.symmetric_vertex,c]
  decide

theorem mates_number : eight.atomicNumber = 2 := by
  have h := figure715
  have f : eight.symmetric.Fragment (mates 0) := .inl ⟨_,mates_sides 0⟩
  have u := f.bound
  rw [(mates_size _).1] at u
  obtain ⟨A,a⟩ := f.has_atom
  have l := UGraph.KAtom.degree_upper (G := eight) a h.1
  rw [h.2.2.2.2.2.1,h.2.2.2.2.2.2.2] at l
  exact le_antisymm u (by omega)

theorem mates_atom (x : Fin 8) : eight.KAtom (mates x) :=
  ⟨.inl ⟨_,mates_sides x⟩,(mates_size _).1.trans mates_number.symm⟩

theorem mates_all (A : Finset (Fin 8)) :
    eight.KAtom A ↔ ∃ x : Fin 8, A = mates x := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨x,i⟩ := h.1.nonempty
    exact ⟨x,by
      by_contra d
      exact disjoint_left.mp (h.disjoint (mates_atom x) d) i (mem_insert_self _ _)⟩
  rintro ⟨x,rfl⟩
  exact mates_atom x

theorem separators715 (S : Finset (Fin 8)) : eight.KSeparator S ↔
    S = {1,3,5,7} ∨ S = {0,2,4,6} := by
  rw [UGraph.atom_separator]
  have g (x) := (mates_sides x).separator
  simp_rw [mates_fringe] at g
  constructor
  · intro k
    obtain ⟨A,B,h,u⟩ := k.sides
    have i := h.size
    have a := h.left_bound
    have b := h.right_bound
    have c := figure715.2.2.2.2.2.1
    rw [eight.symmetric_vertex,c,show eight.symmetric.order = 8 by decide] at i
    have j : eight.symmetric.atomicNumber = 2 := mates_number
    have l : eight.KAtom A := ⟨.inl ⟨_,h⟩,by omega⟩
    obtain ⟨x,rfl⟩ := (mates_all A).mp l
    have w : S = opposite x := by
      have m := h.pair
      rw [mates_fringe] at m
      ext y
      have t := iff_of_eq (congrArg (fun t : Finset (Fin 8) => y ∈ t) (u.symm.trans m))
      simpa only [mem_compl,not_iff_not] using t
    rw [w]
    exact (by decide +kernel : ∀ v, opposite v = {1,3,5,7} ∨ opposite v = {0,2,4,6}) x
  rintro (rfl|rfl)
  · exact g 0
  rw [show ({0,2,4,6} : Finset (Fin 8)) = opposite 1 by decide +kernel]
  exact g 1

end Circulant

end
end Xu
