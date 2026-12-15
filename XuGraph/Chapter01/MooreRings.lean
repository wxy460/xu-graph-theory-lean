import XuGraph.Chapter01.MoorePathCount

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

namespace Pentagon

abbrev Direction := F × Bool

def index (d : Direction) (i : F) : F := if d.2 then d.1+i else d.1-i

def turn (p : Pentagon G) (d : Direction) : Pentagon G where
  atV i := p.atV (index d i)
  step i := p.join ((by decide : ∀ d i, Rim (index d i) (index d (i+1))) d i)

theorem turn_inj (p : Pentagon G) (r : Local G) : Function.Injective p.turn := by
  intro a b eq
  have h (i : F) : index a i = index b i :=
    p.inj r (congrArg (fun t : Pentagon G => t.atV i) eq)
  exact (by decide : ∀ a b, index a 0 = index b 0 → index a 1 = index b 1 → a = b)
    a b (h 0) (h 1)

theorem cycle_order (g : F → F) (h : ∀ i, Rim (g i) (g (i+1))) :
    ∃ a : Direction, ∀ i, index a i = g i := by
  have check : ∀ a b c d e : F, Rim a b → Rim b c → Rim c d → Rim d e → Rim e a →
      ∃ z : Direction, index z 0 = a ∧ index z 1 = b ∧ index z 2 = c ∧
        index z 3 = d ∧ index z 4 = e := by decide +kernel
  obtain ⟨z,a,b,c,d,e⟩ := check _ _ _ _ _ (h 0) (h 1) (h 2) (h 3) (h 4)
  refine ⟨z,fun i => ?_⟩
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

def support (p : Pentagon G) : Finset V := univ.image p.atV

theorem same_support (p q : Pentagon G) (r : Local G) :
    q.support = p.support ↔ ∃ a, p.turn a = q := by
  constructor
  · intro e
    have ord (i : F) : ∃ j, p.atV j = q.atV i := by
      have m : q.atV i ∈ p.support := e ▸ (mem_image_of_mem _ (mem_univ i) : q.atV i ∈ q.support)
      simpa [support] using m
    choose g h using ord
    have step (i : F) : Rim (g i) (g (i+1)) := by
      rw [← p.induced r,h,h]
      exact q.step _
    obtain ⟨a,b⟩ := cycle_order g step
    exact ⟨a,same (fun i => (congrArg p.atV (b i)).trans (h i))⟩
  rintro ⟨a,rfl⟩
  ext x
  simp only [support,mem_image,mem_univ,true_and,turn]
  refine ⟨fun ⟨i,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,u⟩ := (by decide : ∀ a i, ∃ j, index a j = i) a i
  exact ⟨j,congrArg _ u⟩

end Pentagon

variable [Fintype V]

def rings (G : UGraph V E) : Finset (Finset V) :=
  univ.filter fun S => ∃ p : Pentagon G, p.support = S

theorem mem_rings {S : Finset V} : S ∈ rings G ↔ ∃ p : Pentagon G, p.support = S := by
  simp [rings]

theorem ring_count (r : Rules G d) : #(rings G)*10 = (d^2+1)*d*(d-1)^2 := by
  letI : Fintype (Pentagon G) :=
    Fintype.ofEquiv (Run G) (Equiv.ofBijective _ (part_bijective r.toLocal)).symm
  have p : Set.MapsTo (fun a : Pentagon G => a.support) (↑(univ : Finset (Pentagon G)))
      (↑(rings G) : Set (Finset V)) :=
    by
      intro a _
      change a.support ∈ rings G
      exact mem_rings.mpr ⟨a,rfl⟩
  have over (D : Finset V) (m : D ∈ rings G) :
      #(univ.filter (fun q : Pentagon G => q.support = D)) = 10 := by
    obtain ⟨a,rfl⟩ := mem_rings.mp m
    have e : univ.filter (fun q => q.support = a.support) = univ.image a.turn := by
      ext q
      simp only [mem_filter,mem_univ,true_and,mem_image,a.same_support q r.toLocal]
    rw [e,card_image_of_injective _ (a.turn_inj r.toLocal)]
    decide
  have h := card_eq_sum_card_fiberwise p
  rw [card_univ,← Nat.card_eq_fintype_card,rooted_count r,
    sum_congr rfl over,sum_const,smul_eq_mul] at h
  exact h.symm

theorem counts [Fintype E] [DecidableEq V] (h : G.Moore d 2) :
    (d=2 → #(rings G) = 1) ∧ (d=3 → #(rings G) = 12) ∧ (d=7 → #(rings G) = 1260) := by
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;>
    have t := ring_count (rules h (by decide)) <;> norm_num at t <;> omega

end MooreUnique

end
end Xu
