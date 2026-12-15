import XuGraph.Chapter06.KocholPair
import XuGraph.Chapter06.KocholIndex

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}

theorem even_ports (u v : ℕ) (a : u + v = 4) (b : (u : T) - v = 0) : u = 2 ∧ v = 2 := by
  have l : u ≤ 4 := by omega
  have r : v ≤ 4 := by omega
  interval_cases u <;> interval_cases v <;> first | omega | (exfalso; revert b; decide)

theorem list_ports {f : V → ℕ} (t : ∑ v ∈ S, f v = 2) :
    ∃ a b : S, ∀ A ⊆ S, ∑ v ∈ A, f v = bit A a.val + bit A b.val := by
  have pos (g : V → ℕ) (w : 0 < ∑ y ∈ S, g y) : ∃ y ∈ S, 0 < g y := by
    by_contra! j
    exact w.ne' (sum_eq_zero fun i m => Nat.eq_zero_of_le_zero (j i m))
  obtain ⟨a,i,e⟩ := pos f (by omega)
  have u := sum_down e S
  rw [bit_in i] at u
  obtain ⟨b,j,w⟩ := pos (down f a) (by omega)
  have k := sum_down w S
  rw [bit_in j] at k
  refine ⟨⟨a,i⟩,⟨b,j⟩,fun A m => ?_⟩
  have r : ∑ y ∈ A, down (down f a) b y ≤ ∑ y ∈ S, down (down f a) b y :=
    sum_le_sum_of_subset m
  have := sum_down w A
  have := sum_down e A
  change _ = bit A a + bit A b
  omega

theorem Obstruction.five_ports (h : Obstruction P) (t : P.total P.nodes = 4) :
    ∃ B : Ports P.nodes, (∀ A : Finset P.nodes, P.total (lower A) ≤ B.count A) ∧
      ∀ v : P.nodes, B.aim v + project (P.off {v.val}) = 0 := by
  rw [total_sums] at t
  have w := h.balance
  rw [off_sums,map_sub,map_natCast,map_natCast] at w
  obtain ⟨p,r⟩ := even_ports _ _ t w
  obtain ⟨a,b,i⟩ := list_ports p
  obtain ⟨m,c,j⟩ := list_ports r
  refine ⟨⟨m,a,b,c,c⟩,fun A => ?_,fun v => ?_⟩
  · rw [total_sums,i _ (down_sub A),j _ (down_sub A)]
    have w₁ (v : P.nodes) : bit (lower A) v.val = bit A v := by
      by_cases f : v ∈ A <;> simp [bit,f]
    simp only [Ports.count,w₁]
    omega
  have l := singleton_subset_iff.mpr v.property
  rw [off_sums,i _ l,j _ l,map_sub,map_natCast,map_natCast]
  simp only [Ports.aim,Nat.cast_add,bit,mem_singleton,Subtype.val_inj]
  have e : (3:T) = 0 := by decide
  linear_combination -(↑(if c = v then 1 else 0 : ℕ) : T) * e

theorem Obstruction.no_margins (h : Obstruction P) (c : Full 5)
    (D : DGraph P.nodes E) [Fintype E] (f : edges D univ = P.edges)
    (t : P.total P.nodes = 0) : False := by
  haveI : Nontrivial P.nodes := by
    obtain ⟨x,m,y,n,e⟩ := one_lt_card.mp h.many
    exact ⟨⟨⟨x,m⟩,⟨y,n⟩,fun q => e (congrArg Subtype.val q)⟩⟩
  have z (A : Finset V) (i : A ⊆ P.nodes) : P.total A = 0 := by
    have u : P.total A ≤ P.total P.nodes := sum_le_sum_of_subset i
    omega
  have a : D.underlying.KEdgeConnected 5 := by
    rw [cut_iff]
    intro A u v
    have e := h.dense (down_piece u v)
    rw [degree,z _ (down_sub A),add_zero,← f,down_width] at e
    exact e
  obtain ⟨p,e,n⟩ := c _ a
  apply h.bad
  refine from_labels f rfl ?_ n
  intro v
  have u := z _ (singleton_subset_iff.mpr v.property)
  rw [total_one] at u
  simp [e,(by omega : P.plus v.val = 0),(by omega : P.minus v.val = 0)]

theorem solve (c : Full 5) (r : Ready P) : Solved P := by
  by_contra k
  obtain ⟨Q,h⟩ := smallest r k
  obtain ⟨m,D,f⟩ := index (card_pos.mp (by have := h.many;omega)) h.ends
  rcases h.top with t|t
  · exact h.no_margins c D f t
  obtain ⟨B,b,e⟩ := h.five_ports t
  have g : Thick D B := by
    intro A a
    by_cases w : A = univ
    · subst A
      simp [Ports.count]
    have p := h.dense (down_piece a w)
    rw [degree,← f,down_width] at p
    exact p.trans (Nat.add_le_add_left (b A) _)
  obtain ⟨p,n,l⟩ := extension c g
  exact h.bad (from_labels f rfl (by rw [l];exact e) n)

end Kochol

end
end Xu
