import XuGraph.Chapter04.BipartiteCuts

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] {k : ℕ}

theorem SymmetricCut.partner {c : Set V → ℕ} (h : SymmetricCut c)
    (w : V → ℤ) (sum : ∑ v, w v = 0) (low : ∀ S : Set V, c S < k → ∑ v ∈ S.toFinset, w v = 0)
    (x : V) (pos : 0 < w x) : ∃ y, w y < 0 ∧ ∀ S : Set V, x ∈ S → y ∉ S → k ≤ c S := by
  by_contra! no
  let F := pieces c x k
  let a (v : V) := ∑ S ∈ F, if v ∈ S then w v else 0
  have zero : ∑ v, a v = 0 := by
    unfold a
    rw [sum_comm]
    apply sum_eq_zero
    intro S i
    rw [← sum_filter,show univ.filter (fun v => v ∈ S) = S.toFinset from by ext; simp]
    exact low S (maximal_mem.mp i).1.1
  have off (v : V) (m : ¬∃ S ∈ F, v ∈ S) : a v = 0 :=
    sum_eq_zero fun S i => if_neg fun j => m ⟨S,i,j⟩
  have le (v : V) : a v ≤ w v := by
    by_cases m : ∃ S ∈ F, v ∈ S
    · obtain ⟨S,i,j⟩ := m
      unfold a
      rw [sum_eq_single_of_mem S i,if_pos j]
      exact fun T t d => if_neg (fun b => Set.disjoint_left.mp (h.apart t i d) b j)
    rw [off v m]
    by_contra! u
    obtain ⟨S,i,j,l⟩ := no v u
    exact m (covered (S := Sᶜ) (c := c) (x := x) (y := v) j (fun b => b i) (by rw [h.compl];exact l))
  have atx : a x = 0 := off x (by rintro ⟨S,i,j⟩;exact misses i j)
  have t := sum_lt_sum (s := univ) (fun v _ => le v) ⟨x,mem_univ _,atx ▸ pos⟩
  omega

namespace UGraph
variable (G : UGraph V E) [Fintype E] [DecidableEq V] {p : V → Bool}

theorem regular_partner (h : G.Bipartition p) (r : G.Regular k) (x : V) :
    ∃ y, p x ≠ p y ∧ Chain.eta G.step x y = k := by
  have cap {y} (d : p x ≠ p y) : Chain.eta G.step x y ≤ k := by
    have m := G.eta_degree (G.part_loopless h) (show x ≠ y from fun a => d (congrArg _ a))
    simpa [r x,r y] using m
  by_cases a : k = 0
  · obtain ⟨y,t⟩ := h.1 (!(p x))
    have d : p x ≠ p y := by rw [t];cases p x <;> decide
    exact ⟨y,d,(cap d).antisymm (by omega)⟩
  have z := G.small_part h r (p x) (S := Set.univ) (by rw [G.universal_cut];omega)
  simp only [Set.toFinset_univ] at z
  obtain ⟨y,t,u⟩ := G.cut_symmetric.partner _ z (fun S => G.small_part h r (p x) (S := S))
    x (by simp [signAt])
  have d : p x ≠ p y := fun b => by simp [signAt,b] at t
  exact ⟨y,d,(cap d).antisymm ((G.eta_iff (fun e : x = y => d (congrArg _ e)) k).mpr u)⟩

end UGraph
end Xu
