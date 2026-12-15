import XuGraph.Chapter06.LongSides

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}

open Finset
variable [Fintype V] [Fintype E]

def AtMostTriangle (G : UGraph V E) (x y : V) :=
  ∀ v w, G.Adj x v → G.Adj y v → G.Adj x w → G.Adj y w → v = w

theorem count_marks (M : V → Finset V) (edges : ∀ x, M x ⊆ G.near x)
    (oriented : ∀ x y, y ∈ M x → x ∉ M y)
    (f : E → ℕ) (b : ∀ x y e, y ∈ M x → G.ends e = s(x,y) → 1 ≤ f e) :
    ∑ x, (M x).card ≤ ∑ e, f e := by
  let I := Σ x : V, {y // y ∈ M x}
  have link (i : I) : ∃ e, G.ends e = s(i.1,i.2.val) :=
    mem_near.mp (edges _ i.2.property)
  choose pick h using link
  have inj : Function.Injective pick := by
    rintro ⟨x,⟨y,y'⟩⟩ ⟨v,⟨w,w'⟩⟩ t
    have eq : s(x,y) = s(v,w) :=
      (h _).symm.trans ((congrArg G.ends t).trans (h _))
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact (oriented _ _ y' w').elim
  have le : ∑ _i : I, 1 ≤ ∑ i : I, f (pick i) := by
    apply sum_le_sum
    exact fun i _ => b _ _ _ i.2.property (h i)
  rw [← sum_image inj.injOn] at le
  have v := le.trans (sum_le_univ_sum_of_nonneg (f := f) fun _ => Nat.zero_le _)
  simpa [I,Fintype.card_sigma] using v

theorem Planar.mark_bound (p : G.Planar) (s : G.Simple) (n : 2 ≤ G.busy.card)
    (M : V → Finset V) (edges : ∀ x, M x ⊆ G.near x)
    (oriented : ∀ x y, y ∈ M x → x ∉ M y)
    (tri : ∀ x y, y ∈ M x → G.AtMostTriangle x y) :
    4*G.size + ∑ x, (M x).card < 12*G.busy.card := by
  obtain ⟨R⟩ := p
  by_cases h : 3 ≤ R.faceCount
  · have b := count_marks M edges oriented R.longSides
      (fun x y _ m q => R.longSides_pos h s q (tri x y m))
    exact lt_of_le_of_lt (Nat.add_le_add_left b _) (R.longSides_budget n s)
  have d := count_marks M edges oriented (fun _ => 1) (fun _ _ _ _ _ => le_rfl)
  rw [sum_const,card_univ,smul_eq_mul,mul_one] at d
  change _ ≤ G.size at d
  have z := G.order_busy
  have u := R.euler_components
  omega

theorem Planar.no_marks [DecidableEq V] (p : G.Planar) (s : G.Simple) (n : 2 ≤ G.busy.card)
    (M : V → Finset V) (edges : ∀ x, M x ⊆ G.near x)
    (oriented : ∀ x y, y ∈ M x → x ∉ M y)
    (tri : ∀ x y, y ∈ M x → G.AtMostTriangle x y) (f : V → V → ℕ)
    (ok : ∀ x ∈ G.busy, 360 + ∑ y ∈ G.near x, f x y ≤
      60 * G.degree x + 30 * (M x).card + ∑ y ∈ G.near x, f y x) : False := by
  have a (x : V) : (if x ∈ G.busy then 360 else 0) + ∑ y ∈ G.near x, f x y ≤
      60 * G.degree x + 30 * (M x).card + ∑ y ∈ G.near x, f y x := by
    by_cases q : x ∈ G.busy
    · rw [if_pos q]
      exact ok x q
    have e : G.near x = ∅ := eq_empty_of_forall_notMem fun y t =>
      q (mem_busy.mpr ⟨y,mem_near.mp t⟩)
    simp [e,q]
  have z := sum_le_sum (s := univ) fun x _ => a x
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,G.handshaking,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,G.reverse_sum f] at z
  have b := p.mark_bound s n M edges oriented tri
  omega

end Xu.UGraph
