import XuGraph.Chapter06.StarOrder
import XuGraph.Chapter06.TotalComplete

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable {I : Type*} [Fintype V] {s : G.ComplementStars I} {f₀ : I}

namespace ComplementStars

namespace Ordered
variable (d : s.Ordered f₀)

theorem twice_cancel {n : ℕ} (o : Odd n) {a b : ZMod n} (h : a + a = b + b) : a = b := by
  obtain ⟨t,rfl⟩ := o
  exact (RoundRobin.half a).symm.trans (by rw [h,RoundRobin.half])

noncomputable def tone (x y : V) : ZMod (G.order-1) :=
  if x = s.leaf f₀ then d.index y + d.index y
  else if y = s.leaf f₀ then d.index x + d.index x
  else d.index x + d.index y

theorem tone_symm (x y : V) : d.tone x y = d.tone y x := by
  unfold tone
  by_cases a : x = s.leaf f₀ <;> by_cases b : y = s.leaf f₀ <;> simp [a,b,add_comm]

theorem tone_cancel (o : Odd (G.order-1)) (a : x ≠ y) (b : x ≠ z)
    (h : d.tone x y = d.tone x z) : y = z := by
  by_cases n : x = s.leaf f₀
  · subst x
    rw [tone,tone,if_pos rfl,if_pos rfl] at h
    exact d.cancel a.symm b.symm (twice_cancel o h)
  rw [tone,tone,if_neg n,if_neg n] at h
  split_ifs at h with j t t
  · exact j.trans t.symm
  · exact (b (d.cancel n t (add_left_cancel h))).elim
  · exact (a (d.cancel n j (add_left_cancel h).symm)).elim
  exact d.cancel j t (add_left_cancel h)

noncomputable def ink (i : I) : Option (ZMod (G.order-1)) := if i = f₀ then none else some (d.shade i)

theorem ink_injective : Function.Injective d.ink := by
  intro i j a
  unfold ink at a
  by_cases p : i = f₀ <;> by_cases q : j = f₀ <;> simp [p,q] at a
  · exact p.trans q.symm
  exact d.unique p q a

theorem ink_distinct (o : Odd (G.order-1)) (l : G.Loopless) {i : I}
    (t : x = s.leaf i ∨ x = s.center i) (a : G.Adj x y) :
    some (d.tone x y) ≠ d.ink i := by
  unfold ink
  split
  · simp
  rename_i h
  have z : d.shade i = d.tone (s.leaf i) (s.center i) := by
    rw [tone,if_neg (s.distinct.ne h),if_neg (s.disjoint _ _).symm]
    rfl
  rw [z]
  intro r
  have n := l.ne a
  have e := Option.some.inj r
  rcases t with rfl|rfl
  · exact s.missing i ((d.tone_cancel o n (s.disjoint i i) e) ▸ a)
  rw [d.tone_symm (s.leaf i)] at e
  exact s.missing i ((d.tone_cancel o n (s.disjoint i i).symm e) ▸ G.adj_symm a)

noncomputable def edge (e : E) : ZMod (G.order-1) := Sym2.lift ⟨d.tone,d.tone_symm⟩ (G.ends e)

theorem edge_at (a : G.ends e = s(x,y)) : d.edge e = d.tone x y := by
  rw [edge,a]
  rfl

include d in
theorem total (simple : G.Simple) (o : Odd (G.order-1)) : G.TotalColorable G.order := by
  have pos : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  letI : NeZero (G.order-1) := ⟨by obtain ⟨i,h⟩ := o; omega⟩
  let u : Option (ZMod (G.order-1)) ≃ Fin G.order := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_option,ZMod.card];omega)
  choose pick t using s.cover
  have l : G.Loopless := simple.1
  refine ⟨fun x => u (d.ink (pick x)),fun e => u (some (d.edge e)),?_,?_,?_⟩
  · intro x y b eq
    have i := d.ink_injective (u.injective eq)
    have a := t x
    rw [i] at a
    rcases a with a|a <;> rcases t y with r|r <;> rw [r,a] at b
    · exact l.ne b rfl
    · exact s.missing _ b
    · exact s.missing _ (G.adj_symm b)
    exact l.ne b rfl
  · rintro e f ⟨n,x,g,h⟩ q
    obtain ⟨y,a⟩ := Sym2.mem_iff_exists.mp g
    obtain ⟨z,b⟩ := Sym2.mem_iff_exists.mp h
    have w := Option.some.inj (u.injective q)
    rw [d.edge_at a,d.edge_at b] at w
    have p := d.tone_cancel o (l.ne ⟨_,a⟩) (l.ne ⟨_,b⟩) w
    exact n (simple.2 (by rw [a,b,p]))
  intro e x b q
  obtain ⟨y,a⟩ := Sym2.mem_iff_exists.mp b
  have w := u.injective q
  rw [d.edge_at a] at w
  exact d.ink_distinct o l (t x) ⟨e,a⟩ w

end Ordered
end ComplementStars

variable [Fintype E] [DecidableEq V]

theorem Simple.total_no_full (s : G.Simple) (h : G.maxDegree + 2 ≤ G.order) :
    G.chiTotal ≤ G.order := by
  rcases Nat.even_or_odd G.order with e|o
  · obtain ⟨S,⟨t⟩⟩ := complement_stars (no_full_degree s h)
    obtain ⟨i⟩ := t.nonempty
    obtain ⟨w⟩ := t.ordered i
    obtain ⟨k,r⟩ := e
    exact (w.total s ⟨k-1,by omega⟩).bound
  exact s.odd_total_order o

theorem Simple.dense_total (s : G.Simple) (h : G.order-2 ≤ G.maxDegree) :
    G.chiTotal ≤ G.maxDegree + 2 := by
  by_cases t : G.maxDegree + 2 ≤ G.order
  · exact (s.total_no_full t).trans (by omega)
  exact s.total_order.trans (by omega)

end Xu.UGraph
