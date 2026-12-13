import XuGraph.Chapter06.ComplementStars

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
variable {I : Type*} [Fintype V] {s : G.ComplementStars I} {f₀ : I}

namespace ComplementStars

structure Ordered (s : G.ComplementStars I) (f₀ : I) where
  pos : V ≃ Fin G.order
  earlier : ∀ i j, pos (s.center i) < pos (s.leaf j)
  last : ∀ v, v ≠ s.leaf f₀ → pos v < pos (s.leaf f₀)
  mono : ∀ i j, i ≠ f₀ → j ≠ f₀ → pos (s.leaf i) < pos (s.leaf j) →
    pos (s.center i) ≤ pos (s.center j)

theorem ordered (s : G.ComplementStars I) (f₀ : I) : Nonempty (s.Ordered f₀) := by
  let e : V ≃ Fin G.order := Fintype.equivFin V
  let key (v : V) : ℕ := if a : ∃ i, s.leaf i = v then
      if a.choose = f₀ then 2*G.order else G.order + (e (s.center a.choose)).val
    else (e v).val
  have leaf_key (i : I) : key (s.leaf i) =
      if i = f₀ then 2*G.order else G.order + (e (s.center i)).val := by
    have a : ∃ j, s.leaf j = s.leaf i := ⟨i,rfl⟩
    simp only [key,dif_pos a,s.distinct a.choose_spec]
  have center_key (i : I) : key (s.center i) = (e (s.center i)).val := by
    have n : ¬ ∃ j, s.leaf j = s.center i := fun ⟨j,h⟩ => s.disjoint j i h
    simp [key,n]
  let rank := fun i => key (e.symm i)
  let u := (Tuple.sort rank).trans e.symm
  let q := u.symm
  have step (x y : V) (b : q x ≤ q y) : key x ≤ key y := by
    have a : key (u (q x)) ≤ key (u (q y)) := Tuple.monotone_sort rank b
    simpa [q] using a
  have rise (x y : V) (a : key x < key y) : q x < q y := lt_of_not_ge fun r => a.not_ge (step _ _ r)
  have before (i j : I) : q (s.center i) < q (s.leaf j) := by
    apply rise
    rw [leaf_key,center_key]
    split <;> omega
  refine ⟨q,before,?_,?_⟩
  · intro v n
    obtain ⟨i,rfl|rfl⟩ := s.cover v
    · apply rise
      rw [leaf_key,leaf_key,if_pos rfl,if_neg (fun a : i = f₀ => n (congrArg s.leaf a))]
      omega
    exact before i f₀
  intro i j a b p
  have l := step _ _ p.le
  rw [leaf_key,leaf_key,if_neg a,if_neg b,Nat.add_le_add_iff_left] at l
  rcases l.eq_or_lt with h|h
  · rw [e.injective (Fin.ext h)]
  exact (rise _ _ (by rwa [center_key,center_key])).le

variable (d : s.Ordered f₀)

namespace Ordered

theorem inside {v : V} (h : v ≠ s.leaf f₀) : (d.pos v).val < G.order-1 := by
  have a := d.last v h
  omega

def index (v : V) : ZMod (G.order-1) := (d.pos v).val

theorem cancel {x y : V} (a : x ≠ s.leaf f₀) (b : y ≠ s.leaf f₀)
    (r : d.index x = d.index y) : x = y := by
  have u := congrArg ZMod.val r
  rw [index,index,ZMod.val_natCast_of_lt (d.inside a),ZMod.val_natCast_of_lt (d.inside b)] at u
  exact d.pos.injective (Fin.ext u)

def shade (i : I) := d.index (s.leaf i) + d.index (s.center i)

theorem different {i j : I} (a : i ≠ f₀) (b : j ≠ f₀) (h : d.pos (s.leaf i) < d.pos (s.leaf j)) :
    d.shade i ≠ d.shade j := by
  let total (r : I) := (d.pos (s.leaf r)).val + (d.pos (s.center r)).val
  have t := d.mono i j a b h
  have r := d.earlier j i
  have l := d.inside (s.distinct.ne b)
  have d₁ : total i < total j := by unfold total;omega
  have d₂ : total j - total i < G.order-1 := by unfold total; omega
  intro e
  have z : ((total j - total i : ℕ) : ZMod (G.order-1)) = 0 := by
    rw [Nat.cast_sub d₁.le,sub_eq_zero]
    simp only [total,Nat.cast_add]
    exact e.symm
  have w := congrArg ZMod.val z
  rw [ZMod.val_natCast_of_lt d₂,ZMod.val_zero] at w
  omega

theorem unique {i j : I} (a : i ≠ f₀) (b : j ≠ f₀) (t : d.shade i = d.shade j) : i = j := by
  rcases lt_trichotomy (d.pos (s.leaf i)) (d.pos (s.leaf j)) with h|h|h
  · exact (d.different a b h t).elim
  · exact s.distinct (d.pos.injective h)
  exact (d.different b a h t.symm).elim

end Ordered
end ComplementStars

end Xu.UGraph
