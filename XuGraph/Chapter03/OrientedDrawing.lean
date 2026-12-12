import XuGraph.Chapter03.SimpleArcs

namespace Xu.UGraph.Representation
open Set unitInterval
open scoped Classical
noncomputable section
variable {V E X : Type*} [TopologicalSpace X] {G : UGraph V E}
  (R : G.Representation X) {e : E} {a b : V}

def direction (e : E) (a : V) (t : I) := if R.first e = a then t else unitInterval.symm t

def directed (e : E) (a b : V) (h : s(a,b) = G.ends e) :
    Path (R.point a) (R.point b) :=
  let k := Sym2.eq_iff.mp (h.trans (R.endpoints e).symm)
  if n : R.first e = a then
    (R.curve e).cast (congrArg R.point n.symm)
      (congrArg R.point (k.elim And.right (fun t => (t.2.trans n).trans t.1)))
  else
    let j := k.resolve_left (fun t => n t.1.symm)
    (R.curve e).symm.cast (congrArg R.point j.1) (congrArg R.point j.2)

theorem directed_apply (h : s(a,b) = G.ends e) (t : I) :
    R.directed e a b h t = R.curve e (R.direction e a t) := by
  unfold directed direction
  dsimp only
  split <;> rfl

theorem directed_mem (h : s(a,b) = G.ends e) (t : I) :
    R.directed e a b h t ∈ R.carrier := by
  rw [R.directed_apply]
  exact R.edge_mem _ _

theorem direction_inj (e : E) (a : V) : Function.Injective (R.direction e a) := by
  intro t u m
  by_cases h : R.first e = a <;> simpa [direction,h] using m

theorem direction_inside (e : E) (a : V) {t : I} (h : t ∈ Ioo (0 : I) 1) :
    R.direction e a t ∈ Ioo (0 : I) 1 := by
  unfold direction
  split
  · exact h
  exact ⟨symm_one ▸ strictAnti_symm h.2,symm_zero ▸ strictAnti_symm h.1⟩

theorem directed_avoids (h : s(a,b) = G.ends e) (t : I) (m : t ∈ Ioo (0 : I) 1)
    (v : V) : R.directed e a b h t ≠ R.point v := by
  rw [R.directed_apply]
  exact R.avoids e _ (R.direction_inside e a m) v

theorem directed_unique (f l : E → V) (p : ∀ i, s(f i,l i) = G.ends i)
    (e : E) (t : I) (j : t ∈ Ioo (0 : I) 1) (d : E) (u : I)
    (h : R.directed e _ _ (p e) t = R.directed d _ _ (p d) u) : e = d ∧ t = u := by
  rw [R.directed_apply,R.directed_apply] at h
  obtain ⟨rfl,k⟩ := R.unique e _ (R.direction_inside _ _ j) d _ h
  exact ⟨rfl,R.direction_inj _ _ k⟩

def oriented (f l : E → V) (p : ∀ i, s(f i,l i) = G.ends i) : G.Representation X where
  point := R.point
  first := f
  last := l
  endpoints := p
  curve e := R.directed e _ _ (p e)
  avoids e := R.directed_avoids (p e)
  unique := R.directed_unique f l p

theorem oriented_sub (f l : E → V) (p : ∀ i, s(f i,l i) = G.ends i) :
    (R.oriented f l p).carrier ⊆ R.carrier := by
  rintro z (v|w)
  · exact .inl v
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp w
  exact R.directed_mem (p e) t

end
end Xu.UGraph.Representation
