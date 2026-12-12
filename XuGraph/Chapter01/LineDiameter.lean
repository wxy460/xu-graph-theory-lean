import XuGraph.Chapter01.LineDistance

namespace Xu.DGraph
variable {V E W F : Type*} {D : DGraph V E} {H : DGraph W F}

def DirectedCycle (G : DGraph V E) :=
  G.Strong ∧ Function.Bijective G.tail ∧ Function.Bijective G.head

theorem iso_diameter (h : D.Isomorphic H) : D.diameter = H.diameter := by
  obtain ⟨p⟩ := h
  apply le_antisymm
  · apply Chain.map_diameter p.vertex.symm p.vertex.symm.surjective
    intro e x y eq
    apply D.arc_le
    apply (p.arc _ _).mpr
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ⟨e,eq⟩
  · apply Chain.map_diameter p.vertex p.vertex.surjective
    intro e x y eq
    exact H.arc_le ((p.arc _ _).mp ⟨e,eq⟩)

variable (D) [Nonempty E]

theorem cycle_line_iso (c : D.DirectedCycle) : D.Isomorphic D.line := by
  have inj : Function.Injective D.ends := fun _ _ eq => c.2.2.1 (congrArg Prod.snd eq)
  apply (iso_iff inj (show Function.Injective D.line.ends from Subtype.val_injective)).mpr
  let h := Equiv.ofBijective D.head c.2.2
  refine ⟨h.symm,fun x y => ?_⟩
  rw [D.line_arc]
  have h1 (x : V) : D.head (h.symm x) = x := h.apply_symm_apply x
  rw [h1]
  constructor
  · rintro ⟨a,ha⟩
    have eq : a = h.symm y := c.2.2.1 ((congrArg Prod.snd ha).trans (h1 y).symm)
    rw [← eq]
    exact (congrArg Prod.fst ha).symm
  · intro eq
    exact ⟨h.symm y,Prod.ext eq.symm (h1 y)⟩

theorem cycle_of_count [Fintype V] [Fintype E] (s : D.Strong) (eq : D.size = D.order) :
    D.DirectedCycle :=
  ⟨s,(Fintype.bijective_iff_surjective_and_card _).mpr ⟨(D.strong_ends s).1,eq⟩,
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨(D.strong_ends s).2,eq⟩⟩

theorem line_iso_iff [Fintype V] [Fintype E] (s : D.Strong) :
    D.Isomorphic D.line ↔ D.DirectedCycle := by
  refine ⟨fun ⟨p⟩ => D.cycle_of_count s (Fintype.card_congr p.vertex).symm,D.cycle_line_iso⟩

variable [Fintype V]

private theorem forced_return (s : D.Strong) (le : D.line.diameter ≤ D.diameter)
    {x y : V} (far : D.distance x y = D.diameter) {a b : E} (ha : D.head a = x)
    (hb : D.tail b = y) : a = b := by
  by_contra ne
  have ge : D.line.distance a b ≤ D.diameter := (Chain.distance_le_diameter _ a b).trans le
  rw [D.line_distance ne,ha,hb,far] at ge
  exact (not_lt.mpr ge) ((ENat.lt_add_one_iff (D.diameter_finite.mpr s)).mpr le_rfl)

private theorem propagate (s : D.Strong) (le : D.line.diameter ≤ D.diameter)
    {x y z : V} (far : D.distance x y = D.diameter) (a : D.Arc x z) :
    ∃ w, D.distance z w = D.diameter := by
  by_cases e : x = z
  · exact ⟨y,e ▸ far⟩
  obtain ⟨b,hb⟩ := (D.strong_ends s).1 y
  obtain ⟨p,hp⟩ := Chain.realized (Chain.of_reach (s z x))
  change (p.length : ℕ∞) = D.distance z x at hp
  obtain ⟨v,t,step,q,hq⟩ := p.drop_last (fun h => e (p.zero_endpoints h).symm)
  have tb := D.forced_return s le far (a := t) (congrArg Prod.snd step) hb
  have vy : v = y := (congrArg Prod.fst step).symm.trans ((congrArg D.tail tb).trans hb)
  subst v
  refine ⟨x,le_antisymm (Chain.distance_le_diameter _ _ _) ?_⟩
  rw [← far,← hp,hq,Nat.cast_add,Nat.cast_one,add_comm]
  exact (Chain.triangle _ x z y).trans (add_le_add (D.arc_le a) q.distance_le)

theorem cycle_of_line_le (s : D.Strong) (le : D.line.diameter ≤ D.diameter) :
    D.DirectedCycle := by
  obtain ⟨x,y,far⟩ := Chain.diametral (fun e a b => D.ends e = (a,b)) D.vertices
  have all (z : V) : ∃ w, D.distance z w = D.diameter := by
    have path := s x z
    induction path with
    | refl => exact ⟨y,far⟩
    | tail _ a ih => exact ih.elim (fun _ h => D.propagate s le h a)
  have inj : Function.Injective D.head := by
    intro a c eq
    obtain ⟨y,hy⟩ := all (D.head c)
    obtain ⟨b,hb⟩ := (D.strong_ends s).1 y
    exact (D.forced_return s le hy eq hb).trans (D.forced_return s le hy rfl hb).symm
  let e := Equiv.ofBijective _ (show Function.Bijective D.head from ⟨inj,(D.strong_ends s).2⟩)
  letI : Fintype E := Fintype.ofEquiv V e.symm
  exact D.cycle_of_count s (Fintype.card_congr e)

theorem line_diameter (s : D.Strong) :
    D.diameter ≤ D.line.diameter ∧ D.line.diameter ≤ D.diameter + 1 ∧
    (D.diameter = D.line.diameter ↔ D.DirectedCycle) :=
  ⟨D.line_lower s,D.line_upper,fun h => D.cycle_of_line_le s h.ge,
    fun h => iso_diameter (D.cycle_line_iso h)⟩

theorem line_increase (s : D.Strong) (nc : ¬D.DirectedCycle) :
    D.line.diameter = D.diameter + 1 := by
  refine le_antisymm D.line_upper (le_of_not_gt ?_)
  intro lt
  exact nc (D.cycle_of_line_le s ((ENat.lt_add_one_iff (D.diameter_finite.mpr s)).mp lt))

end Xu.DGraph
