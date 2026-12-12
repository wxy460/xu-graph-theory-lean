import XuGraph.Chapter03.Surfaces

namespace Xu.UGraph.Representation
open Set unitInterval Topology
variable {V E X Y : Type*} {G : UGraph V E} [TopologicalSpace X] [TopologicalSpace Y]
  (R : G.Representation X)

theorem split_time (t : I) : t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : I) 1 := by
  by_cases a : t = 0
  · exact .inl a
  by_cases b : t = 1
  · exact .inr (.inl b)
  exact .inr (.inr ⟨lt_of_le_of_ne bot_le (Ne.symm a),lt_of_le_of_ne le_top b⟩)

omit [TopologicalSpace Y] in
theorem trace_compatible (p : V → Y) (q : E → I → Y)
    (a : ∀ e, q e 0 = p (R.first e)) (b : ∀ e, q e 1 = p (R.last e))
    {v : V} {e : E} {t : I} (h : R.curve e t = R.point v) : q e t = p v := by
  rcases split_time t with rfl|rfl|j
  · rw [(R.curve e).source] at h
    rw [a,R.point.injective h]
  · rw [(R.curve e).target] at h
    rw [b,R.point.injective h]
  exact (R.avoids _ _ j _ h).elim

def evaluation : V ⊕ E × I → X := Sum.elim R.point fun p => R.curve p.1 p.2

theorem evaluation_mem (i : V ⊕ E × I) : R.evaluation i ∈ R.carrier := by
  rcases i with v|⟨e,t⟩
  · exact R.vertex_mem _
  exact R.edge_mem _ _

theorem surj {x : X} (h : x ∈ R.carrier) : ∃ i, R.evaluation i = x := by
  rcases h with ⟨v,rfl⟩|h
  · exact ⟨.inl v,rfl⟩
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
  exact ⟨.inr (e,t),rfl⟩

theorem glue [Finite V] [Finite E] [T2Space X] [Nonempty Y]
    (p : V → Y) (q : E → I → Y) (c : ∀ e, Continuous (q e))
    (a : ∀ e, q e 0 = p (R.first e)) (b : ∀ e, q e 1 = p (R.last e)) :
    ∃ f : X → Y, ContinuousOn f R.carrier ∧ (∀ v, f (R.point v) = p v) ∧
      ∀ e t, f (R.curve e t) = q e t := by
  classical
  letI : TopologicalSpace V := ⊥
  letI : TopologicalSpace E := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  letI : DiscreteTopology E := ⟨rfl⟩
  let π : V ⊕ E × I → R.carrier := fun i => ⟨_,R.evaluation_mem i⟩
  have cont : Continuous π := Continuous.subtype_mk (continuous_sum_dom.mpr
    ⟨continuous_of_discreteTopology,continuous_prod_of_discrete_left.mpr fun e =>
      (R.curve e).continuous⟩) _
  have onto : Function.Surjective π := by
    intro z
    obtain ⟨i,t⟩ := R.surj z.property
    exact ⟨i,Subtype.ext t⟩
  let u : V ⊕ E × I → Y := Sum.elim p fun i => q i.1 i.2
  have d : Continuous u := continuous_sum_dom.mpr
    ⟨continuous_of_discreteTopology,continuous_prod_of_discrete_left.mpr c⟩
  have agree : ∀ i j, R.evaluation i = R.evaluation j → u i = u j := by
    rintro (v|⟨e,t⟩) (w|⟨f,s⟩) h
    · exact congrArg p (R.point.injective h)
    · exact (R.trace_compatible p q a b h.symm).symm
    · exact R.trace_compatible p q a b h
    change R.curve e t = R.curve f s at h
    change q e t = q f s
    rcases split_time t with rfl|rfl|l
    · rw [(R.curve e).source] at h
      exact (a e).trans (R.trace_compatible p q a b h.symm).symm
    · rw [(R.curve e).target] at h
      exact (b e).trans (R.trace_compatible p q a b h.symm).symm
    obtain ⟨rfl,rfl⟩ := R.unique e t l _ _ h
    rfl
  let F (x : X) := if h : x ∈ R.carrier then u (R.surj h).choose else Classical.arbitrary Y
  have eq (i) : F (R.evaluation i) = u i := by
    rw [show F (R.evaluation i) = _ from dif_pos (R.evaluation_mem i)]
    exact agree _ _ (R.surj (R.evaluation_mem i)).choose_spec
  refine ⟨F,continuousOn_iff_continuous_restrict.mpr ?_,fun v => eq (.inl v),
    fun e t => eq (.inr (e,t))⟩
  rw [(cont.isClosedMap.isQuotientMap cont onto).continuous_iff]
  exact d.congr (fun i => (eq i).symm)

end Xu.UGraph.Representation
