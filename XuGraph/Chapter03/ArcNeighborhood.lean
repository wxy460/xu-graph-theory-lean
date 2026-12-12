import XuGraph.Chapter03.PreserveFaces

namespace Xu
open Set unitInterval PlaneLog
open Complex (exp log)
noncomputable section

theorem PlaneLog.arc_neighborhood {p : I → ℂ} (k : Continuous p) (d : Function.Injective p)
    {a : ℂ} (n : a ∉ range p) :
    ∃ O : Set ℂ, IsOpen O ∧ range p ⊆ O ∧ HasLog O (puncture a) := by
  have m (t) : puncture a (p t) ≠ 0 := puncture_ne (mem_range_self _) n
  obtain ⟨g,c,_,v⟩ := path_log ((puncture_continuous a).comp k) m (Complex.exp_log (m 0))
  let f := g ∘ Function.invFun p
  have e (t) : f (p t) = g t := congrArg g (Function.leftInverse_invFun d t)
  have h : ContinuousOn f (range p) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have u := k.rangeFactorization
    rw [(u.isClosedMap.isQuotientMap u Set.rangeFactorization_surjective).continuous_iff]
    exact c.congr fun t => (e t).symm
  obtain ⟨G,C,J⟩ := PlaneLog.extend (isCompact_range k).isClosed h
  let q (z) := puncture a z / exp (G z)
  have b : Continuous q := (puncture_continuous a).div (Complex.continuous_exp.comp C)
    (fun _ => Complex.exp_ne_zero _)
  let O := {z | ‖q z - 1‖ < 1}
  have o : IsOpen O := isOpen_lt ((b.sub continuous_const).norm) continuous_const
  have j : range p ⊆ O := by
    rintro _ ⟨t,rfl⟩
    have l : exp (G (p t)) = puncture a (p t) := by rw [J (mem_range_self _),e];exact v _
    simp [O,q,l,div_self (m t)]
  have w : HasLog O (fun z => exp (G z)) := ⟨G,C.continuousOn,fun _ _ => rfl⟩
  exact ⟨O,o,j,((near_one b.continuousOn (fun _ r => r)).mul w).congr
    (fun _ _ => div_mul_cancel₀ _ (Complex.exp_ne_zero _))⟩

theorem PlaneLog.HasLog.smaller {S T : Set ℂ} {f : ℂ → ℂ}
    (l : HasLog T f) (s : S ⊆ T) : HasLog S f :=
  let ⟨a,b,c⟩ := l
  ⟨a,b.mono s,fun z h => c z (s h)⟩

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

theorem log_transfer (T : G.PlaneGraph) (k : T.point = R.point) {f : ℂ → ℂ}
    (l : HasLog T.carrier f)
    (h : ∀ e, HasLog (range (R.curve e) ∪ range (T.curve e)) f) : HasLog R.carrier f := by
  obtain ⟨g,c,a⟩ := l
  choose L b w using h
  let p (v : V) := g (R.point v)
  let q (e : E) (t : I) := L e (R.curve e t) - L e (R.point (R.first e)) + p (R.first e)
  have v (x : V) : exp (p x) = f (R.point x) := by unfold p;rw [← k];exact a _ (T.vertex_mem x)
  have j (e) : Continuous (q e) :=
    (((b e).comp_continuous (R.curve e).continuous
      (fun t => .inl (mem_range_self t))).sub continuous_const).add continuous_const
  have u (e t) : exp (q e t) = f (R.curve e t) := by
    unfold q
    rw [Complex.exp_add,Complex.exp_sub,v,w e _ (.inl (mem_range_self _)),
      ← v, w e _ (.inl (R.curve e).source_mem_range),← v,div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  apply LogLift.to_log
  refine ⟨p,q,v,j,u,by intro e;simp [q],?_⟩
  intro e
  let r := T.directed e _ _ (R.endpoints e)
  have t (i : I) : r i ∈ range (T.curve e) := by
    dsimp only [r]
    rw [T.directed_apply]
    exact mem_range_self _
  have eq := change_of_log (f := L e ∘ r) (g := g ∘ r)
    ((b e).comp_continuous r.continuous (fun i => .inr (t i)))
    (c.comp_continuous r.continuous (T.directed_mem (R.endpoints e)))
    (fun i => (w e _ (.inr (t i))).trans (a _ (T.directed_mem (R.endpoints e) i)).symm) 0 1
  simp only [Function.comp_apply,r.source,r.target,k] at eq
  simp only [q,p,Path.target,eq,sub_add_cancel,Pi.zero_apply,Int.cast_zero,zero_mul,add_zero]

end UGraph.Representation
end
end Xu
