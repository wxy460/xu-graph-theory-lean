import XuGraph.Chapter03.Gluing
import XuGraph.Chapter03.Separation
import XuGraph.Chapter03.Punctures

namespace Xu.UGraph.Representation
open Set unitInterval PlaneLog
open Complex (exp log)
noncomputable section

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def LogLift (f : ℂ → ℂ) (a : E → ℤ) :=
  ∃ (p : V → ℂ) (q : E → I → ℂ),
    (∀ v, exp (p v) = f (R.point v)) ∧ (∀ e, Continuous (q e)) ∧
    (∀ e t, exp (q e t) = f (R.curve e t)) ∧ (∀ e, q e 0 = p (R.first e)) ∧
    ∀ e, q e 1 = p (R.last e) + (a e : ℂ) * period

theorem lift_exists {f : ℂ → ℂ} (c : ContinuousOn f R.carrier) (n : ∀ x ∈ R.carrier, f x ≠ 0) :
    ∃ a, R.LogLift f a := by
  let p := fun v => log (f (R.point v))
  have hp : ∀ v, exp (p v) = f (R.point v) := fun v => Complex.exp_log (n _ (R.vertex_mem v))
  have all (e : E) := path_log (f := fun t => f (R.curve e t))
    (c.comp_continuous (R.curve e).continuous (R.edge_mem e))
    (fun t => n _ (R.edge_mem e t)) (a := p (R.first e))
    (by simp only [hp,Path.source])
  choose q hq h0 lift using all
  have close (e : E) : exp (q e 1) = exp (p (R.last e)) := by simp only [lift,hp,Path.target]
  choose a ea using fun e => same_exp (close e)
  exact ⟨a,p,q,hp,hq,lift,h0,ea⟩

theorem lift_puncture {x : ℂ} (h : x ∉ R.carrier) : ∃ a, R.LogLift (puncture x) a :=
  R.lift_exists (puncture_continuous x).continuousOn (fun _ m => puncture_ne m h)

def charge {x : ℂ} (h : x ∉ R.carrier) := (R.lift_puncture h).choose

theorem charge_lift {x : ℂ} (h : x ∉ R.carrier) :
    R.LogLift (puncture x) (R.charge h) := (R.lift_puncture h).choose_spec

theorem lift_one (u : V → ℤ) :
    R.LogLift (fun _ => 1) (fun e => u (R.first e) - u (R.last e)) := by
  let p := fun v => (u v : ℂ) * period
  refine ⟨p,fun e _ => p (R.first e),fun _ => exp_period _,fun _ => continuous_const,
    fun _ _ => exp_period _,fun _ => rfl,fun e => ?_⟩
  simp only [p,Int.cast_sub]
  ring

theorem lift_zero {f : ℂ → ℂ} (l : HasLog R.carrier f) : R.LogLift f 0 := by
  obtain ⟨p,c,h⟩ := l
  refine ⟨p ∘ R.point,fun e t => p (R.curve e t),fun v => h _ (R.vertex_mem v),
    fun e => c.comp_continuous (R.curve e).continuous (R.edge_mem _),
    fun e t => h _ (R.edge_mem e t),?_,?_⟩ <;> simp

variable {R} {f g : ℂ → ℂ} {a b : E → ℤ}

namespace LogLift

theorem mul (h : R.LogLift f a) (k : R.LogLift g b) :
    R.LogLift (fun z => f z * g z) (a+b) := by
  obtain ⟨p,q,m,c,v,s,t⟩ := h
  obtain ⟨r,u,n,d,w,l,o⟩ := k
  refine ⟨fun x => p x + r x,fun e x => q e x + u e x,
    fun x => by rw [Complex.exp_add,m,n],fun e => (c e).add (d e),
    fun e x => by rw [Complex.exp_add,v,w],fun e => by simp only [s,l],fun e => ?_⟩
  simp only [t,o,Pi.add_apply,Int.cast_add]
  ring

theorem div (h : R.LogLift f a) (k : R.LogLift g b) :
    R.LogLift (fun z => f z / g z) (a-b) := by
  obtain ⟨p,q,m,c,v,s,t⟩ := h
  obtain ⟨r,u,n,d,w,l,o⟩ := k
  refine ⟨fun x => p x - r x,fun e x => q e x - u e x,
    fun x => by rw [Complex.exp_sub,m,n],fun e => (c e).sub (d e),
    fun e x => by rw [Complex.exp_sub,v,w],fun e => by simp only [s,l],fun e => ?_⟩
  simp only [t,o,Pi.sub_apply,Int.cast_sub]
  ring

theorem zpow (h : R.LogLift f a) (k : ℤ) :
    R.LogLift (fun z => f z ^ k) (fun e => k * a e) := by
  obtain ⟨p,q,m,c,v,s,t⟩ := h
  refine ⟨fun x => k * p x,fun e x => k * q e x,
    fun x => by rw [Complex.exp_int_mul,m],fun e => continuous_const.mul (c e),
    fun e x => by rw [Complex.exp_int_mul,v],fun e => by simp only [s],fun e => ?_⟩
  simp only [t,Int.cast_mul]
  ring

theorem product {A : Type*} (s : Finset A) {F : A → ℂ → ℂ} {v : A → E → ℤ}
    (h : ∀ i, R.LogLift (F i) (v i)) : R.LogLift (fun z => ∏ i ∈ s, F i z) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    exact R.lift_zero (constant one_ne_zero)
  | @insert x s hx ih =>
    simp only [Finset.prod_insert hx,Finset.sum_insert hx]
    exact (h x).mul ih

theorem to_log [Finite V] [Finite E] (h : R.LogLift f 0) : HasLog R.carrier f := by
  obtain ⟨p,q,m,c,v,s,t⟩ := h
  simp only [Pi.zero_apply,Int.cast_zero,zero_mul,add_zero] at t
  obtain ⟨g,cg,gv,ge⟩ := R.glue p q c s t
  refine ⟨g,cg,?_⟩
  rintro z (⟨x,rfl⟩|w)
  · rw [gv,m]
  obtain ⟨e,i,rfl⟩ := mem_iUnion.mp w
  rw [ge,v]

theorem exact_of_log (h : R.LogLift f a) (k : HasLog R.carrier f) :
    ∃ u : V → ℤ, ∀ e, a e = u (R.first e) - u (R.last e) := by
  obtain ⟨p,q,m,c,v,s,t⟩ := h
  obtain ⟨g,cg,w⟩ := k
  choose u h using fun x => same_exp ((m x).trans (w _ (R.vertex_mem x)).symm)
  refine ⟨u,fun e => ?_⟩
  have eq := change_of_log (g := fun i => g (R.curve e i)) (c e)
    (cg.comp_continuous (R.curve e).continuous (R.edge_mem _))
    (fun i => (v e i).trans (w _ (R.edge_mem e i)).symm) 0 1
  rw [s,t,h,h,(R.curve e).source,(R.curve e).target] at eq
  have z : (a e : ℂ) = (u (R.first e) : ℂ) - u (R.last e) := by
    apply mul_right_cancel₀ period_ne
    linear_combination eq
  exact_mod_cast z

end LogLift

end
end Xu.UGraph.Representation
