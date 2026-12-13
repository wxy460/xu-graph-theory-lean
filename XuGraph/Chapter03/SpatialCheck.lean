import XuGraph.Chapter03.GoldenCheck

namespace Xu.Space.Golden
open UGraph
variable {V E F : Type*} [DecidableEq V] [DecidableEq E] (G : UGraph V E)
  (a : F → Rim V E) (X : V → Point) (U : E → Point) (N : F → Point) (r A B : Number)

abbrev test :=
  less (0,0) r ∧ less r A ∧ less r B ∧
  (∀ v, ip (X v) (X v) = A) ∧ (∀ e, ip (U e) (U e) = r) ∧ (∀ f, ip (N f) (N f) = B) ∧
  (∀ e v, v ∈ G.ends e → ip (X v) (U e) = r) ∧
  (∀ f, ∀ e ∈ (a f).edges, ip (U e) (N f) = r) ∧
  (∀ v f, (if ∃ e ∈ (a f).edges, v ∈ G.ends e then decide (ip (X v) (N f) = r)
    else decide (less (ip (X v) (N f)) r)) = true) ∧
  (∀ x y, X x = X y → x = y) ∧ (∀ x y, U x = U y → x = y) ∧ (∀ x y, N x = N y → x = y)

theorem realize [Fintype V] [Fintype E] (R : G.PlaneGraph)
    (faces : ∃ t : F ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (a u).edges) ∧
      ∀ u, R.faceDegree (t u) = (a u).route.length)
    (ok : test G a X U N r A B) :
    ∃ s : Model G R.dual, s.X = scale r ∘ X ∧ s.U = scale r ∘ U ∧
      ∃ t : F ≃ R.Face, (∀ u e, e ∈ R.boundary (t u) ↔ e ∈ (a u).edges) ∧
        ∀ u, s.N (t u) = scale r (N u) := by
  obtain ⟨t,m,_⟩ := faces
  obtain ⟨p,d,l,x,u,n,a1,a2,a3,i,j,k⟩ := ok
  have h : 0 < read r := by simpa [read] using read_less p
  have e1 : 1 < read A / read r := (one_lt_div h).mpr (read_less d)
  have e2 : 1 < read B / read r := (one_lt_div h).mpr (read_less l)
  refine ⟨⟨scale r ∘ X,scale r ∘ U,scale r ∘ N ∘ t.symm,read A / read r,read B / read r,
    e1,e2,?_,?_,?_,?_,?_,?_,(scale_inj h).comp i,(scale_inj h).comp j,
      (scale_inj h).comp ((show Function.Injective N from k).comp t.symm.injective)⟩,
    rfl,rfl,t,m,fun y => congrArg (scale r ∘ N) (t.symm_apply_apply y)⟩
  · intro v;rw [Function.comp_apply,scale_ip h,x]
  · intro e;rw [Function.comp_apply,scale_ip h,u,div_self h.ne']
  · intro f;simp only [Function.comp_apply,scale_ip h,n]
  · intro e v a
    simp only [Function.comp_apply,scale_ip h,a1 e v a,div_self h.ne']
  · intro e f b
    obtain ⟨z,rfl⟩ := t.surjective f
    simp only [Function.comp_apply,t.symm_apply_apply,scale_ip h,
      a2 z e ((m z e).mp ((R.dual_inc e _).mp b)),div_self h.ne']
  intro v f
  obtain ⟨z,rfl⟩ := t.surjective f
  have eq : On G R.dual v (t z) ↔ ∃ e ∈ (a z).edges, v ∈ G.ends e := by
    simp only [On,R.dual_inc,m]
    exact exists_congr fun _ => and_comm
  rw [eq]
  simp only [Function.comp_apply,t.symm_apply_apply,scale_ip h]
  specialize a3 v z
  split at a3
  next b => simp [b,of_decide_eq_true a3,h.ne']
  next b =>
    have q := (div_lt_one h).mpr (read_less (of_decide_eq_true a3))
    exact ⟨q.le,iff_of_false q.ne b⟩

end Xu.Space.Golden
