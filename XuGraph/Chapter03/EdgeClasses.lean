import XuGraph.Chapter03.EdgeLifts
import XuGraph.Chapter01.Connectivity

namespace Xu
open Set Finset PlaneLog
noncomputable section

theorem common_multiple {A : Type*} (s : Finset A) (q : A → ℚ) :
    ∃ (n : ℤ) (c : A → ℤ), n ≠ 0 ∧ ∀ i ∈ s, (c i : ℚ) = (n : ℚ) * q i := by
  classical
  let d i := (q i).den
  let m := ∏ i ∈ s, d i
  have p : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).den_ne_zero)
  have item (i : A) : ∃ a : ℤ, i ∈ s → (a : ℚ) = (m : ℚ) * q i := by
    by_cases h : i ∈ s
    · obtain ⟨t,e⟩ := dvd_prod_of_mem d h
      refine ⟨(t : ℤ) * (q i).num,fun _ => ?_⟩
      have x : m = d i * t := e
      rw [x,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (d i : ℚ),mul_assoc]
      exact congrArg ((t : ℚ) * ·) (Rat.den_mul_eq_num (q i)).symm
    exact ⟨0,fun a => (h a).elim⟩
  choose c hc using item
  exact ⟨m,c,by exact_mod_cast p,fun i a => by rw [Int.cast_natCast,hc _ a]⟩

namespace UGraph.Representation

variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def gradient : (V → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun f e := f (R.first e) - f (R.last e)
  map_add' f g := by ext; simp only [Pi.add_apply]; ring
  map_smul' r f := by ext; simp [mul_sub]

theorem zero_gradient (f : V → ℚ) : f ∈ R.gradient.ker ↔
    ∀ x y, G.related.r x y → f x = f y := by
  rw [LinearMap.mem_ker,funext_iff]
  change (∀ e, f (R.first e) - f (R.last e) = 0) ↔ _
  simp only [sub_eq_zero]
  constructor
  · intro h x y p
    change Relation.ReflTransGen G.Adj x y at p
    induction p with
    | refl => rfl
    | @tail a b _ t ih =>
      obtain ⟨i,e⟩ := t
      apply ih.trans
      rcases Sym2.eq_iff.mp ((R.endpoints i).trans e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h i
      exact (h i).symm
  exact fun h e => h _ _ (Relation.ReflTransGen.single (r := G.Adj) ⟨e,(R.endpoints e).symm⟩)

def componentPotentials : (Quotient G.related → ℚ) ≃ₗ[ℚ] R.gradient.ker where
  toFun f := ⟨fun x => f (Quotient.mk G.related x),
    (R.zero_gradient _).mpr (fun _ _ e => congrArg f (Quotient.sound e))⟩
  invFun g := Quotient.lift g.val (fun _ _ e => (R.zero_gradient _).mp g.property _ _ e)
  left_inv f := by funext q;exact Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev EdgeClasses := (E → ℚ) ⧸ R.gradient.range

theorem class_dimension [Fintype V] [Fintype E] :
    Module.finrank ℚ R.EdgeClasses + G.order = G.size + G.components := by
  classical
  letI := Fintype.ofFinite (Quotient G.related)
  have c := R.componentPotentials.finrank_eq
  have a := R.gradient.finrank_range_add_finrank_ker
  have b := R.gradient.range.finrank_quotient_add_finrank
  rw [Module.finrank_pi] at c a b
  rw [order,size,components,Nat.card_eq_fintype_card,c,← a,← b,add_assoc]

def edgeClass (a : E → ℤ) : R.EdgeClasses := R.gradient.range.mkQ (fun e => (a e : ℚ))

theorem class_zero (a : E → ℤ) :
    R.edgeClass a = 0 ↔ ∃ p : V → ℚ, ∀ e, p (R.first e) - p (R.last e) = (a e : ℚ) := by
  rw [edgeClass,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  simp only [funext_iff,gradient,LinearMap.coe_mk,AddHom.coe_mk]

theorem class_sub (a b : E → ℤ) : R.edgeClass (a-b) = R.edgeClass a - R.edgeClass b := by
  unfold edgeClass
  rw [← map_sub]
  congr 1
  ext
  simp

theorem class_add (a b : E → ℤ) : R.edgeClass (a+b) = R.edgeClass a + R.edgeClass b := by
  unfold edgeClass
  rw [← map_add]
  congr 1
  ext
  simp

theorem class_weighted {A : Type*} (s : Finset A) (m : A → ℤ) (a : A → E → ℤ) :
    R.edgeClass (∑ i ∈ s, fun e => m i * a i e) = ∑ i ∈ s, (m i : ℚ) • R.edgeClass (a i) := by
  unfold edgeClass
  simp_rw [← map_smul,← map_sum]
  congr 1
  ext
  simp [sum_apply]

variable {R} {f : ℂ → ℂ} {a : E → ℤ}

theorem LogLift.class_vanish (h : R.LogLift f a) (k : HasLog R.carrier f) : R.edgeClass a = 0 := by
  obtain ⟨u,p⟩ := h.exact_of_log k
  exact (R.class_zero _).mpr ⟨fun i => (u i : ℚ),fun i => by simp [p]⟩

theorem LogLift.power_log [Finite V] [Finite E] (h : R.LogLift f a) (k : R.edgeClass a = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ HasLog R.carrier (fun z => f z ^ n) := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨u,p⟩ := (R.class_zero _).mp k
  obtain ⟨n,w,nz,e⟩ := common_multiple univ u
  have eq : (fun i => n * a i) = (fun i => w (R.first i) - w (R.last i)) := by
    funext i
    have d : (n : ℚ) * a i = (w (R.first i) : ℚ) - w (R.last i) := by
      rw [e _ (mem_univ _),e _ (mem_univ _),← mul_sub,p]
    exact_mod_cast d
  have v := (h.zpow n).div (R.lift_one w)
  simp only [eq,sub_self,div_one] at v
  exact ⟨n,nz,v.to_log⟩

end UGraph.Representation
end
end Xu
