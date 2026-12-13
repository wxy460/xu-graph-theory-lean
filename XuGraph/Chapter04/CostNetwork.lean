import XuGraph.Chapter04.RouteSigns
import XuGraph.Chapter04.AdmissibleCosts

namespace Xu
open Finset
variable {V E : Type*}

structure CostNetwork (V E : Type*) where
  net : CapacityNetwork V E
  price : E → ℝ

namespace CostNetwork
open CapacityNetwork
variable (C : CostNetwork V E) {x y : V} {f : E → ℝ}

abbrev walk (x y : V) := C.net.graph.paired.DirectedWalk x y

def available (f : E → ℝ) (a : E × Bool) := 0 < C.net.residual f a

noncomputable def rate (a : E × Bool) := if a.2 then - C.price a.1 else C.price a.1

noncomputable def charge (p : C.walk x y) := p.pathWeight C.rate

def AugmentingCycle (f : E → ℝ) (p : C.walk x x) :=
  0 < p.length ∧ C.net.OpenRoute f p

def Profitable (f : E → ℝ) :=
  ∃ x, ∃ p : C.walk x x, C.AugmentingCycle f p ∧ C.charge p < 0

def Negative (f : E → ℝ) := C.net.graph.paired.NegativeCycle (C.available f) C.rate

def Prices (f : E → ℝ) (π : V → ℝ) :=
  C.net.graph.paired.FeasiblePotential (C.available f) C.rate π

theorem usable (p : C.walk x y) :
    C.net.graph.paired.Allowed (C.available f) p ↔
    ∀ a ∈ p.edges, if a.2 then 0 < f a.1 else f a.1 < C.net.weight a.1 := by
  simp only [DGraph.Allowed,available,CapacityNetwork.residual]
  congr! 2
  split <;> simp

theorem potential_iff [Fintype E] : (∃ π, C.Prices f π) ↔ ¬C.Negative f := by
  refine ⟨fun ⟨_,h⟩ => C.net.graph.paired.potential_excludes _ _ h,fun h => ?_⟩
  exact C.net.graph.paired.potential_of_conservative _ _
    (C.net.graph.paired.conservative_of_no_negative _ _ h)

open scoped Classical in
noncomputable def auxiliary [Fintype E] (f : E → ℝ) :=
  C.net.graph.paired.onEdges (univ.filter (C.available f))

variable [DecidableEq E]

theorem nonempty {p : C.walk x x} (h : 0 < p.length) : p.edges.toFinset.Nonempty := by
  obtain ⟨i,a⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos h)
  exact ⟨i,List.mem_toFinset.mpr a⟩

noncomputable def room (f : E → ℝ) (p : C.walk x x) (h : 0 < p.length) : ℝ :=
  p.edges.toFinset.inf' (C.nonempty h) (C.net.residual f)

theorem room_lower {p : C.walk x x} (a : 0 < p.length) (i : E × Bool) (t : i ∈ p.edges) :
    C.room f p a ≤ C.net.residual f i :=
  inf'_le _ (List.mem_toFinset.mpr t)

theorem room_attained {p : C.walk x x} (a : 0 < p.length) :
    ∃ i ∈ p.edges, C.net.residual f i = C.room f p a := by
  have e := exists_mem_eq_inf' (C.nonempty a) (C.net.residual f)
  obtain ⟨i,b,v⟩ := e
  exact ⟨i,List.mem_toFinset.mp b,v.symm⟩

theorem room_nonneg (h : C.net.Bounded f) {p : C.walk x x} (a : 0 < p.length) :
    0 ≤ C.room f p a := by
  obtain ⟨i,_,u⟩ := C.room_attained (f := f) a
  rw [← u]
  exact C.net.residual_nonneg h i

theorem augmenting_iff {p : C.walk x x} (a : 0 < p.length) (t : C.net.graph.SignedPath p) :
    C.AugmentingCycle f p ↔ 0 < C.room f p a := by
  obtain ⟨i,b,u⟩ := C.room_attained (f := f) a
  exact ⟨fun g => u ▸ g.2.2 i b,fun z => ⟨a,t,fun j m => z.trans_le (C.room_lower a j m)⟩⟩

noncomputable def revise (f : E → ℝ) (p : C.walk x y) (s : ℝ) :=
  adjust f p.edges.toFinset s

theorem directions (f : E → ℝ) (p : C.walk x y) (s : ℝ) (a : E) :
    C.revise f p s a = f a + (if (a,false) ∈ p.edges then s else 0) -
      (if (a,true) ∈ p.edges then s else 0) := by simp [revise,adjust]

variable [Fintype E]

noncomputable def cost (f : E → ℝ) := ∑ i, f i * C.price i

theorem charge_formula (p : C.walk x y) (t : p.Trail) :
    C.charge p = (∑ i, if (i,false) ∈ p.edges then C.price i else 0) -
      ∑ i, if (i,true) ∈ p.edges then C.price i else 0 := by
  have z : (∑ i, if i ∈ p.edges then C.rate i else 0) = C.charge p := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ p.edges) = p.edges.toFinset by ext;simp]
    exact List.sum_toFinset _ t
  rw [← z,Fintype.sum_prod_type,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [rate]
  split_ifs <;> ring

theorem charge_revision (p : C.walk x y) (t : p.Trail) (s : ℝ) :
    C.cost (C.revise f p s) - C.cost f = s * C.charge p := by
  rw [cost,cost,C.charge_formula p t,mul_sub,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [C.directions]
  split_ifs <;> ring

variable [DecidableEq V]

def Cheapest (f : E → ℝ) :=
  C.net.Flow f ∧ ∀ g, C.net.Flow g → C.net.value g = C.net.value f → C.cost f ≤ C.cost g

def Optimal (f : E → ℝ) := C.net.Maximum f ∧ C.Cheapest f

omit [DecidableEq E] in
theorem optimal_exists [Fintype V] : ∃ g, C.Optimal g := by
  obtain ⟨f,h⟩ := C.net.maximum_exists
  have d : Continuous C.cost :=
    by unfold cost; apply continuous_finset_sum;intro i _;fun_prop
  have k : IsCompact {g | C.net.Flow g ∧ C.net.value g = C.net.value f} :=
    C.net.compact.inter_right (isClosed_eq C.net.continuous_value continuous_const)
  obtain ⟨g,⟨a,b⟩,t⟩ := k.exists_isMinOn ⟨f,h.1,rfl⟩ d.continuousOn
  exact ⟨g,⟨a,fun u i => (h.2 u i).trans b.ge⟩,a,fun u i l => t ⟨i,l.trans b⟩⟩

theorem preserve (h : C.net.Flow f) {p : C.walk x x} (a : C.AugmentingCycle f p)
    {s : ℝ} (lo : 0 ≤ s) (hi : s ≤ C.room f p a.1) :
    C.net.Flow (C.revise f p s) ∧ C.net.value (C.revise f p s) = C.net.value f := by
  have t : p.Trail := List.Nodup.of_map _ a.2.1.1
  have k (v : V) : C.net.net (C.revise f p s) v = C.net.net f v := by
    rw [revise,C.net.net_walk f p t]
    simp
  refine ⟨⟨C.net.bounded_adjust h.1 lo (fun i m =>
    hi.trans (C.room_lower a.1 i (List.mem_toFinset.mp m))),?_⟩,k _⟩
  exact fun v l u => (k v).trans (h.2 v l u)

theorem no_profit (h : C.Cheapest f) : ¬C.Profitable f := by
  rintro ⟨x,p,a,b⟩
  have r := (C.augmenting_iff a.1 a.2.1).mp a
  obtain ⟨u,v⟩ := C.preserve h.1 a r.le le_rfl
  have eq := C.charge_revision (f := f) p (List.Nodup.of_map _ a.2.1.1) (C.room f p a.1)
  exact (sub_nonneg.mpr (h.2 _ u v)).not_gt (eq.symm ▸ mul_neg_of_pos_of_neg r b)

end CostNetwork
end Xu
