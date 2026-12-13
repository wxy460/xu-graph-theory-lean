import XuGraph.Chapter04.CubePaths

namespace Xu
open Finset
open scoped Classical

theorem UGraph.asGraph_distance {V : Type*} [Nonempty V] (H : SimpleGraph V) (x y : V) :
    Chain.distance (asGraph H).step x y = H.edist x y := by
  apply le_antisymm
  · apply le_iInf
    intro p
    have t : ∃ q : (asGraph H).Walk x y, q.length = p.length := by
      induction p with
      | nil => exact ⟨.nil _,rfl⟩
      | cons h p ih =>
        obtain ⟨q,e⟩ := ih
        obtain ⟨b,a⟩ := (asGraph_adj H _ _).mpr h
        exact ⟨.cons b a q,congrArg Nat.succ e⟩
    obtain ⟨q,r⟩ := t
    rw [← r]
    exact q.distance_le
  apply le_iInf
  intro p
  have t : ∃ q : H.Walk x y, q.length = p.length := by
    induction p with
    | nil => exact ⟨.nil,rfl⟩
    | cons b h p ih =>
      obtain ⟨q,e⟩ := ih
      exact ⟨.cons ((asGraph_adj H _ _).mp ⟨b,h⟩) q,congrArg Nat.succ e⟩
  obtain ⟨q,r⟩ := t
  rw [← r]
  exact q.edist_le

namespace CubeRoutes
variable {n d : ℕ} {x y : Word n} {e : Fin d ≃ ↥(changed x y)}
    {i j : Fin n} {p q : (graph n).Walk x y}

theorem Spec.different (a : Spec e i p) (b : Spec e j q) (h : i ≠ j) : p ≠ q := by
  rintro rfl
  have t := congrFun (Option.some.inj (a.next.symm.trans b.next)) i
  simp [flip,h] at t

theorem Spec.disjoint (a : Spec e i p) (b : Spec e j q) (h : i ≠ j) :
    p.InternallyDisjoint q := by
  intro z u v
  by_contra! bad
  have hi : i ∈ changed x y := by
    by_contra m
    exact h ((b.marker z v bad.1 bad.2 i m).mp ((a.marker z u bad.1 bad.2 i m).mpr rfl))
  have hj : j ∈ changed x y := by
    by_contra m
    exact h.symm ((a.marker z u bad.1 bad.2 j m).mp ((b.marker z v bad.1 bad.2 j m).mpr rfl))
  obtain ⟨t,l,r,tz⟩ := a.rotation _ u bad.1 bad.2 hi
  obtain ⟨w,_,_,wz⟩ := b.rotation _ v bad.1 bad.2 hj
  exact separate e (e.symm.injective.ne (fun eq => h (congrArg Subtype.val eq))) l r (tz.symm.trans wz)

def verticesFor (x y : Word n) (i : Fin n) : List (Word n) :=
  if h : 0 < bitDifferences x y then
    route ((changed x y).orderIsoOfFin (k := bitDifferences x y) rfl).toEquiv ⟨0,h⟩ i
  else []

theorem family (h : x ≠ y) : ∃ f : Fin n → (graph n).Walk x y,
    Chain.InnerFamily (univ.toList.map f) ∧
    (∀ i, (f i).length = if x i ≠ y i then bitDifferences x y else bitDifferences x y + 2) ∧
    (∀ i, (f i).vertices[1]? = some (flip i x)) ∧
    (∀ i, (f i).vertices = verticesFor x y i) := by
  let d := bitDifferences x y
  let e : Fin d ≃ ↥(changed x y) := ((changed x y).orderIsoOfFin rfl).toEquiv
  have t : 0 < d := Nat.pos_of_ne_zero (mt (bitDifferences_zero x y).mp h)
  have routes (i : Fin n) : ∃ p : (graph n).Walk x y,
      Spec e i p ∧ p.vertices = route e ⟨0,t⟩ i := by
    by_cases w : i ∈ changed x y
    · obtain ⟨a,ha⟩ := e.surjective ⟨i,w⟩
      have z := direct e ⟨0,t⟩ a
      rw [ha] at z
      exact z
    exact detour e ⟨0,t⟩ i w
  choose f s u using routes
  have nd : (univ : Finset (Fin n)).toList.Nodup := nodup_toList _
  refine ⟨f,⟨List.pairwise_map.mpr (nd.imp (fun {i j} r => (s i).different (s j) r)),
    List.pairwise_map.mpr (nd.imp (fun {i j} r => (s i).disjoint (s j) r)),?_⟩,?_,fun i => (s i).next,fun i => by rw [verticesFor,dif_pos t];exact u i⟩
  · intro q t
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
    exact (s i).simple
  intro i
  simpa only [mem_changed] using (s i).size

theorem lengths (h : x ≠ y) (hd : Chain.distance (graph n).step x y = d) :
    ∃ f : Fin n → (graph n).Walk x y, Chain.InnerFamily (univ.toList.map f) ∧
    #{i | (f i).length = d} = d ∧ #{i | (f i).length = d+2} = n-d := by
  rw [graph,UGraph.asGraph_distance,cube_edist] at hd
  obtain rfl := ENat.coe_inj.mp hd
  obtain ⟨f,a,b,_⟩ := family h
  refine ⟨f,a,?_,?_⟩
  · suffices univ.filter (fun i => (f i).length = bitDifferences x y) = changed x y from congrArg card this
    ext i
    rw [mem_filter,mem_changed,b]
    by_cases u : x i ≠ y i <;> simp [u]
  have t : univ.filter (fun i => (f i).length = bitDifferences x y + 2) = (changed x y)ᶜ := by
    ext i
    rw [mem_filter,mem_compl,mem_changed,b]
    by_cases u : x i ≠ y i <;> simp [u]
  rw [t,card_compl,Fintype.card_fin]
  rfl

theorem minimum (n : ℕ) : (graph n).minDegree = n := by
  have a : (graph n).degree = fun _ => n :=
    funext fun z => (UGraph.asGraph_degree (cube n) z).trans (cube_regular n z)
  rw [UGraph.minDegree,minValue,a,inf'_const]

theorem connectivity (n : ℕ) :
    (graph n).vertexConnectivity = n ∧ (graph n).edgeConnectivity = n := by
  have b := (graph n).simple_min_le (UGraph.asGraph_simple _)
  rw [minimum] at b
  have l : n ≤ (graph n).vertexConnectivity := by
    apply ((graph n).vertex_criterion b).mpr
    intro x y h
    obtain ⟨f,a,_⟩ := family h
    have r := (a.paths (ends := (graph n).ends) (fun _ _ _ i => i)).le_zeta
      (Chain.undirected_determined _)
    simpa using r
  have u := (graph n).whitney_bounds
  rw [minimum] at u
  omega

end CubeRoutes
end Xu
