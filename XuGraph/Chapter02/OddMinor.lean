import XuGraph.Chapter02.SignedIncidence

namespace Xu
open Matrix Finset
variable {V E : Type*} {x y : V}

theorem Chain.alternating {R : E → V → V → Prop} (p : Chain R x y) (f : V → ℝ)
    (h : ∀ e ∈ p.edges, ∀ a b, R e a b → f a = -f b) :
    f x = (-1 : ℝ)^p.length * f y ∧ (f x = 0 → ∀ v ∈ p.vertices, f v = 0) := by
  induction p with
  | nil => simp [vertices,length,edges]
  | @cons a b c e r q ih =>
    have l := h e List.mem_cons_self a b r
    obtain ⟨m,k⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    constructor
    · rw [l,m,show (cons e r q).length = q.length+1 from rfl,pow_succ];ring
    intro z v hv
    rw [z,eq_comm,neg_eq_zero] at l
    rcases List.mem_cons.mp hv with rfl|w
    · exact z
    exact k l v w

theorem Chain.zero_of_odd {R : E → V → V → Prop} (p : Chain R x x) (o : Odd p.length)
    (f : V → ℝ) (h : ∀ e ∈ p.edges, ∀ a b, R e a b → f a = -f b) :
    ∀ v ∈ p.vertices, f v = 0 := by
  obtain ⟨a,b⟩ := p.alternating f h
  rw [o.neg_one_pow,neg_one_mul] at a
  exact b (by linarith)

namespace UGraph
variable (G : UGraph V E) [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
theorem incidence_split (s : G.Simple) {e : E} {S : Finset V}
    (a b : S) (h : G.ends e = s(a.val,b.val)) (i : S) :
    G.incidence i e = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  have ne : a ≠ b := by
    rintro rfl
    exact s.1 e (by rw [Loop,h];rfl)
  simp only [incidence,of_apply,h,Sym2.mem_iff,Subtype.val_inj]
  split_ifs <;> grind

theorem odd_minor_nonsingular (s : G.Simple) (p : G.Walk x x) (o : Odd p.length)
    (q : p.vertices.toFinset ≃ p.edges.toFinset) :
    (G.unsigned.submatrix (fun i : p.vertices.toFinset => i.val) (fun j => (q j).val)).det ≠ 0 := by
  classical
  let S := p.vertices.toFinset
  let A := G.unsigned.submatrix (fun i : S => i.val) (fun j => (q j).val)
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.vecMul_injective_iff_isUnit]
  intro u v eq
  have z : (u - v) ᵥ* A = 0 := by rw [sub_vecMul];exact sub_eq_zero.mpr eq
  let f := fun a => if h : a ∈ S then (u-v) ⟨a,h⟩ else 0
  have m (a : S) : f a.val = (u-v) a := dif_pos a.property
  have alt : ∀ e ∈ p.edges, ∀ a b, G.ends e = s(a,b) → f a = -f b := by
    intro e he a b h
    let j := q.symm ⟨e,List.mem_toFinset.mpr he⟩
    have sub (w) (hw : w ∈ G.ends e) : w ∈ S :=
      List.mem_toFinset.mpr (p.vertex_of_edge (ends := G.ends) (fun _ _ _ t => t) he hw)
    let r : S := ⟨a,sub a (by rw [h];simp)⟩
    let t : S := ⟨b,sub b (by rw [h];simp)⟩
    have et : (q j).val = e := congrArg Subtype.val (q.apply_symm_apply _)
    have sum := congrFun z j
    change (∑ i : S, (u-v) i * (G.incidence i (q j).val : ℝ)) = 0 at sum
    simp only [et,G.incidence_split s r t h,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,Fintype.sum_ite_eq'] at sum
    change f r.val = -f t.val
    rw [m,m]
    exact eq_neg_of_add_eq_zero_left sum
  funext i
  have w := p.zero_of_odd o f alt i.val (List.mem_toFinset.mp i.property)
  rw [m] at w
  exact sub_eq_zero.mp w

theorem no_odd_of_total (s : G.Simple) (h : TotallyUnimodular G.unsigned) :
    ¬Chain.HasOddCycle G.step := by
  rintro ⟨x,p,hp,o⟩
  let S := p.vertices.toFinset
  let T := p.edges.toFinset
  have eq : p.vertices.toFinset = p.vertices.tail.toFinset := by
    ext i
    simp only [List.mem_toFinset]
    exact ⟨hp.mem_tail,fun a => List.mem_of_mem_tail a⟩
  have n : Fintype.card S = Fintype.card T := by
    rw [Fintype.card_coe,Fintype.card_coe]
    unfold S T
    rw [eq,List.toFinset_card_of_nodup hp.2.1,List.length_tail,p.length_vertices,
      Nat.add_sub_cancel,List.toFinset_card_of_nodup hp.2.2]
    rfl
  let q := Fintype.equivOfCardEq n
  let A : Matrix S S ℤ := Matrix.of fun i j => G.incidence i (q j).val
  have ae : A.map (Int.castRingHom ℝ) =
      G.unsigned.submatrix (fun i : S => i.val) (fun j => (q j).val) := by
    ext i j
    simp [A,unsigned]
  have t : SignedUnit (A.det : ℝ) := by
    rw [← integer_det,ae]
    exact signedUnit_iff.mpr ((isTotallyUnimodular_iff_fintype _).mp h _ _ _)
  haveI : Nonempty S := ⟨⟨x,List.mem_toFinset.mpr p.start_mem⟩⟩
  have c (j : S) : ∑ i, A i j = 2 := by
    let e := (q j).val
    obtain ⟨a,b,hb⟩ : ∃ a b, G.ends e = s(a,b) := by
      exact ⟨(G.ends e).out.1,(G.ends e).out.2,(G.ends e).out_eq.symm⟩
    have sub (w) (hw : w ∈ G.ends e) : w ∈ S :=
      List.mem_toFinset.mpr (p.vertex_of_edge (ends := G.ends) (fun _ _ _ t => t)
        (List.mem_toFinset.mp (q j).property) hw)
    let r : S := ⟨a,sub a (by rw [hb];simp)⟩
    let u : S := ⟨b,sub b (by rw [hb];simp)⟩
    change (∑ i : S, (G.incidence i e : ℤ)) = 2
    simp [G.incidence_split s r u hb,sum_add_distrib]
  apply G.odd_minor_nonsingular s p o q
  rw [← ae,integer_det,even_minor_singular A t c,Int.cast_zero]

omit [DecidableEq E] in
theorem total_iff_bipartite [Nontrivial V] (s : G.Simple) :
    TotallyUnimodular G.unsigned ↔ G.Bipartite := by
  classical
  exact ⟨fun h => G.bipartite_iff_no_odd.mpr ⟨inferInstance,G.no_odd_of_total s h⟩,
    G.total_of_bipartite⟩

theorem singleton_exception : singletonGraph.Simple ∧ TotallyUnimodular singletonGraph.unsigned ∧
    ¬singletonGraph.Bipartite :=
  ⟨singleton_no_pair.1,Matrix.emptyCols_isTotallyUnimodular _,fun h =>
    not_nontrivial_iff_subsingleton.mpr inferInstance (singletonGraph.parts_nontrivial h)⟩

end UGraph
end Xu
