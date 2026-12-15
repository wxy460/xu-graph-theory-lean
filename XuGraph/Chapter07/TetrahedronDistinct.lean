import XuGraph.Chapter07.TetrahedronCuts
import XuGraph.Chapter03.VertexCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

namespace Figure726

theorem unique_side {U W : Finset T} (a : (3,2) ∉ U) (b : (3,2) ∉ W)
    (e : product.cutFin U = product.cutFin W) : U = W := by
  have c : product.Connected := product.one_edge.mp
    (by rw [UGraph.KEdgeConnected,edge_eq];decide)
  ext x
  have p := c (3,2) x
  induction p with
  | refl => exact iff_of_false a b
  | @tail u v _ t ih =>
    obtain ⟨f,k⟩ := t
    have r := Finset.ext_iff.mp e f
    rw [UGraph.mem_cutFin,UGraph.mem_cutFin,product.sides k,product.sides k] at r
    simp only [mem_coe] at r
    tauto

def code (i : Fin 2047) : Fin 4096 := ⟨i.val+1,by omega⟩

theorem side (i : Fin 2047) : (chosen (code i)).Nonempty ∧ (3,2) ∉ chosen (code i) := by
  constructor
  · by_contra t
    have h : chosen (code i) = chosen 0 := by
      rw [not_nonempty_iff_eq_empty.mp t]
      decide +kernel
    have e := congrArg Fin.val (read_codes.injective h)
    simp [code] at e
  rw [marked]
  change ¬(i.val+1).testBit 11
  rw [Nat.testBit_lt_two_pow (by norm_num;omega)]
  decide

theorem distinct_cuts : Function.Injective (fun i => product.cutFin (chosen (code i))) := by
  intro i j e
  have h := unique_side (side i).2 (side j).2 e
  have t := congrArg Fin.val (read_codes.injective h)
  exact Fin.ext (Nat.add_right_cancel t)

theorem all_cuts (S : Set T) (a : S.Nonempty) (b : Sᶜ.Nonempty) :
    ∃! i, product.cutFin (chosen (code i)) = product.cutFin S := by
  have p (D : Set T) (m : D.Nonempty) (d : (3,2) ∉ D) :
      ∃ i, product.cutFin (chosen (code i)) = product.cutFin D := by
    obtain ⟨k,⟨u,v,e⟩,_⟩ := covered D.toFinset (by simpa) (by simpa)
    let i : Fin 2047 := ⟨k.val-1,by omega⟩
    have q : code i = k := Fin.ext (by simp [code,i];omega)
    exact ⟨i,by rw [q,e,Set.coe_toFinset]⟩
  have r : ∃ i, product.cutFin (chosen (code i)) = product.cutFin S := by
    by_cases h : (3,2) ∈ S
    · simpa only [UGraph.cutFin_compl] using p Sᶜ b (not_not.mpr h)
    exact p S a h
  obtain ⟨i,t⟩ := r
  exact ⟨i,t,fun j h => distinct_cuts (h.trans t.symm)⟩

def optimal := univ.filter fun i => (product.cutFin (chosen (code i))).card = product.edgeConnectivity

theorem sixteen : optimal.card = 16 := by
  have e : optimal.image (fun i => (code i).val) = minima.toFinset := by
    ext k
    simp only [mem_image,optimal,mem_filter,mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,t,rfl⟩
      exact (test_minimum (code i) (by simp [code];omega)).mpr t
    intro t
    have h : 1 ≤ k ∧ k < 2048 := by
      rw [count] at t
      simp only [List.mem_cons,List.not_mem_nil,or_false] at t
      omega
    let i : Fin 2047 := ⟨k-1,by omega⟩
    have q : (code i).val = k := by simp [code,i];omega
    exact ⟨i,(test_minimum _ (q.trans_lt h.2)).mp (q.symm ▸ t),q⟩
  have f : Function.Injective (fun i => (code i).val) :=
    fun _ _ h => Fin.ext (Nat.add_right_cancel h)
  rw [← card_image_of_injective _ f,e,count]
  decide +kernel

def singletonCodes := [1,2,4,8,16,32,64,128,256,512,1024,2047]
def triangleCodes := [7,56,448,511]

def smaller (k : ℕ) := (List.range 12).filter fun i =>
  k.testBit i != (k == 511 || k == 2047)

theorem descriptions :
    singletonCodes.map smaller = (List.range 12).map (fun i => [i]) ∧
    triangleCodes.map smaller = [[0,1,2],[3,4,5],[6,7,8],[9,10,11]] ∧
    (singletonCodes ++ triangleCodes).toFinset = minima.toFinset := by
  rw [count]
  decide +kernel

theorem kinds : (∀ k ∈ triangleCodes, (crossing k).all (fun e => e.1/3 != e.2/3)) ∧
    (∀ k ∈ singletonCodes, ((crossing k).filter (fun e => e.1/3 == e.2/3)).length = 2) := by
  decide +kernel

end Figure726

end Replacement

end
end Xu
