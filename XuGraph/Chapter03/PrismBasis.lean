import XuGraph.Chapter03.PrismRows
import XuGraph.Chapter03.HamiltonCuts

namespace Xu.UGraph.Prism
open Finset
open scoped Classical
noncomputable section
variable {V E ι : Type*} {G : UGraph V E} {C : Finset E} {π : ↥C ↪ ↥C}
  {σ : Equiv.Perm V} [DecidableEq V] [DecidableEq E] {D : ι → Finset E} {I : Finset ι}

omit [DecidableEq V] [DecidableEq E] in
theorem connects (σ : Equiv.Perm V) (j : G.Joined Set.univ) :
    (G.permutationGraph σ).Connected := by
  let P := G.permutationGraph σ
  have a : P.Joined Set.univ := by
    let x := G.vertices.some
    have l := (joined σ j false).of_edge (joined σ j true)
      ⟨_,Set.mem_image_of_mem _ (Set.mem_univ x),_,Set.mem_image_of_mem _ (Set.mem_univ (σ x)),.inr x,rfl⟩
    have m : Prod.mk false '' (Set.univ : Set V) ∪ Prod.mk true '' Set.univ = Set.univ := by
      ext ⟨b,u⟩
      cases b <;> simp
    rwa [m] at l
  exact P.reach_of_joined (S := Set.univ) id P.Adj (fun _ => trivial) (fun x _ => ⟨x,rfl⟩)
    Function.injective_id (fun _ _ e => e) a

def chosen [DecidableEq ι] (I : Finset ι) (z : ↥C) :=
  ((univ : Finset Bool) ×ˢ I).disjSum (univ.erase z)

omit [DecidableEq V] [DecidableEq E] in
theorem portion {T : Finset ↥C} :
    T.map (Function.Embedding.subtype (· ∈ C)) ⊆ C := by
  intro i m
  obtain ⟨e,_,rfl⟩ := mem_map.mp m
  exact e.property

variable [Fintype ι] [DecidableEq ι]

theorem strips (s : G.Simple) (c : Chain.CycleEdges G.step C)
    (count : ∀ e : E, occurrences D I e + (if e ∈ C then 1 else 0) = 2)
    (π : ↥C ↪ ↥C) (z : ↥C) : Thin (rows G π D) (chosen I z) := by
  rintro (⟨b,e⟩|v)
  · rw [side_count,chosen,toLeft_disjSum,toRight_disjSum]
    have l : select (univ ×ˢ I) b = I := by ext;simp [select]
    rw [l]
    have k : ((univ.erase z).filter fun j => takeEdge π b j = e).card ≤
        if e ∈ C then 1 else 0 := by
      split
      · exact card_le_one.mpr fun u a v h =>
          (takeEdge π b).injective ((mem_filter.mp a).2.trans (mem_filter.mp h).2.symm)
      next ne =>
        apply le_of_eq
        rw [card_eq_zero,eq_empty_iff_forall_notMem]
        intro j i
        apply ne
        rw [← (mem_filter.mp i).2]
        cases b
        · exact j.property
        exact (π j).property
    exact (Nat.add_le_add_left k _).trans_eq (count e)
  rw [spoke_count s]
  exact (sum_le_sum_of_subset portion).trans ((G.cycle_degree c).2 v)

variable [Fintype V] [Fintype E]

theorem independent (s : G.Simple) (c : Chain.CycleEdges G.step C)
    (a : ∀ T ⊆ I, binarySum D T = ∅ → T = ∅) (π : ↥C ↪ ↥C) (z : ↥C)
    (S : Finset (Bool × ι ⊕ ↥C)) (sub : S ⊆ chosen I z)
    (eq : binarySum (rows G π D) S = ∅) : S = ∅ := by
  have v : G.EvenOn (S.toRight.map (.subtype _)) := by
    intro x
    have f : Sum.inr x ∉ binarySum (rows G π D) S := by rw [eq];simp
    rw [mem_binarySum,spoke_count s] at f
    rw [Nat.even_iff]
    omega
  obtain ⟨l,r⟩ := subset_disjSum.mp sub
  have t : S.toRight = ∅ := by
    by_contra! q
    obtain ⟨e,i⟩ := q
    have h := (G.cycle_minimal c e.property).2.2 _ portion v
      (mem_map.mpr ⟨e,i,rfl⟩)
    obtain ⟨w,m,k⟩ := mem_map.mp (show z.val ∈ S.toRight.map (.subtype _) by rw [h];exact z.property)
    exact (mem_erase.mp (r m)).1 (Subtype.ext k)
  have left (b : Bool) : select S.toLeft b = ∅ := by
    apply a
    · intro i m
      exact (mem_product.mp (l (mem_filter.mp m).2)).2
    ext e
    have f : Sum.inl (b,e) ∉ binarySum (rows G π D) S := by rw [eq];simp
    rw [mem_binarySum,side_count,t,filter_empty,card_empty,add_zero] at f
    simp [mem_binarySum,f]
  rw [eq_empty_iff_forall_notMem]
  rintro (⟨b,i⟩|e) m
  · have u : i ∈ select S.toLeft b := mem_filter.mpr ⟨mem_univ _,mem_toLeft.mpr m⟩
    rw [left] at u
    exact notMem_empty _ u
  have u := mem_toRight.mpr m
  rw [t] at u
  exact notMem_empty _ u

theorem planar_of_basis (s : G.Simple) (j : G.Joined Set.univ) (c : G.HamiltonEdges C)
    (m : G.RimSymmetry C σ) (k : G.BinaryBasis D I)
    (count : ∀ e : E, occurrences D I e + (if e ∈ C then 1 else 0) = 2) :
    (G.permutationGraph σ).Planar := by
  obtain ⟨π,h⟩ := preserves_of_adj (H := G.onEdges C) (simple_on s C) σ.toEmbedding
    (fun x y => (m x y).mp)
  obtain ⟨i,q⟩ := c.1.nonempty
  let z : ↥C := ⟨i,q⟩
  have a (T) (u : T ⊆ I) (e : binarySum D T = ∅) : T = ∅ := by
    have f : G.EvenOn ∅ := fun _ => by simp [degreeOn]
    exact (k.2 _ f).unique ⟨u,e⟩ ⟨empty_subset _,binarySum_empty D⟩
  apply planar_by_rows (strips s c.1 count π z) _ (independent s c.1 a π z)
  · have v : G.Connected := G.reach_of_joined (S := Set.univ) id G.Adj (fun _ => trivial)
      (fun x _ => ⟨x,rfl⟩) Function.injective_id (fun _ _ e => e) j
    have g := k.size
    rw [G.connected_iff_one.mp v] at g
    rw [(G.permutationGraph σ).connected_iff_one.mp (connects σ j),chosen,
      card_disjSum,card_product,card_erase_of_mem (mem_univ _),card_univ,card_univ,Fintype.card_coe]
    have d := c.2
    have o := card_pos.mpr c.1.nonempty
    simp only [order,size,Fintype.card_bool,Fintype.card_sum,Fintype.card_prod] at g d ⊢
    omega
  rintro (⟨b,i⟩|e) t
  · exact ((preserve G σ b).even_map _).mp (G.cycle_degree (k.1 i
      (mem_product.mp (inl_mem_disjSum.mp t)).2)).1
  exact even_square s h e

end
end Xu.UGraph.Prism
