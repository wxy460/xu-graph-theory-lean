import XuGraph.Chapter04.CliqueCuts

namespace Xu.Parameters
open Finset Sum
open scoped Classical
noncomputable section
variable {n d k l b : ℕ}

theorem spare {S : Finset (Points d b)} (h : S.card < k) :
    ∃ i < k, i ∉ S.toLeft.image Fin.val ∧ i ∉ S.toRight.image Fin.val := by
  have w : (S.toLeft.image Fin.val ∪ S.toRight.image Fin.val).card < (range k).card := by
    rw [card_range]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans card_toLeft_add_card_toRight.le)) h
  obtain ⟨i,m,t⟩ := exists_mem_notMem_of_card_lt_card w
  exact ⟨i,mem_range.mp m,not_or.mp (mt mem_union.mpr t)⟩

def joined (d b k : ℕ) : Links d b := fun x _ => x.val < k

theorem joined_values (t : k ≤ d) (a : d ≤ b + k) :
    (joined d b k).graph.minDegree = d ∧ (joined d b k).graph.vertexConnectivity = k := by
  have m : (joined d b k).Limited k := fun _ _ z => z
  constructor
  · apply Links.minimum _ t m
    intro y
    let z : Fin (d+1) := ⟨k,by omega⟩
    have u : univ.filter (fun x => joined d b k x y) = Iio z := by
      ext x
      rw [mem_filter,mem_Iio]
      exact and_iff_right (mem_univ x)
    rw [u,Fin.card_Iio]
    exact (Nat.add_comm _ _ ▸ a : d ≤ k+b)
  refine le_antisymm (Links.upper _ t m) (Links.lower _ t ?_)
  intro S h x _ y j
  obtain ⟨i,r,w,_⟩ := spare h
  let u : Fin (d+1) := ⟨i,by omega⟩
  exact ⟨u,y,fun g => w (mem_image.mpr ⟨u,mem_toLeft.mpr g,rfl⟩),j,r⟩

def sparse (d b k l : ℕ) : Links d b :=
  fun x y => y.val < l ∧ x.val = if y.val < k then y.val else 0

theorem sparse_count (q : l ≤ d) (t : d ≤ b) :
    ((sparse d b k l).graph.cutFin (Links.A d b)).card = l := by
  let f : Fin l → Fin (d+1) := fun i => ⟨if i.val < k then i.val else 0,by split <;> omega⟩
  let g : Fin l → Fin (b+1) := fun i => ⟨i.val,by omega⟩
  apply Links.count_across _ f g
  · exact fun _ _ _ z => Fin.ext (congrArg (@Fin.val (b+1)) z)
  intro x y
  constructor
  · rintro ⟨m,i⟩
    exact ⟨⟨y.val,m⟩,Fin.ext i.symm,Fin.ext rfl⟩
  rintro ⟨i,rfl,rfl⟩
  exact ⟨i.isLt,rfl⟩

theorem sparse_values (p : k ≤ l) (q : l ≤ d) (t : d ≤ b) (z : k = 0 → l = 0) :
    (sparse d b k l).graph.minDegree = d ∧
    (sparse d b k l).graph.vertexConnectivity = k ∧
    (sparse d b k l).graph.edgeConnectivity = l := by
  have m : (sparse d b k l).Limited k := by
    rintro x y ⟨i,h⟩
    rw [h]
    split <;> omega
  have r := p.trans q
  refine ⟨Links.minimum _ r m (fun y => t.trans (Nat.le_add_left _ _)),
    le_antisymm (Links.upper _ r m) (Links.lower _ r ?_),
    Links.across_min _ q (q.trans t) (sparse_count (k := k) q t)⟩
  intro S h _ _ _ _
  obtain ⟨i,j,w,y⟩ := spare h
  let u : Fin (d+1) := ⟨i,by omega⟩
  let v : Fin (b+1) := ⟨i,by omega⟩
  exact ⟨u,v,fun a => w (mem_image.mpr ⟨u,mem_toLeft.mpr a,rfl⟩),
    fun a => y (mem_image.mpr ⟨v,mem_toRight.mpr a,rfl⟩),j.trans_le p,(if_pos j).symm⟩

theorem realize (p : Possible n d k l) : Realized n d k l := by
  obtain ⟨a,t,u,z,h,m⟩ := p
  by_cases w : n = d+1
  · have e : l = d := h (by omega)
    have r : k = d := by omega
    rw [w,e,r]
    exact complete d
  let b := n-d-2
  have g : d+b+2 = n := by unfold b;omega
  by_cases c : d ≤ b
  · obtain ⟨r,i,j⟩ := sparse_values t u c z
    exact of_values _ (Links.simple _) ((Links.order _).trans g) r i j
  have r : d ≤ b+k := by omega
  have e := h (by omega)
  let R := joined d b k
  obtain ⟨i,j⟩ := joined_values (t.trans u) r
  have o := R.order.trans g
  have v : R.graph.minDegree = d := i
  exact of_values R.graph R.simple o i j
    ((R.graph.edge_half_order R.simple (by omega)).trans (v.trans e.symm))

theorem classification : Realized n d k l ↔ Possible n d k l := ⟨necessary,realize⟩

theorem every_triple (pos : 1 ≤ k) (a : k ≤ l) (b : l ≤ d) :
    Realized (2*d+2) d k l := realize (by unfold Possible;omega)

end
end Xu.Parameters
