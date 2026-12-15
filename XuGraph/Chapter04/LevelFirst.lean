import XuGraph.Chapter04.LevelReorder

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

theorem first_rows (f : ∀ x, edge x x ∉ A) (unlinked : edge x y ∉ A)
    (ne : x ≠ y) (x0 : x ∉ pool gs) (y0 : y ∉ pool gs)
    (h : separate gs) (g : #((pool gs)) = n) (w : W = insert x (insert y (pool gs)))
    (da : #(near A W x) = i) (db : #(near A W y) = j) (z : degrees A W gs) :
    ∃ t ∈ extend n i j (shape gs), ∃ p, Trace A W p t ∧ p x = 0 ∧ p y = 1 ∧
      W.image p = range (n+2) := by
  subst W
  let U := insert y (pool gs)
  let V := insert x U
  have ex : x ∉ U := by simp only [U,mem_insert];tauto
  have v : #V = n+2 := by simp only [V,U,card_insert_of_notMem ex,card_insert_of_notMem y0,g]
  let c := near A U x
  let next := refineBy c gs
  have cut : pool gs ∩ c = near A V x := by
    rw [show pool gs ∩ c = near A (pool gs) x from near_cut _ (subset_insert _ _) _]
    ext r
    simp only [V,U,near,mem_filter,mem_insert]
    grind
  have sub : pool gs ⊆ V.erase x := by
    simp only [V,erase_insert ex]
    exact subset_insert _ _
  have mem : x ∈ V := mem_insert_self _ _
  have feas : Feasible (n+1) c gs := by
    have fe := z.feasible mem v sub h f
    rw [show V.erase x = U from erase_insert ex] at fe
    exact fe
  obtain ⟨ns,r,nd,_,ok⟩ := divide_exists h feas 2
  have poolNext : pool next = pool gs := pool_refine c gs
  have sep : separate ((j,{y})::next) := by
    rw [separate,poolNext]
    exact ⟨singleton_nonempty _,disjoint_singleton_left.mpr y0,separate_refine h c⟩
  have deg : degrees A U ((j,{y})::next) := by
    rw [degrees_cons]
    constructor
    · intro w hw
      rw [mem_singleton.mp hw,← db]
      change #(near A U y) = #(near A (insert x U) y)
      conv => rhs; unfold near; rw [filter_insert,if_neg (by rw [edge_symm];exact unlinked)]
      rfl
    have cur := z.step mem sub
    rw [show V.erase x = U from erase_insert ex] at cur
    exact cur
  have e : pool ((j,{y})::next) = U := by rw [pool,poolNext,singleton_union]
  obtain ⟨t,ht,p,k,tr⟩ := fill_complete f sep
    (by rw [e,card_insert_of_notMem y0,g] : #(pool ((j,{y})::next)) = n+1)
    (by rw [e];exact deg) 1
  have lo := lowerLabel (i:=0) sep k
  have pu := completeImage k sep
  rw [e] at tr lo pu
  have py : p y = 1 := by
    rw [arranged] at k
    have m := mem_image_of_mem p (mem_singleton_self y)
    rw [k.1,card_singleton,mem_Ico] at m
    omega
  rw [arranged,card_singleton] at k
  obtain ⟨_,im⟩ := ok p k.2
  rw [cut] at im r
  rw [da] at r
  have sy : near A V x = c := by
    unfold V near c
    rw [filter_insert,if_neg (f x)]
    rfl
  rw [sy] at im
  refine ⟨ns.map (0,·) ++ t,List.mem_flatMap.mpr ⟨(ns,shape next),r,
    List.mem_map.mpr ⟨t,ht,rfl⟩⟩,Function.update p x 0,tr.add ex (f x) lo nd im,by simp,
    by rw [Function.update_of_ne ne.symm,py],?_⟩
  have same : U.image (Function.update p x 0) = U.image p :=
    image_congr fun z u => Function.update_of_ne (fun h : z = x => ex (h ▸ u)) _ _
  rw [image_insert,Function.update_self,same,pu]
  have sz : #U = n+1 := by rw [show U = insert y (pool gs) from rfl,card_insert_of_notMem y0,g]
  rw [sz]
  ext a
  simp only [mem_insert,mem_Ico,mem_range]
  omega

end Xu.Tiling.LevelSearch.Reduced
