import XuGraph.Chapter04.AxisReflect

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {n m i j k c d w e : ℕ} {keep : Bands → Bool}
variable {A : Finset Arc}

def rooted (m n : ℕ) := (marks m n).filter fun g => decide (g.1 ≤ g.2.1)
def selected (m n : ℕ) := (rooted m n).flatMap (atMark n)
def Found (keep : Bands → Bool) (m n : ℕ) :=
  ∀ t ∈ selected m n, t.length = m → Wide.bounded n t → ∃ z, Valid keep n t z

theorem arrange (h : Profile A m n 2) (u : 0 < n) (q : (0,n) ∉ A)
    (side : mass A (range (n+1)) 0 ≤ mass A (range (n+1)) n) :
    ∃ t ∈ selected m n, ∃ p, Numbered A n p t := by
  let W := range (n+1)
  let V := Ico 1 n
  let f := mass A W
  have f0 : 2 ≤ f 0 := by
    unfold f W
    rw [size_at h]
    exact h.start.trans (Nat.le_add_right _ _)
  have fn : 2 ≤ f n := by
    unfold f W
    rw [size_at h]
    exact h.finish.trans (Nat.le_add_left _ _)
  have lo := capacity h (zero_le n)
  have hi := capacity h (le_refl n)
  have hn := f0.trans lo
  have sz : #V = n-1 := Nat.card_Ico 1 n
  have z : 0 ∉ V := by simp [V]
  have w : n ∉ V := by simp [V]
  have r : W = insert 0 (insert n V) := by
    ext i
    simp only [W,V,mem_range,mem_insert,mem_Ico]
    omega
  have df : f 0 + f n + ∑ x ∈ V, f x = 2*m := by
    have k : ∑ x ∈ W, f x = 2*m := degree_sum h
    conv at k => lhs; arg 1; rw [r]
    rw [sum_insert (by simp [Ne.symm u.ne',z]),sum_insert w,← add_assoc] at k
    exact k
  have p (i) (v : i ∈ V) : 3 ≤ f i ∧ f i ≤ n-2+2 := by
    obtain ⟨l,s⟩ := mem_Ico.mp v
    rw [Nat.sub_add_cancel hn]
    exact ⟨middle h l s,capacity h s.le⟩
  obtain ⟨gs,e,sep,deg,c⟩ := cell_groups (A:=A) (W:=W) (r:=n-2) V p
  have eq : W = insert 0 (insert n (pool gs)) := by rw [e]; exact r
  have fg : (f 0,f n,shape gs) ∈ marks m n := by
    have a : f 0 ≤ n := lo
    have b : f n ≤ n := hi
    have l : f 0 + f n ≤ 2*m := by omega
    refine List.mem_flatMap.mpr ⟨f 0,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨f n,List.mem_range.mpr (by omega),?_⟩⟩
    rw [if_pos (decide_eq_true (show 2 ≤ f 0 ∧ 2 ≤ f n ∧ f 0 + f n ≤ 2*m from ⟨f0,fn,l⟩))]
    have v : 2*m-(f 0+f n) = ∑ x ∈ V, f x := by omega
    rw [v,← sz]
    exact List.mem_map.mpr ⟨shape gs,c,rfl⟩
  have reserved : edge 0 n ∉ A := by simpa [edge] using q
  obtain ⟨t,rt,p,tr,ps,pe,v⟩ := first_rows (i:=f 0) (j:=f n)
    (no_loop h) reserved u.ne (by rw [e];exact z) (by rw [e];exact w)
    sep (e ▸ sz : #(pool gs) = n-1) eq rfl rfl deg
  rw [show n-1+2 = n+1 by omega] at v
  exact ⟨t,List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨fg,decide_eq_true side⟩,rt⟩,p,tr,ps,pe,v⟩

end Xu.Tiling.LevelSearch.Reduced

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section
namespace Squared
variable {E : Type} [Fintype E] (R : Squared E)
open LevelSearch LevelSearch.Reduced
variable {m n : ℕ}

theorem touches {V : Type} (L : R.Wiring V) [LinearOrder V] (f : V ≃o Fin (n+1))
    (a : R.Perfect) (s : StrictMono L.y) (h : Profile (L.indexed f) m n 2) (o : R.faces) :
    mass (L.indexed f) (range (n+1)) 0 ≤ mass (L.indexed f) (range (n+1)) n := by
  have j := (L.inj_index f a).injOn (s := ↑(Finset.univ : Finset E))
  obtain ⟨z,e⟩ := L.position_endpoints f s
  have no : ((L.indexed f).filter fun t => t.2 = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨w,d⟩ := mem_filter.mp hi
    exact (Nat.not_lt_zero _) (d ▸ (h.ordered _ w).1)
  have left (i : E) : (f (L.graph.tail i)).val = 0 ↔ (R.tile i).top = 0 := by
    rw [← z,Fin.val_inj,f.injective.eq_iff,← s.injective.eq_iff,L.y_tail,L.y_source]
  have right (i : E) : (f (L.graph.head i)).val = n ↔ (R.tile i).bottom = R.height := by
    have g : (f (L.graph.head i)).val = (f L.sink).val ↔ (R.tile i).bottom = R.height := by
      rw [Fin.val_inj,f.injective.eq_iff,← s.injective.eq_iff,L.y_head,L.y_sink]
    rwa [e] at g
  rw [size_at h,size_at h,no,card_empty,Nat.add_zero]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [card_filter,card_filter,Wiring.indexed,sum_image j,sum_image j]
  simp only [Wiring.index,left,right]
  simpa only [faces,north,south,card_filter] using o

end Squared
end
end Xu.Tiling
