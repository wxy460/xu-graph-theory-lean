import XuGraph.Chapter06.KYObstacle

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

theorem add_edge_pairs (G : SimpleGraph V) (S : Finset V) (x y : V) :
    #(pairs (G ⊔ SimpleGraph.edge x y) S) ≤ #(pairs G S) + 2 := by
  have h : pairs (G ⊔ SimpleGraph.edge x y) S ⊆ insert (x,y) (insert (y,x) (pairs G S)) := by
    rintro ⟨u,v⟩ e
    obtain ⟨i,j,t⟩ := mem_pairs.mp e
    rcases (SimpleGraph.sup_adj ..).mp t with a | a
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_pairs.mpr ⟨i,j,a⟩))
    rcases ((SimpleGraph.edge_adj ..).mp a).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  exact (card_le_card h).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))

theorem Failure.distinct (b : Failure G S) (s : R ⊂ S) (i : x ∈ R) (j : y ∈ R) (d : x ≠ y) :
    ∃ c, Proper G R c ∧ c x ≠ c y := by
  obtain ⟨c,p⟩ := b.less (G ⊔ SimpleGraph.edge x y) R (card_lt_card s) (by
    intro T t h
    by_cases k : 2 ≤ #T
    · have q := b.six (show T ⊂ S from ⟨t.trans s.1, fun a => s.2 (a.trans t)⟩) k
      have r := add_edge_pairs G T x y
      unfold pot at q ⊢
      omega
    exact lt_of_lt_of_le (by decide) (small_pot _ h (by omega)).1)
  refine ⟨c,fun _ u _ v e => p u v (.inl e),p i j (.inr ?_)⟩
  exact (SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,d⟩

theorem Failure.another (b : Failure G S) (s : R ⊂ S) (l : 2 ≤ #R) (i : x ∈ R) :
    ∃ u ∈ R, u ≠ x ∧ ∃ v ∈ S \ R, G.Adj u v := by
  by_contra! z
  obtain ⟨f,p⟩ := b.proper s
  have a := card_insert_le x (S \ R)
  have k := card_sdiff_add_card_eq_card s.1
  obtain ⟨g,q⟩ := b.less G (insert x (S \ R)) (by omega)
    (b.sparse.sub (insert_subset (s.1 i) sdiff_subset))
  let e := Equiv.swap (f x) (g x)
  have cross : ∀ u ∈ R, ∀ v ∈ S \ R, G.Adj u v → e (f u) ≠ g v := by
    intro u m v n t
    have : u = x := Classical.byContradiction fun d => z u m d v n t
    subst u
    rw [show e (f x) = g x from Equiv.swap_apply_left ..]
    exact q (mem_insert_self ..) (mem_insert_of_mem n) t
  apply b.no
  refine ⟨fun u => if u ∈ R then e (f u) else g u,?_⟩
  intro u m v n t
  dsimp only
  split <;> rename_i hu <;> split <;> rename_i hv
  · exact e.injective.ne (p hu hv t)
  · exact cross u hu v (mem_sdiff.mpr ⟨n,hv⟩) t
  · exact (cross v hv u (mem_sdiff.mpr ⟨m,hu⟩) t.symm).symm
  exact q (mem_insert_of_mem (mem_sdiff.mpr ⟨m,hu⟩))
    (mem_insert_of_mem (mem_sdiff.mpr ⟨n,hv⟩)) t

theorem Failure.seven (b : Failure G S) (s : R ⊂ S) (l : 4 ≤ #R) :
    12 < pot G R := by
  by_contra! z
  obtain ⟨_,i⟩ := card_pos.mp (show 0 < #R by omega)
  obtain ⟨x,m,_,hx⟩ := b.another s (by omega) i
  obtain ⟨y,n,d,hy⟩ := b.another s (by omega) m
  obtain ⟨c,p,o⟩ := b.distinct s n m d
  obtain ⟨U,u,r,q,t⟩ := b.extend s.1 l p
  have : U = S := by
    by_contra a
    have := b.six (ssubset_of_subset_of_ne u a) (le_trans (by omega : 2 ≤ #R) (card_le_card r))
    omega
  subst U
  exact o (t b.whole z y n x m hy hx)

end
end Xu.KY
