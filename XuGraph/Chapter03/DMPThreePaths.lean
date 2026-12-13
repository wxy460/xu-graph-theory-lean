import XuGraph.Chapter03.DMPSurface

namespace Xu.DMP
open Set
variable {x y z : ℕ} {l h p : Route} {e : Edge} {g : Set Edge}

structure ThreePaths (g : Set Edge) (x y : ℕ) (l h p : Route) : Prop where
  base : Ring g (round x l y h)
  front : Ring g (round x l y p.reverse)
  back : Ring g (round x p y h)

namespace ThreePaths

theorem fork (w : ThreePaths g x y l h p) :
    Fork (round x l y h) (round x l y p.reverse) (round x p y h) x y
      (nodes (arc x l y)) (nodes (arc y h x)) (nodes (arc x p y)) :=
  fork_round w.base.simple w.front.simple w.back.simple

theorem off_back (w : ThreePaths g x y l h p) (m : z ∈ l) :
    z ∉ nodes (round x p y h) := by
  have a := (round_nodup.mp w.base.simple)
  have b := (round_nodup.mp w.front.simple).2.2
  have n := arc_nodup.mp a.1
  have v : z ∉ h := fun k => a.2.2 m k
  have t : z ∉ p := fun k => b m (List.mem_reverse.mpr k)
  simp only [mem_nodes,in_round];grind

theorem off_front (w : ThreePaths g x y l h p) (m : z ∈ h) :
    z ∉ nodes (round x l y p.reverse) := by
  have a := (round_nodup.mp w.base.simple)
  have b := (round_nodup.mp w.back.simple).2.2
  have n := arc_nodup.mp a.2.1
  have v : z ∉ l := fun k => a.2.2 k m
  have t : z ∉ p := fun k => b k m
  simp only [mem_nodes,in_round,List.mem_reverse];grind

theorem off_base (w : ThreePaths g x y l h p) (m : z ∈ p) :
    z ∉ nodes (round x l y h) := by
  have a := (round_nodup.mp w.back.simple)
  have b := (round_nodup.mp w.front.simple).2.2
  have n := arc_nodup.mp a.1
  have v : z ∉ h := fun k => a.2.2 m k
  have t : z ∉ l := fun k => b k (List.mem_reverse.mpr m)
  simp only [mem_nodes,in_round];grind

theorem walls (w : ThreePaths g x y l h p) :
    Disjoint (links (arc x l y)) (links (arc y h x)) ∧
    Disjoint (links (arc x l y)) (links (arc x p y)) ∧
    Disjoint (links (arc x p y)) (links (arc y h x)) := by
  have v := (round_once.mp w.front.once).2.2
  rw [links_rev] at v
  exact ⟨(round_once.mp w.base.once).2.2,v,(round_once.mp w.back.once).2.2⟩

theorem valid (w : ThreePaths g x y l h p) :
    links (arc x l y) ⊆ g ∧ links (arc y h x) ⊆ g ∧ links (arc x p y) ⊆ g := by
  have a := w.base.valid
  have b := w.back.valid
  rw [rim_round] at a b
  exact ⟨subset_union_left.trans a,subset_union_right.trans a,subset_union_left.trans b⟩

theorem xor_rim (w : ThreePaths g x y l h p) (e : Edge) :
    e ∈ rim (round x p y h) ↔ ¬ (e ∈ rim (round x l y h) ↔ e ∈ rim (round x l y p.reverse)) := by
  obtain ⟨a,b,c⟩ := w.walls
  have j : e ∈ links (arc x l y) → e ∈ links (arc y h x) → False := fun i => Set.disjoint_left.mp a i
  have k : e ∈ links (arc x l y) → e ∈ links (arc x p y) → False := fun i => Set.disjoint_left.mp b i
  have v : e ∈ links (arc x p y) → e ∈ links (arc y h x) → False := fun i => Set.disjoint_left.mp c i
  simp only [rim_round,links_rev,mem_union]
  tauto

variable {S : Surface g} {f k : S.I → Prop}

theorem opposite (w : ThreePaths g x y l h p)
    (df : S.Dye f (rim (round x l y h))) (dp : S.Tone f (links (arc x p y)) False)
    (dk : S.Dye k (rim (round x l y p.reverse))) (dh : S.Tone k (links (arc y h x)) False) :
    S.Tone (fun i => ¬ (f i ↔ k i)) (links (arc x l y)) True := by
  have c := df.combine dk w.xor_rim
  have q : Disjoint (rim (round x p y h)) (links (arc x l y)) := by
    rw [rim_round]
    exact Disjoint.symm (Set.disjoint_union_right.mpr ⟨w.walls.2.1,w.walls.1⟩)
  obtain ⟨e,m,u⟩ := links_start x y l
  obtain ⟨P,t⟩ := c.on_ring (Subset.refl _) w.valid.1 q (coherent_links fun _ i =>
    w.off_back i) ⟨e,m⟩
  obtain ⟨b,j,i⟩ : ∃ b ∈ links (arc y h x), Inc b x := links_at (by simp)
  let χ (a : S.I) := f a ∧ ¬ k a
  have k1 := dh _ j
  have f1 := (df b (w.valid.2.1 j)).mpr (by rw [rim_round];exact .inr j)
  obtain ⟨z,r,s,n,v⟩ := S.even χ x b (w.valid.2.1 j) i (by dsimp only [χ];simp only [k1.1,k1.2,not_false_eq_true,and_true];exact f1)
  change ¬ (f (S.a z) ∧ ¬ k (S.a z) ↔ f (S.b z) ∧ ¬ k (S.b z)) at v
  have a : z ∉ links (arc y h x) := by
    intro y1
    rw [← links_rev] at j y1
    exact n (links_unique (by rw [← arc.rev]; exact List.nodup_reverse.mpr (round_nodup.mp w.base.simple).2.1) y1 j s i)
  have b1 : z ∉ links (arc x p y) := by
    intro y1
    have t1 := dp z y1
    simp [t1.1,t1.2] at v
  have m1 : z ∈ links (arc x l y) := by
    by_contra g1
    have t1 := df.quiet r (by rw [rim_round];exact fun i => i.elim g1 a)
    have t2 := dk.quiet r (by rw [rim_round,links_rev];exact fun i => i.elim g1 b1)
    exact v (and_congr t1 (not_congr t2))
  have r1 := t z m1
  have yes : P := by
    change ((¬ (f (S.a z) ↔ k (S.a z))) ↔ P) ∧ ((¬ (f (S.b z) ↔ k (S.b z))) ↔ P) at r1
    clear * - r1 v
    tauto
  simpa [yes] using t

theorem color_split (w : ThreePaths g x y l h p)
    (df : S.Dye f (rim (round x l y h))) (dp : S.Tone f (links (arc x p y)) False) :
    ∃ k, S.Dye k (rim (round x l y p.reverse)) ∧ S.Tone k (links (arc y h x)) False ∧
      S.Dye (fun i => ¬ (f i ↔ k i)) (rim (round x p y h)) ∧
      S.Tone (fun i => ¬ (f i ↔ k i)) (links (arc x l y)) True := by
  have a : Disjoint (rim (round x l y p.reverse)) (links (arc y h x)) := by
    rw [rim_round,links_rev]
    exact Set.disjoint_union_left.mpr ⟨w.walls.1,w.walls.2.2⟩
  obtain ⟨e,m,_⟩ := links_start y x h
  obtain ⟨k,d,h0⟩ := S.avoid w.front w.valid.2.1 a (coherent_links fun _ i =>
    w.off_front i) ⟨e,m⟩
  exact ⟨k,d,h0,df.combine d w.xor_rim,w.opposite df dp d h0⟩

end ThreePaths
end Xu.DMP
