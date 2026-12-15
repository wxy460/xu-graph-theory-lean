import XuGraph.Chapter06.PaletteBounds

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {u v w t : V} {g : E} {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}
  {d : E → Fin k} {p : G.Walk u w}
variable [Fintype V] [Fintype E] [DecidableEq V]

namespace EdgeTight
open Finset

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem separate_edge (e₀ : G.ends e = s(x,y)) (m : G.ends f = s(u,v)) (n : v ≠ x)
    (r : v ≠ y) : f ∈ apartEdge e := by
  refine ⟨trivial,?_⟩
  intro eq
  have z : e = f := (show f = e from eq).symm
  subst e
  have h : G.Inc f v := by simp [Inc,m]
  simp [Inc,e₀,n,r] at h

theorem tight_neighbor (h : G.EdgeTight k) (a : G.Adj x y) (b : G.Adj x v)
    (d : G.degree x + G.degree y ≤ k+2) (n : v ≠ y) : G.degree v = k := by
  have t := h.sum_degrees a
  have s := h.adjacency a
  have u := mem_near.mpr b
  have r : (G.topNear k x).erase y ⊆ (G.near x).erase y :=
    erase_subset_erase _ (filter_subset _ _)
  have z : (G.topNear k x).erase y = (G.near x).erase y := by
    refine eq_of_subset_of_card_le r ?_
    rw [card_erase_of_mem (mem_near.mpr a),h.simple.near_card]
    omega
  exact (mem_topNear.mp (mem_erase.mp (z.symm ▸ (mem_erase.mpr ⟨n,u⟩ :
    v ∈ (G.near x).erase y))).2).2

theorem tight_path (h : G.EdgeTight k) (a : G.Adj x y) (b : G.Adj x v) (r : G.Adj v t)
    (d : G.degree x + G.degree y ≤ k+2) (n : v ≠ y) (nt : t ≠ x) (ny : t ≠ y) :
    k ≤ G.degree t + 1 ∧ (G.degree x < k → G.degree t = k) := by
  obtain ⟨e,he⟩ := a
  obtain ⟨f,hf⟩ := b
  obtain ⟨g,hg⟩ := r
  obtain ⟨c,o⟩ := h.obstacle he
  have w := FanPalette.start o
  have j := FanPalette.full o d
  have p := FanPalette.first_size o
  have m := h.bounded x
  have a0 : (G.omittedColors (apartEdge e) c x).Nonempty := card_pos.mp (by omega)
  have mf := separate_edge he hf (Loopless.ne h.simple.1 (show G.Adj x v from ⟨f,hf⟩)).symm n
  have mg := separate_edge he hg nt ny
  have fb := w.neighbor mf hf (by rw [j]; exact mem_univ _)
  have gc := Finset.mem_univ (c g)
  rw [← j] at gc
  have q := w.after_one a0 mf hf mg hg nt ny fb gc
  rw [j,card_univ,Fintype.card_fin] at q
  refine ⟨q,fun s => ?_⟩
  have q' := w.after_two (by omega) mf hf mg hg nt ny fb gc
  rw [j,card_univ,Fintype.card_fin] at q'
  exact le_antisymm (h.bounded _) q'

theorem triangle_restriction (h : G.EdgeTight k) (a : G.Adj x y) (b : G.Adj x z)
    (d : G.degree x + G.degree y ≤ k+3) (l : G.degree z + 2 ≤ k)
    (n : z ≠ y) (bv : G.Adj x v) (rv : G.Adj v z) (q : v ≠ y) : False := by
  obtain ⟨e,he⟩ := a
  obtain ⟨f,hf⟩ := bv
  obtain ⟨g,hg⟩ := rv
  obtain ⟨r,hr⟩ := b
  obtain ⟨c,o⟩ := h.obstacle he
  have w := FanPalette.start o
  have p := FanPalette.first_size o
  let C := G.omittedColors (apartEdge e) c x ∪ G.omittedColors (apartEdge e) c y
  have lb : k ≤ C.card+1 := by unfold C; rw [w.card]; omega
  have m := h.bounded x
  have a0 : (G.omittedColors (apartEdge e) c x).Nonempty := card_pos.mp (by omega)
  have nx := (Loopless.ne h.simple.1 (show G.Adj x z from ⟨r,hr⟩)).symm
  have vx := (Loopless.ne h.simple.1 (show G.Adj x v from ⟨f,hf⟩)).symm
  have mf := separate_edge he hf vx q
  have mg := separate_edge he hg nx n
  have mr := separate_edge he hr nx n
  have ex : c r ∉ C := fun u => by
    have a : C.card ≤ G.degree z := w.adjacent a0 mr hr (w.neighbor mr hr u) n
    omega
  have all : ∀ j, j ≠ c r → j ∈ C := by
    intro j nj
    by_contra bad
    have a := card_le_univ (insert j (insert (c r) C))
    rw [Fintype.card_fin,card_insert_of_notMem (by simp [nj,bad]),card_insert_of_notMem ex] at a
    omega
  have u : c f ≠ c r := by
    intro a
    have d : f = r := o.proper mf mr (show G.Inc f x by simp [Inc,hf])
      (show G.Inc r x by simp [Inc,hr]) a
    have t : G.Inc r v := d ▸ (show G.Inc f v by simp [Inc,hf])
    simp [Inc,hr,vx,Loopless.ne h.simple.1 (show G.Adj v z from ⟨g,hg⟩)] at t
  have u' : c g ≠ c r := by
    intro a
    have d : g = r := o.proper mg mr (show G.Inc g z by simp [Inc,hg])
      (show G.Inc r z by simp [Inc,hr]) a
    have t : G.Inc r v := d ▸ (show G.Inc g v by simp [Inc,hg])
    simp [Inc,hr,vx,Loopless.ne h.simple.1 (show G.Adj v z from ⟨g,hg⟩)] at t
  have jm : c r ∉ G.omittedColors (apartEdge e) c z :=
    fun l' => mem_omittedColors.mp l' mr (by simp [Inc,hr]) rfl
  have j := missing_degree h.simple.1 (apartEdge e) c z
  obtain ⟨i,a,j,b,t⟩ := one_lt_card.mp
    (show 1 < (G.omittedColors (apartEdge e) c z).card by omega)
  exact w.pair_path a0 mf hf mg hg nx n (w.neighbor mf hf (all _ u)) (all _ u')
    (all _ (by rintro rfl; contradiction)) (mem_omittedColors.mp a)
    (all _ (by rintro rfl; contradiction)) (mem_omittedColors.mp b) t.symm

end EdgeTight

end Xu.UGraph
