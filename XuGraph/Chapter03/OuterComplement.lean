import XuGraph.Chapter03.OuterPairs

namespace Xu.UGraph
open Set
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F}
variable [Fintype V] [Fintype E]

theorem MaximalOuterplanar.complement_four (p : G.MaximalOuterplanar) (c : G.Complements H)
    (n : 7 ≤ G.order) : Kfour.MinorOf H := by
  classical
  obtain ⟨x,y,i,m,l,r⟩ := p.2.1.two_nonadjacent p.1 (by omega)
  have dx := le_antisymm l (p.degree_two (by omega) x)
  have dy := le_antisymm r (p.degree_two (by omega) y)
  have nx : ∃ v, v ≠ x := ⟨y,i.symm⟩
  let J := G.offVertex x nx
  letI := Fintype.ofFinite J.verts
  letI := Fintype.ofFinite J.edges
  let K := G.dropVertex x nx
  let z : J.verts := ⟨y,i.symm⟩
  have e : K.order + 1 = G.order := G.drop_order x nx
  have t : K.MaximalOuterplanar := p.erase_ear (by omega) dx nx
  have d : K.degree z = 2 := by
    have a : K.degree z ≤ G.degree y :=
      degree_on (L := K) p.1 t.1 (Function.Embedding.subtype _)
        (fun j k => (G.drop_adj x nx j k).mp) z
    exact le_antisymm (a.trans dy.le) (t.degree_two (by omega) z)
  letI : Nontrivial J.verts :=
    Fintype.one_lt_card_iff_nontrivial.mp (show 1 < K.order by omega)
  have nz : ∃ w, w ≠ z := exists_ne z
  letI := Fintype.ofFinite (K.offVertex z nz).verts
  letI := Fintype.ofFinite (K.offVertex z nz).edges
  have f := K.drop_order z nz
  let φ : (K.offVertex z nz).verts ↪ V :=
    ⟨fun w => w.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  exact p.complement_minor c (by omega) dx dy ((c.2.2 _ _).mpr ⟨i,m⟩)
    (t.erase_ear (by omega) d nz) (by omega) φ
    (fun a b h => (K.drop_adj z nz a b).mpr ((G.drop_adj x nx a.val b.val).mpr h))
    (fun w => w.val.property) (fun w h => w.property (Subtype.ext h))

variable [Fintype F]

theorem Complements.nonouter (c : G.Complements H) (p : G.Outerplanar)
    (n : 7 ≤ G.order) : H.Nonouterplanar := by
  intro q
  by_cases l : 8 ≤ G.order
  · exact c.nonouter_eight p l q
  have a := p.edges c.1 (by omega)
  have b : H.size + 3 ≤ 2 * G.order := q.edges c.2.1 (show 2 ≤ G.order by omega)
  have e := complete_edge_number c.complete
  change 2 * Fintype.card (E ⊕ F) = G.order * (G.order - 1) at e
  rw [Fintype.card_sum,show G.order = 7 by omega] at e
  change 2 * (G.size + H.size) = _ at e
  by_cases t : G.size + 3 = 2 * G.order
  · have k := (outer_maximal_iff c.1 p (by omega)).mpr t
    exact q.no_outer_minor.1 (k.complement_four c n)
  have k := (outer_maximal_iff c.2.1 q (show 2 ≤ G.order by omega)).mpr
    (show H.size + 3 = 2 * G.order by omega)
  exact p.no_outer_minor.1 (k.complement_four c.symm n)

end Xu.UGraph
