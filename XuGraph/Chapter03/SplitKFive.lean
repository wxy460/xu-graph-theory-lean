import XuGraph.Chapter03.FourPorts

namespace Xu.UGraph
open Set
universe u
variable {V E : Type*} {G : UGraph V E} {x y : V} {e : E}
  {A B : Type u} {K : UGraph A B} {v : A}

theorem Preserves.port_adj (n : x ≠ y) (p : G.ends e = s(x,y))
    {φ : A ↪ {v // v ≠ y}} {j : B ↪ {d // d ≠ e}}
    (h : K.Preserves (G.contractEdge e n p) φ j)
    {a : V} (o : φ v = identifyEnds n a) {d : B} (i : G.Inc (j d).val a)
    {T : Set A} (t : ∃ b ∈ T, K.ends d = s(v,b)) :
    G.AdjSets {a} (identifyEnds n ⁻¹' (φ '' T)) := by
  obtain ⟨b,u,r⟩ := t
  obtain ⟨z,k⟩ := i.other_end
  have q : Sym2.map (identifyEnds n) (G.ends (j d).val) = s(φ v,φ b) := h.edge r
  rw [k,Sym2.map_mk,o] at q
  have l : identifyEnds n z = φ b :=
    (Sym2.eq_iff.mp q).elim And.right (fun g => g.2.trans g.1)
  exact ⟨_,rfl,z,⟨b,u,l.symm⟩,_,k⟩

set_option maxHeartbeats 750000 in
theorem Preserves.split_four [Finite V] (s : K.Simple) (t : K.FourPorts) (n : x ≠ y)
    (p : G.ends e = s(x,y)) {φ : A ↪ {v // v ≠ y}} {j : B ↪ {d // d ≠ e}}
    (h : K.Preserves (G.contractEdge e n p) φ j)
    (b : ¬ ({d | G.Inc (j d).val x}.Subsingleton ∨ {d | G.Inc (j d).val y}.Subsingleton)) :
    G.ContainsMinor (biclique (Fin 3)) := by
  obtain ⟨w,u,f,l,d0,d1,d2,d3⟩ := h.four_at_split s n p b
  obtain ⟨Y,k,a,c,m⟩ := t w f l
  have base : K.MinorModel Kfour Y := MinorModel.of_disjoint
    (fun i => let ⟨v,l,_⟩ := c i; ⟨v,l⟩) a (fun _ _ n => (m n).1)
    (fun e => (m (distinct_adj Grid.k4_complete.1 e)).2)
  let Z := fun i => identifyEnds n ⁻¹' (φ '' Y i)
  have g : G.MinorModel Kfour Z := (base.lift h).expand n p
  let P : Fin 4 → G.Cluster := fun i => ⟨Z i,g.nonempty i,g.joined i⟩
  have pair {i j : Fin 4} (r : i ≠ j) : (P i).linked (P j) :=
    ⟨disjoint_left.mpr (fun _ o q => r (g.unique o q)),g.links (Grid.k4_complete.2 _ _ r)⟩
  have left : φ w = identifyEnds n x := u.trans (identify_other n n).symm
  have right : φ w = identifyEnds n y := u.trans (identify_self n).symm
  have dis (z : V) (i : Fin 4) (r : φ w = identifyEnds n z) :
      Disjoint (Cluster.one G z).carrier (P i).carrier := by
    apply disjoint_singleton_left.mpr
    rintro ⟨v,i',e⟩
    exact k i (φ.injective (e.trans r.symm) ▸ i')
  apply Cluster.six (A := Cluster.one G x) (B := P 2) (C := P 3)
    (X := Cluster.one G y) (Y := P 0) (Z := P 1)
  · exact dis _ _ left
  · exact dis _ _ left
  · exact (pair (by decide)).1
  · exact dis _ _ right
  · exact dis _ _ right
  · exact (pair (by decide)).1
  · exact Cluster.linked_one n ⟨_,p⟩
  · exact ⟨dis _ _ left,h.port_adj n p left d0 (c 0)⟩
  · exact ⟨dis _ _ left,h.port_adj n p left d1 (c 1)⟩
  · exact Cluster.linked.symm ⟨dis _ _ right,h.port_adj n p right d2 (c 2)⟩
  · exact pair (by decide)
  · exact pair (by decide)
  · exact Cluster.linked.symm ⟨dis _ _ right,h.port_adj n p right d3 (c 3)⟩
  · exact pair (by decide)
  exact pair (by decide)

theorem MinorOf.complete_or_biclique (m : K.MinorOf G) (s : K.Complete) :
    ∀ [Finite V], G.ContainsSubdivision K ∨ G.ContainsMinor (biclique (Fin 3)) := by
  induction m with
  | sub h => intro _;exact .inl ⟨_,_,_,.refl,_,_,h⟩
  | @contract V E G x y e n p _ ih =>
    intro _
    rcases ih with ⟨_,_,L,r,φ,j,h⟩|q
    · obtain ⟨a,b⟩ := r.ports s
      by_cases k : {d | G.Inc (j d).val x}.Subsingleton ∨ {d | G.Inc (j d).val y}.Subsingleton
      · exact .inl (r.compose (h.uncontract_of_few a n p k))
      exact .inr (h.split_four a b n p k)
    exact .inr (.contract n p q)

theorem NoKuratowski.no_wagner [Finite V] (h : G.NoKuratowski) : G.NoWagner := by
  have u := (kuratowski_wagner_diff G).mp h
  refine ⟨fun c => ?_,u.2⟩
  exact (MinorOf.complete_or_biclique c Grid.k5_complete).elim u.1 u.2

theorem forbidden_equivalence [Finite V] (G : UGraph V E) : G.NoKuratowski ↔ G.NoWagner :=
  ⟨NoKuratowski.no_wagner,NoWagner.no_kuratowski⟩

theorem kuratowski [Finite V] [Finite E] (G : UGraph V E) : G.Kuratowski :=
  G.wagner.trans G.forbidden_equivalence.symm

end Xu.UGraph
