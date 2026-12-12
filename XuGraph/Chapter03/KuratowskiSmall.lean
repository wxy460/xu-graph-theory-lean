import XuGraph.Chapter03.ForestPlanar
import XuGraph.Chapter03.PetersenSubdivision

namespace Xu.UGraph
universe u v w
variable {V : Type u} {E F : Type v} {G : UGraph V E} {H : UGraph V F}

theorem Spans.contains {A B : Type w} {L : UGraph A B}
    (q : G.Spans H) (p : G.ContainsSubdivision L) : H.ContainsSubdivision L := by
  obtain ⟨j,b⟩ := q
  obtain ⟨C,D,K,t,φ,i,h⟩ := p
  exact ⟨C,D,K,t,φ,i.trans j,fun e => (h e).trans (b _).symm⟩

theorem NoKuratowski.spans (n : H.NoKuratowski) (s : G.Spans H) : G.NoKuratowski :=
  ⟨fun a => n.1 (s.contains a),fun a => n.2 (s.contains a)⟩

theorem ContainsSubdivision.of_restrict {A B : Type w} {L : UGraph A B} {J : Subgraph G.Inc}
    (p : (G.restrict J).ContainsSubdivision L) : G.ContainsSubdivision L := by
  obtain ⟨C,D,K,t,φ,i,h⟩ := p
  refine ⟨C,D,K,t,φ.trans (Function.Embedding.subtype _),
    i.trans (Function.Embedding.subtype _),fun e => ?_⟩
  have r := congrArg (Sym2.map Subtype.val) (h e)
  rw [Sym2.map_map,G.restrict_ends] at r
  exact r

theorem NoKuratowski.restrict (n : G.NoKuratowski) (J : Subgraph G.Inc) :
    (G.restrict J).NoKuratowski :=
  ⟨fun a => n.1 a.of_restrict,fun a => n.2 a.of_restrict⟩

variable [Fintype V] [Fintype E]

theorem kuratowski_five (m : G.order ≤ 5) : G.Kuratowski := by
  refine ⟨Planar.no_kuratowski,fun n => ?_⟩
  by_contra h
  obtain ⟨F,H,t,s,i,q⟩ := Nonplanar.simple_part h
  letI := Fintype.ofFinite F
  rcases (show H.order ≤ 5 from m).eq_or_lt with k|k
  · exact (n.spans i).1 (contains_complete_five (five_nonplanar_complete s q k) k)
  exact q (planar_small_order k)

theorem kuratowski_reduction (k : ∀ (W : Type u) (F : Type v) (L : UGraph W F)
    [Fintype W] [Fintype F], 6 ≤ L.order → L.Simple → L.Connected → L.Kuratowski) : G.Kuratowski := by
  classical
  refine ⟨Planar.no_kuratowski,fun n => ?_⟩
  apply planar_iff_simple_parts.mpr
  intro F H i s j
  apply H.planar_iff_components.mpr
  intro x
  let B := H.component x
  letI := Fintype.ofFinite B.verts
  letI := Fintype.ofFinite B.edges
  have d : (H.restrict B).NoKuratowski := (n.spans j).restrict B
  rcases le_or_gt (H.restrict B).order 5 with a|a
  · exact (kuratowski_five a).mpr d
  exact (k _ _ _ a (restrict_simple s B) (H.component_connected x)).mpr d

end Xu.UGraph
