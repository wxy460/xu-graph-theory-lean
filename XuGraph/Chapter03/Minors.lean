import XuGraph.Chapter03.EdgeContraction
import XuGraph.Chapter03.KuratowskiSmall

namespace Xu.UGraph
open Set
universe u v w t
variable {V : Type u} {E : Type v} {W : Type w} {F : Type t}
  {G : UGraph V E} {H : UGraph W F} {A B : Type*} {K : UGraph A B}

inductive MinorOf (H : UGraph W F) : {V : Type u} → {E : Type v} → UGraph V E → Prop
  | sub {V : Type u} {E : Type v} {G : UGraph V E} {φ : W ↪ V} {j : F ↪ E}
      (h : H.Preserves G φ j) : MinorOf H G
  | contract {V : Type u} {E : Type v} {G : UGraph V E} {x y : V} {e : E}
      (n : x ≠ y) (p : G.ends e = s(x,y))
      (m : MinorOf H (G.contractEdge e n p)) : MinorOf H G

def ContainsMinor (G : UGraph V E) (H : UGraph W F) := H.MinorOf G

theorem MinorOf.refl (G : UGraph V E) : G.MinorOf G :=
  .sub (φ := Function.Embedding.refl _) (j := Function.Embedding.refl _)
    (by intro e; rw [← G.at_pair];exact G.at_pair e)

theorem Preserves.trans {φ : A ↪ W} {j : B ↪ F} {ψ : W ↪ V} {k : F ↪ E}
    (a : K.Preserves H φ j) (b : H.Preserves G ψ k) :
    K.Preserves G (φ.trans ψ) (j.trans k) := by
  intro e
  have d := congrArg (Sym2.map ψ) (a e)
  rw [Sym2.map_map,b] at d
  exact d

def skipMap (φ : W ↪ V) (x : W) : {u // u ≠ x} ↪ {v // v ≠ φ x} :=
  ⟨fun u => ⟨φ u.val,φ.injective.ne u.property⟩,
    fun _ _ h => Subtype.ext (φ.injective (congrArg Subtype.val h))⟩

theorem Preserves.edge {φ : W ↪ V} {j : F ↪ E} (a : H.Preserves G φ j)
    {x y : W} {f : F} (p : H.ends f = s(x,y)) : G.ends (j f) = s(φ x,φ y) := by
  rw [← a,p,Sym2.map_mk]

theorem Preserves.contract {φ : W ↪ V} {j : F ↪ E} (a : H.Preserves G φ j)
    {x y : W} {f : F} (n : x ≠ y) (p : H.ends f = s(x,y)) :
    (H.contractEdge f n p).Preserves (G.contractEdge (j f) (φ.injective.ne n) (a.edge p))
      (skipMap φ y) (skipMap j f) := by
  intro d
  change Sym2.map (skipMap φ y) (Sym2.map (identifyEnds n) (H.ends d.val)) =
    Sym2.map (identifyEnds (φ.injective.ne n)) (G.ends (j d.val))
  rw [← a,Sym2.map_map,Sym2.map_map]
  congr 1
  funext u
  simp only [Function.comp_apply]
  by_cases b : u = y
  · subst u;rw [identify_self,identify_self];rfl
  rw [identify_other n b,identify_other _ (φ.injective.ne b)]
  rfl

theorem MinorOf.lift (m : K.MinorOf H) {φ : W ↪ V} {j : F ↪ E}
    (a : H.Preserves G φ j) : K.MinorOf G := by
  induction m generalizing V E with
  | sub h => exact .sub (h.trans a)
  | contract n p _ ih => exact .contract (φ.injective.ne n) (a.edge p) (ih (a.contract n p))

theorem MinorOf.trans (m : K.MinorOf H) (r : H.MinorOf G) : K.MinorOf G := by
  induction r with
  | sub h => exact m.lift h
  | contract n p _ ih => exact .contract n p ih

theorem MinorOf.planar (m : H.MinorOf G) : ∀ [Finite V] [Finite E], G.Planar → H.Planar := by
  induction m with
  | sub h => exact fun p => ⟨p.some.pull h⟩
  | contract n i _ ih => exact fun p => ih (p.contract n i)

theorem Planar.minor [Finite V] [Finite E] (p : G.Planar) (m : G.ContainsMinor H) :
    H.Planar := MinorOf.planar m p

theorem MinorOf.restrict (G : UGraph V E) (J : Subgraph G.Inc) : (G.restrict J).MinorOf G :=
  .sub (φ := Function.Embedding.subtype _) (j := Function.Embedding.subtype _) (G.restrict_ends J)

theorem MinorOf.iso (p : H.Isomorphic G) : H.MinorOf G := by
  obtain ⟨d⟩ := p
  exact .sub (φ := d.vertex.toEmbedding) (j := d.edge.toEmbedding) (fun e => (d.map_ends e).symm)

def NoWagner (G : UGraph V E) := ¬ G.ContainsMinor (Grid.graph Grid.k5E) ∧
    ¬ G.ContainsMinor (biclique (Fin 3))

def Wagner (G : UGraph V E) := G.Planar ↔ G.NoWagner

theorem Planar.no_wagner [Finite V] [Finite E] (p : G.Planar) : G.NoWagner :=
  ⟨fun a => nonplanar_complete_five Grid.k5_complete (by decide) (p.minor a),
    fun a => nonplanar_biclique_three (p.minor a)⟩

end Xu.UGraph
