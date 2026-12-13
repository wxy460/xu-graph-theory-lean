import XuGraph.Chapter06.EdgeIndex
import XuGraph.Chapter05.DifferenceChain

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}

def EdgeProper (G : UGraph V E) (S : Set E) (c : E → Fin k) :=
  ∀ ⦃e⦄, e ∈ S → ∀ ⦃f⦄, f ∈ S → ∀ ⦃x⦄, G.Inc e x → G.Inc f x → c e = c f → e = f

def Missing (G : UGraph V E) (S : Set E) (c : E → Fin k) (x : V) (i : Fin k) :=
  ∀ ⦃e⦄, e ∈ S → G.Inc e x → c e ≠ i

def twoEdgeColors (S : Set E) (c : E → Fin k) (i j : Fin k) :=
  {e ∈ S | c e = i ∨ c e = j}

noncomputable def switchColors (c : E → Fin k) (i j : Fin k) (T : Set E) (e : E) :=
  if e ∈ T then Equiv.swap i j (c e) else c e

theorem edge_proper_univ : G.EdgeProper univ c ↔ G.EdgeColoring k c :=
  ⟨fun h _ _ ⟨d,_,u,v⟩ t => d (h trivial trivial u v t),
    fun h _ _ _ _ x u v => h.incident x u v⟩

theorem EdgeProper.mono (h : G.EdgeProper S c) (t : T ⊆ S) : G.EdgeProper T c :=
  fun _ a _ b => h (t a) (t b)

theorem EdgeProper.free (h : G.EdgeProper S c) (i : Fin k) :
    G.FreeEdges {e ∈ S | c e = i} :=
  fun _ u _ v _ a b => h u.1 v.1 a b (u.2.trans v.2.symm)

theorem EdgeProper.thin [Finite E] (h : G.EdgeProper S c) (d : i ≠ j) :
    Thin G (twoEdgeColors S c i j) := by
  apply thin_diff (h.free i) (h.free j)
  rintro e ⟨m,t|t⟩
  · exact mem_symmDiff.mpr (.inl ⟨⟨m,t⟩,fun a => d (t.symm.trans a.2)⟩)
  exact mem_symmDiff.mpr (.inr ⟨⟨m,t⟩,fun a => d (a.2.symm.trans t)⟩)

namespace BiTrail

theorem local_switch (w : Whole G (twoEdgeColors S c i j) p) (m : e ∈ S) (v : G.Inc e x) :
    switchColors c i j p.edgeSupport e =
      (if x ∈ p.vertices then Equiv.swap i j else Equiv.refl _) (c e) := by
  unfold switchColors
  split_ifs with a b b
  · rfl
  · exact (b (p.vertex_of_edge (ends := G.ends) (fun _ _ _ h => h) a v)).elim
  · exact (Equiv.swap_apply_of_ne_of_ne
      (fun h => a (w.2.2 x b e ⟨m,.inl h⟩ v)) (fun h => a (w.2.2 x b e ⟨m,.inr h⟩ v))).symm
  rfl

theorem exchange (w : Whole G (twoEdgeColors S c i j) p) (h : G.EdgeProper S c) :
    G.EdgeProper S (switchColors c i j p.edgeSupport) := by
  intro e m f n x u v t
  rw [local_switch w m u,local_switch w n v] at t
  exact h m n u v (Equiv.injective _ t)

theorem endpoint [Finite E] (l : G.Loopless) (h : G.EdgeProper S c)
    (w : Whole G (twoEdgeColors S c i j) p) (v : x ∈ p.vertices)
    (r : G.Missing S c x i ∨ G.Missing S c x j) : x = a ∨ x = b := by
  have f : (incidences G p.edgeSupport x).Subsingleton := by
    rintro e ⟨m,u⟩ g ⟨n,t⟩
    obtain ⟨s,d⟩ := w.2.1 m
    obtain ⟨q,z⟩ := w.2.1 n
    apply h s q u t
    rcases r with r|r
    · exact (d.resolve_left (r s u)).trans (z.resolve_left (r q t)).symm
    exact (d.resolve_right (r s u)).trans (z.resolve_right (r q t)).symm
  by_contra! q
  have c := trail_counts w.1 l x
  simp only [if_neg q.1.symm,if_neg q.2.symm] at c
  rw [p.first_tail] at v
  have n := List.count_pos_iff.mpr ((List.mem_cons.mp v).resolve_left q.1)
  have u := ncard_le_one_iff_subsingleton.mpr f
  omega

end BiTrail

end Xu.UGraph
