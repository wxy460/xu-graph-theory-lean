import XuGraph.Chapter06.ListKernel
import XuGraph.Chapter06.ListNumbers
import XuGraph.Chapter03.ChartrandHarary
import XuGraph.Chapter03.PlanarBounds
import XuGraph.Chapter05.HallOn
import XuGraph.Chapter01.Counting

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

variable [Finite V] [Finite E]

theorem Planar.bip_sparse (p : G.Planar) (s : G.Simple) (b : G.Bipartite) (A : Set E) :
    A.ncard ≤ 2 * {x | ∃ e ∈ A, G.Inc e x}.ncard := by
  rcases A.eq_empty_or_nonempty with z|n
  · simp [z]
  let H := Subgraph.edgeInduced G.Inc A n fun e =>
    by obtain ⟨⟨x,y⟩,m⟩ := Sym2.mk_surjective (G.ends e);exact ⟨x,by rw [Inc,← m];simp⟩
  let K := G.restrict H
  letI := Fintype.ofFinite H.verts
  letI := Fintype.ofFinite H.edges
  have a : K.Simple := restrict_simple s H
  change H.edges.ncard ≤ 2 * H.verts.ncard
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  change K.size ≤ 2 * K.order
  by_cases h : 3 ≤ K.order
  · obtain ⟨f,d⟩ := b.restriction H
    letI : Nontrivial H.verts := Fintype.one_lt_card_iff_nontrivial.mp
      ((show 1 < 3 by decide).trans_le h)
    have v := (p.restrict H).bipartite_edges a (K.bipartite_of_coloring f d) h
    exact (Nat.le_add_right _ _).trans v
  have u := K.size_bound a
  have m := Nat.mul_le_mul_left K.order (show K.order - 1 ≤ 1 by omega)
  omega

def Slots (G : UGraph V E) (k : ℕ) (f : E → V × Fin k) :=
  Function.Injective f ∧ ∀ e, G.Inc e (f e).1

def reserved (G : UGraph V E) (f : E → V × Fin k) (x y : V) :=
  ∃ e, G.ends e = s(x,y) ∧ (f e).1 = x

theorem slots_of_sparse (h : ∀ A : Set E, A.ncard ≤ k * {x | ∃ e ∈ A, G.Inc e x}.ncard) :
    ∃ f, G.Slots k f := by
  let R (e : E) (w : V × Fin k) := G.Inc e w.1
  have bound (A : Set E) (_ : A ⊆ univ) : A.ncard ≤ {w | ∃ e ∈ A, R e w}.ncard := by
    have q : {w | ∃ e ∈ A, R e w} = {x | ∃ e ∈ A, G.Inc e x} ×ˢ (univ : Set (Fin k)) := by
      ext a
      simp [R]
    rw [q,ncard_prod,ncard_univ,Nat.card_fin,mul_comm]
    exact h A
  obtain ⟨f,i,a⟩ := hall_on univ R bound
  exact ⟨fun e => f ⟨e,mem_univ _⟩,fun _ _ h => congrArg Subtype.val (i h),
    fun e => a ⟨e,mem_univ _⟩⟩

omit [Finite V] [Finite E] in
theorem Slots.orientation {f : E → V × Fin k} (c : G.Slots k f) (x y : V) (h : G.Adj x y) :
    G.reserved f x y ∨ G.reserved f y x := by
  obtain ⟨e,t⟩ := h
  have a := c.2 e
  rw [Inc,t,Sym2.mem_iff] at a
  exact a.imp (fun m => ⟨e,t,m⟩) (fun m => ⟨e,t.trans Sym2.eq_swap,m⟩)

omit [Finite V] [Finite E] in
theorem Slots.limit [Fintype V] {f : E → V × Fin k} (c : G.Slots k f) (x : V) :
    (Finset.univ.filter (G.reserved f x)).card ≤ k := by
  let S := Finset.univ.filter (G.reserved f x)
  have a (y : S) : ∃ e, G.ends e = s(x,y.val) ∧ (f e).1 = x :=
    (Finset.mem_filter.mp y.property).2
  choose g h j using a
  have t : Function.Injective (fun y : S => (f (g y)).2) := by
    intro y z e
    have u := c.1 (Prod.ext ((j y).trans (j z).symm) e)
    have r := h y
    rw [u,h] at r
    apply Subtype.ext
    rcases Sym2.eq_iff.mp r.symm with d|d
    · exact d.2
    exact d.2.trans d.1
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ t

omit [Finite E] in
theorem Slots.choose {f : E → V × Fin k} (c : G.Slots k f) (b : G.Bipartite) :
    G.ListColorable (k+1) := by
  letI := Fintype.ofFinite V
  obtain ⟨s,_,a⟩ := b
  exact ListPaint.kernel_lemma c.orientation
    (ListPaint.bip_kernel s fun x y d => a x y (by obtain ⟨e,h,_⟩ := d;exact ⟨e,h⟩))
    (fun x => Nat.lt_succ_of_le (c.limit x))

omit [Finite V] [Finite E] in
theorem Loopless.list_core (l : G.Loopless) : G.ListColorable k ↔ G.simpleCore.ListColorable k := by
  simp only [ListColorable,ListPaint.Choosable,ListPaint.Pick,G.simpleCore_adj,
    and_iff_left_of_imp (fun h => l.ne h)]

theorem Planar.bip_lists (p : G.Planar) (b : G.Bipartite) : G.chiList ≤ 3 := by
  obtain ⟨s,a,d⟩ := b
  have l : G.Loopless := (Sides.ofPart (p:=s) ⟨a,d⟩).no_loops
  have t : G.simpleCore.Bipartite :=
    ⟨s,a,fun x y h => d _ _ ((G.simpleCore_adj x y).mp h).1⟩
  obtain ⟨f,m⟩ := slots_of_sparse
    ((G.simpleCore_minor.planar p).bip_sparse G.simpleCore_simple t)
  exact l.list_le.mpr (l.list_core.mpr (m.choose t))

end Xu.UGraph
