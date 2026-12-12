import XuGraph.Chapter03.PlanarSimplePart
import XuGraph.Chapter03.MinimalNonplanar

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} (G : UGraph V E) (x : V) (n : ∃ v, v ≠ x)

abbrev offVertex := Subgraph.induced G.Inc {v | v ≠ x} n

abbrev dropVertex := G.restrict (G.offVertex x n)

theorem off_full : G.Full (G.offVertex x n) := fun _ a => a

theorem drop_adj (u v : {w // w ≠ x}) :
    (G.dropVertex x n).Adj u v ↔ G.Adj u.val v.val :=
  ⟨G.restrict_adj _ _ _,G.full_adj _ (G.off_full x n) _ _⟩

def smooth (a b : {w // w ≠ x}) := (G.dropVertex x n).addEdge a b

def bypass (W : Type*) (e : W) : V ↪ ({v // v ≠ x} ⊕ W) where
  toFun v := if h : v = x then .inr e else .inl ⟨v,h⟩
  inj' := by
    intro u v k
    dsimp only at k
    split at k <;> split at k
    · exact (by assumption : u = x).trans (by assumption : v = x).symm
    · contradiction
    · contradiction
    exact congrArg Subtype.val (Sum.inl.inj k)

theorem split_origin {a b : V} {e : E} (h : G.ends e = s(a,b)) :
    (G.splitEdge e).Adj (.inl a) (.inr ⟨e,rfl⟩) ∧
      (G.splitEdge e).Adj (.inl b) (.inr ⟨e,rfl⟩) := by
  have i : (G.splitEdge e).Adj (.inl (G.startAt e)) (.inr ⟨e,rfl⟩) :=
    ⟨.inr (⟨e,rfl⟩,false),rfl⟩
  have j : (G.splitEdge e).Adj (.inl (G.finishAt e)) (.inr ⟨e,rfl⟩) :=
    (G.splitEdge e).adj_symm ⟨.inr (⟨e,rfl⟩,true),rfl⟩
  rcases Sym2.eq_iff.mp ((G.at_pair e).trans h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨i,j⟩
  exact ⟨j,i⟩

theorem split_keeps {a b : V} {e d : E} (h : G.ends d = s(a,b)) (k : d ≠ e) :
    (G.splitEdge e).Adj (.inl a) (.inl b) := by
  refine ⟨.inl ⟨d,k⟩,?_⟩
  exact congrArg (Sym2.map (Sum.inl : V → V ⊕ ↥({e} : Set E))) ((G.at_pair d).trans h)

theorem planar_of_smooth (s : G.Simple) (a b : {w // w ≠ x})
    (c : ∀ y, G.Adj x y → y = a.val ∨ y = b.val) (p : (G.smooth x n a b).Planar) : G.Planar := by
  let H := G.smooth x n a b
  let i : ↥({none} : Set (Option (G.offVertex x n).edges)) := ⟨none,rfl⟩
  let φ := bypass x _ i
  have f : φ x = .inr i := dif_pos rfl
  have l (v : {w // w ≠ x}) : φ v.val = .inl v := dif_neg v.property
  have d : (H.splitEdge none).Adj (.inl a) (.inr i) ∧ (H.splitEdge none).Adj (.inl b) (.inr i) :=
    H.split_origin (e := none) rfl
  have k (y : V) (m : G.Adj x y) : (H.splitEdge none).Adj (φ y) (φ x) := by
    rw [f]
    rcases c y m with rfl|rfl
    · rw [l];exact d.1
    rw [l];exact d.2
  apply ((H.planar_splitEdge none).mpr p).of_adj s φ
  intro u v m
  by_cases r : u = x
  · subst u;exact (H.splitEdge none).adj_symm (k _ m)
  by_cases t : v = x
  · subst v;exact k _ (G.adj_symm m)
  let y : {w // w ≠ x} := ⟨u,r⟩
  let z : {w // w ≠ x} := ⟨v,t⟩
  obtain ⟨e,h⟩ := (G.drop_adj x n y z).mpr m
  change (H.splitEdge none).Adj (φ y.val) (φ z.val)
  rw [l,l]
  exact H.split_keeps (d := some e) h (by simp)

variable [Finite V] [Finite E]

theorem planar_of_isolated (s : G.Simple) (a : ∀ y, ¬G.Adj x y)
    (p : (G.dropVertex x n).Planar) : G.Planar := by
  let A : Set V := {x}
  let B : Set V := {y | y ≠ x}
  have h : G.PlanarOn B := planarOn_of_full _ (G.off_full x n) p
  have k : G.PlanarOn A := by
    let D := Subgraph.induced G.Inc A (singleton_nonempty _)
    haveI : Subsingleton D.verts := ⟨fun u v => Subtype.ext
      ((show u.val = x from u.property).trans (show v.val = x from v.property).symm)⟩
    letI := Fintype.ofFinite D.verts
    have t : (G.restrict D).order ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    exact planarOn_of_full D (fun _ m => m)
      (straight_four (restrict_simple s D) (t.trans (by decide))).planar
  have u : A ∪ B = univ := by ext y;by_cases m : y = x <;> simp [A,B,m]
  apply PlanarOn.whole
  rw [← u]
  apply k.join h (singleton_nonempty _) n (subsingleton_singleton.anti inter_subset_left)
  intro e _
  right
  intro y i
  change y ≠ x
  rintro rfl
  rw [Inc,← G.at_pair,Sym2.mem_iff] at i
  have m : G.Adj (G.startAt e) (G.finishAt e) := ⟨e,(G.at_pair e).symm⟩
  exact i.elim (fun b => a _ (b.symm ▸ m)) (fun b => a _ (b.symm ▸ G.adj_symm m))

end
end Xu.UGraph
