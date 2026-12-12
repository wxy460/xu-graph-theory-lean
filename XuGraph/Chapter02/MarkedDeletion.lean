import XuGraph.Chapter02.TreeDistances
import Mathlib.GroupTheory.Perm.Basic

namespace Xu.UGraph
variable {V E I : Type*} {G : UGraph V E} {H : UGraph V I} {x : V}

theorem delete_adj (G : UGraph V E) (n : ({x}ᶜ : Set V).Nonempty) (u v : ↥({x}ᶜ : Set V)) :
    (G.deletePoint x n).Adj u v ↔ G.Adj u.val v.val :=
  ⟨G.restrict_adj (Subgraph.induced G.Inc {x}ᶜ n) u v,
    G.full_adj (Subgraph.induced G.Inc {x}ᶜ n) (fun _ h => h) u v⟩

theorem marked_iso (s : G.Simple) (t : H.Simple) (n : ({x}ᶜ : Set V).Nonempty)
    (p : (G.deletePoint x n).Iso (H.deletePoint x n))
    (marks : ∀ u : ↥({x}ᶜ : Set V), G.Adj x u.val ↔ H.Adj x (p.vertex u).val) :
    G.Isomorphic H := by
  classical
  let f : Equiv.Perm ↥({x}ᶜ : Set V) := p.vertex
  let F := Equiv.Perm.ofSubtype (p := (· ∈ ({x}ᶜ : Set V))) f
  have fixed : F x = x := Equiv.Perm.ofSubtype_apply_of_not_mem f (fun h => h rfl)
  have moved {v} (h : v ≠ x) : F v = (p.vertex ⟨v,h⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem f h
  have inc (v) : G.Adj x v ↔ H.Adj (F x) (F v) := by
    rw [fixed]
    by_cases e : v = x
    · subst v
      rw [fixed]
      exact iff_of_false ((G.toSimpleGraph s).loopless.irrefl x)
        ((H.toSimpleGraph t).loopless.irrefl x)
    rw [moved e]
    exact marks ⟨v,e⟩
  apply (iso_iff s.2 t.2).mpr
  refine ⟨F,fun u v => ?_⟩
  by_cases l : u = x
  · subst u;exact inc v
  by_cases r : v = x
  · subst v
    exact ⟨fun a => H.adj_symm ((inc _).mp (G.adj_symm a)),
      fun a => G.adj_symm ((inc _).mpr (H.adj_symm a))⟩
  rw [moved l,moved r]
  exact (G.delete_adj n ⟨u,l⟩ ⟨v,r⟩).symm.trans
    ((p.adj _ _).trans (H.delete_adj n _ _))

theorem marked_diameter (s : G.Tree) (t : H.Tree) (n : ({x}ᶜ : Set V).Nonempty)
    (p : (G.deletePoint x n).Iso (H.deletePoint x n))
    (marks : ∀ u : ↥({x}ᶜ : Set V), G.Adj x u.val ↔ H.Adj x (p.vertex u).val) :
    G.diameter = H.diameter :=
  iso_diameter (marked_iso (G.forest_simple s.2) (H.forest_simple t.2) n p marks)

end Xu.UGraph
