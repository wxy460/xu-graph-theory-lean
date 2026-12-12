import XuGraph.Chapter01.Graphs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Tutte

namespace Xu

namespace UGraph

variable {V E : Type*} (G : UGraph V E)

def Loopless := ∀ e, ¬ G.Loop e

def Matching (M : Set E) : Prop :=
  G.Loopless ∧ M.Nonempty ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬G.EdgeAdj e f

def Saturated (M : Set E) (x : V) := ∃ e ∈ M, G.Inc e x

def Saturates (M : Set E) (S : Set V) := ∀ x ∈ S, G.Saturated M x

def PerfectMatching (M : Set E) := G.Matching M ∧ G.Saturates M Set.univ

def MaximumMatching [Finite E] (M : Set E) :=
  G.Matching M ∧ ∀ N, G.Matching N → N.ncard ≤ M.ncard

def VertexCover (S : Set V) := G.Loopless ∧ Nonempty E ∧ S.Nonempty ∧
  ∀ e, ∃ x ∈ S, G.Inc e x

def MinimalCover (S : Set V) := Minimal G.VertexCover S

def MinimumCover [Finite V] (S : Set V) :=
  G.VertexCover S ∧ ∀ T, G.VertexCover T → S.ncard ≤ T.ncard

def Independent (S : Set V) :=
  G.Loopless ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def MaximalIndependent (S : Set V) := Maximal G.Independent S

def MaximumIndependent [Finite V] (S : Set V) :=
  G.Independent S ∧ ∀ T, G.Independent T → T.ncard ≤ S.ncard

theorem independent_iff_cover [Nonempty E] {S : Set V} (hn : S.Nonempty) :
    G.Independent S ↔ G.VertexCover Sᶜ := by
  constructor
  · rintro ⟨hl, _, hi⟩
    have meet (e : E) : ∃ x ∈ Sᶜ, G.Inc e x := by
      obtain ⟨x, y, he⟩ : ∃ x y, G.ends e = s(x, y) :=
        ⟨_, _, (G.ends e).out_eq.symm⟩
      by_cases h : x ∈ S
      · exact ⟨y, fun hy => hi x h y hy ⟨e, he⟩, by simp [Inc, he]⟩
      · exact ⟨x, h, by simp [Inc, he]⟩
    obtain ⟨e⟩ := ‹Nonempty E›
    obtain ⟨x, hx, _⟩ := meet e
    exact ⟨hl, ⟨e⟩, ⟨x,hx⟩, meet⟩
  · rintro ⟨hl, _, _, meet⟩
    refine ⟨hl, hn, ?_⟩
    rintro x hx y hy ⟨e, he⟩
    obtain ⟨z, hz, inc⟩ := meet e
    simp only [Inc, he, Sym2.mem_iff] at inc
    rcases inc with rfl | rfl
    · exact hz hx
    · exact hz hy

end UGraph

open Finset

theorem hall {X Y : Type*} [Finite X] [DecidableEq Y] (N : X → Finset Y) :
    (∃ f : X → Y, Function.Injective f ∧ ∀ x, f x ∈ N x) ↔
      ∀ S : Finset X, #S ≤ #(S.biUnion N) :=
  (all_card_le_biUnion_card_iff_existsInjective' N).symm

theorem marriage {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (N : X → Finset Y)
    (equal : Fintype.card X = Fintype.card Y) :
    (∃ f : X ≃ Y, ∀ x, f x ∈ N x) ↔ ∀ S : Finset X, #S ≤ #(S.biUnion N) := by
  rw [← hall]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, f.injective, hf⟩
  · rintro ⟨f, hi, hf⟩
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, equal⟩), hf⟩

theorem tutte_simple {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
    ∀ S : Set V, ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ S.ncard := by
  simp only [SimpleGraph.tutte, SimpleGraph.IsTutteViolator, not_lt]

end Xu
