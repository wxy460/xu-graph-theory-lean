import XuGraph.Chapter06.CriticalColor
import XuGraph.Chapter04.StrongOrientation
import Mathlib.Algebra.Group.Fin.Basic

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {S T : Set V} {c b : V → Fin k}

def ProperOn (G : UGraph V E) (S : Set V) (c : V → Fin k) :=
  ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

def Paintable (G : UGraph V E) (k : ℕ) (S : Set V) := ∃ c : V → Fin k, G.ProperOn S c

theorem ProperOn.mono (p : G.ProperOn S c) (h : T ⊆ S) : G.ProperOn T c :=
  fun _ u _ v => p _ (h u) _ (h v)

theorem paintable_univ : G.Paintable k univ ↔ G.Colorable k := by
  simp [Paintable,ProperOn,Colorable,Proper]

theorem paintable_iff (n : S.Nonempty) :
    G.Paintable k S ↔ (G.restrict (.induced G.Inc S n)).Colorable k := by
  rw [colors_restrict]
  refine exists_congr fun f => ⟨?_,?_⟩
  · intro p e m x y q
    exact p x (m x (by simp [Inc,q])) y (m y (by simp [Inc,q])) ⟨e,q⟩
  rintro p x u y v ⟨e,r⟩
  refine p e ?_ x y r
  intro z m
  rw [Inc,r,Sym2.mem_iff] at m
  exact m.elim (fun a => a.symm ▸ u) (fun a => a.symm ▸ v)

theorem Critical.paint (h : G.Critical k) (q : S ≠ univ) : G.Paintable (k-1) S := by
  rcases eq_empty_or_nonempty S with r|r
  · have := h.two
    exact ⟨fun _ => ⟨0,by omega⟩,by simp [ProperOn,r]⟩
  exact (paintable_iff r).mpr (h.smaller _ (.inl q))

theorem Critical.incident (h : G.Critical k) : G.NoIsolates := by
  intro v
  by_contra! a
  obtain ⟨c,p⟩ := h.paint (S := {v}ᶜ) (by simp)
  apply h.no
  refine ⟨c,?_⟩
  rintro x y ⟨e,r⟩
  exact p x (fun m => a e (by rw [Inc,r,Sym2.mem_iff];exact .inl (Eq.symm m)))
    y (fun m => a e (by rw [Inc,r,Sym2.mem_iff];exact .inr (Eq.symm m))) ⟨e,r⟩

def CompatibleColors (G : UGraph V E) (S : Set V) (c b : V → Fin k) (i j : Fin k) :=
  ∀ x ∈ S, ∀ y ∉ S, c x = i → b y = j → ¬ G.Adj x y

theorem color_shift [Fintype E] (c b : V → Fin k) (a : (G.cutFin S).card < k) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, G.CompatibleColors S c b i (σ i) := by
  letI : NeZero k := ⟨by omega⟩
  have ends (e : G.cutFin S) : ∃ p : V × V,
      p.1 ∈ S ∧ p.2 ∉ S ∧ G.ends e.val = s(p.1,p.2) := by
    obtain ⟨x,u,y,v,t⟩ := G.mem_cutFin.mp e.property
    exact ⟨(x,y),u,v,t⟩
  choose f d using ends
  let bad (e : G.cutFin S) := b (f e).2 - c (f e).1
  have j : ¬ Function.Surjective bad := by
    intro s
    have t := Fintype.card_le_of_surjective _ s
    rw [Fintype.card_fin,Fintype.card_coe] at t
    exact a.not_ge t
  unfold Function.Surjective at j
  push Not at j
  obtain ⟨r,w⟩ := j
  refine ⟨Equiv.addLeft r,?_⟩
  rintro i x u y v m l ⟨e,t⟩
  let z : G.cutFin S := ⟨e,G.mem_cutFin.mpr ⟨x,u,y,v,t⟩⟩
  have q := d z
  apply w z
  rcases Sym2.eq_iff.mp (q.2.2.symm.trans t) with g|g
  · change b (f z).2 - c (f z).1 = r
    rw [g.1,g.2,m,l]
    exact add_sub_cancel_right r i
  exact (v (g.1 ▸ q.1)).elim

theorem combine_colors (p : G.ProperOn S c) (q : G.ProperOn Sᶜ b)
    (σ : Equiv.Perm (Fin k)) (m : ∀ i, G.CompatibleColors S c b i (σ i)) : G.Colorable k := by
  refine ⟨fun x => if x ∈ S then σ (c x) else b x,?_⟩
  intro x y a
  by_cases u : x ∈ S <;> by_cases v : y ∈ S <;> simp only [if_pos,if_neg,u,v,not_false_eq_true]
  · exact fun h => p _ u _ v a (σ.injective h)
  · exact fun h => m _ _ u _ v rfl h.symm a
  · exact fun h => m _ _ v _ u rfl h (G.adj_symm a)
  exact q x u y v a

theorem Critical.edge_bound [Fintype E] (h : G.Critical k) : k-1 ≤ G.edgeConnectivity := by
  letI := h.nontrivial
  apply G.k_edge_iff.mpr
  intro S n m
  by_contra! a
  obtain ⟨c,p⟩ := h.paint (S := S) (fun a => by simp [a] at m)
  obtain ⟨b,q⟩ := h.paint (S := Sᶜ) (by simpa using n.ne_empty)
  obtain ⟨σ,j⟩ := color_shift c b a
  exact h.no (combine_colors p q σ j)

theorem Critical.degree_bound [Fintype V] [Fintype E] [DecidableEq V] (h : G.Critical k) :
    k-1 ≤ G.minDegree := h.edge_bound.trans G.whitney_bounds.2

end Xu.UGraph
