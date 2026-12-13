import XuGraph.Chapter06.Color
import XuGraph.Chapter05.IndependentValues
import XuGraph.Chapter05.BipartiteIndependence

namespace Xu.UGraph
open Set
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}

def colorClass (c : V → Fin k) (i : Fin k) : Set V := {x | c x = i}

def chi (G : UGraph V E) := sInf {k | G.Colorable k}

theorem Proper.loopless {c : V → Fin k} (p : G.Proper k c) : G.Loopless := by
  intro e h
  obtain ⟨⟨x,y⟩,q⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at q
  rw [Loop,← q,Sym2.mk_isDiag_iff] at h
  exact p x y ⟨e,q.symm⟩ (congrArg c h)

theorem proper_iff_classes {c : V → Fin k} :
    G.Proper k c ↔ ∀ i, colorClass c i = ∅ ∨ G.Independent (colorClass c i) := by
  constructor
  · intro p i
    rcases eq_empty_or_nonempty (colorClass c i) with a|a
    · exact .inl a
    exact .inr ⟨p.loopless,a,fun x hx y hy e =>
      p _ _ e ((show c x = i from hx).trans (Eq.symm hy))⟩
  intro t x y a h
  rcases t (c y) with z|j
  · exact (Set.nonempty_iff_ne_empty.mp (show (colorClass c (c y)).Nonempty from ⟨y,rfl⟩)) z
  exact j.2.2 x h y rfl a

theorem Colorable.loopless (h : G.Colorable k) : G.Loopless :=
  h.elim fun _ p => p.loopless

theorem Colorable.positive (h : G.Colorable k) : 0 < k := by
  obtain ⟨v⟩ := G.vertices
  obtain ⟨c,_⟩ := h
  exact (c v).pos

theorem Colorable.mono (h : G.Colorable k) (le : k ≤ m) : G.Colorable m := by
  obtain ⟨c,p⟩ := h
  exact ⟨fun v => (c v).castLE le,fun x y a e =>
    p x y a (Fin.ext (congrArg (@Fin.val m) e))⟩

theorem Colorable.restrict (h : G.Colorable k) (H : Subgraph G.Inc) :
    (G.restrict H).Colorable k := by
  obtain ⟨c,p⟩ := h
  exact ⟨fun v => c v.val, fun x y a => p _ _ (G.restrict_adj H x y a)⟩

theorem Colorable.pull {D : UGraph W F} (h : G.Colorable k)
    (f : W → V) (a : ∀ ⦃x y⦄, D.Adj x y → G.Adj (f x) (f y)) : D.Colorable k := by
  obtain ⟨c,p⟩ := h
  exact ⟨c ∘ f,fun _ _ e => p _ _ (a e)⟩

theorem Loopless.colorable (l : G.Loopless) : G.Colorable k ↔ G.reduced.Colorable k := by
  constructor
  · rintro ⟨c,p⟩
    exact ⟨.mk c fun h => p _ _ h.2⟩
  rintro ⟨c⟩
  exact ⟨c,fun _ _ a => c.valid (l.adj_iff.mpr a)⟩

theorem Loopless.reduced_color [Nonempty V] (l : G.Loopless) :
    G.Colorable k ↔ (asGraph G.reduced).Colorable k := by
  simp only [Colorable,Proper,asGraph_adj,l.adj_iff]

theorem Loopless.order_colorable [Fintype V] (l : G.Loopless) : G.Colorable G.order :=
  l.colorable.mpr G.reduced.colorable_of_fintype

theorem exists_colorable_iff [Finite V] : (∃ k, G.Colorable k) ↔ G.Loopless := by
  letI := Fintype.ofFinite V
  exact ⟨fun ⟨_,h⟩ => h.loopless,fun l => ⟨_,l.order_colorable⟩⟩

theorem Loopless.chi_spec [Finite V] (l : G.Loopless) : G.HasChromaticNumber G.chi := by
  have n : {k | G.Colorable k}.Nonempty := exists_colorable_iff.mpr l
  exact ⟨Nat.sInf_mem n,fun _ h => Nat.sInf_le h⟩

theorem HasChromaticNumber.unique (t : G.HasChromaticNumber k) : G.chi = k :=
  (Nat.sInf_le t.1).antisymm (t.2 (Nat.sInf_mem ⟨k,t.1⟩))

theorem HasChromaticNumber.iff_colorable (t : G.HasChromaticNumber k) :
    G.Colorable m ↔ k ≤ m := ⟨fun a => t.2 a,fun h => Colorable.mono t.1 h⟩

theorem HasChromaticNumber.pos (t : G.HasChromaticNumber k) : 0 < k :=
  Colorable.positive t.1

theorem Loopless.chi_le [Finite V] (l : G.Loopless) : G.chi ≤ k ↔ G.Colorable k :=
  l.chi_spec.iff_colorable.symm

theorem Loopless.chi_reduced (l : G.Loopless) :
    G.HasChromaticNumber k ↔ G.reduced.chromaticNumber = k := by
  rw [le_antisymm_iff,SimpleGraph.chromaticNumber_le_iff_colorable,
    SimpleGraph.le_chromaticNumber_iff_colorable,← l.colorable]
  exact and_congr_right fun _ => ⟨fun t m h => t (l.colorable.mpr h),
    fun t m h => t m (l.colorable.mp h)⟩

theorem HasChromaticNumber.onto (t : G.HasChromaticNumber k) {c : V → Fin k}
    (p : G.Proper k c) : Function.Surjective c := by
  have l := p.loopless
  exact (SimpleGraph.chromaticNumber_eq_iff_forall_surjective (l.colorable.mp t.1)).mp
    (l.chi_reduced.mp t) (.mk c fun h => p _ _ h.2)

theorem HasChromaticNumber.classes (t : G.HasChromaticNumber k) {c : V → Fin k}
    (p : G.Proper k c) (i : Fin k) : G.Independent (colorClass c i) :=
  (proper_iff_classes.mp p i).resolve_left (Set.nonempty_iff_ne_empty.mp (t.onto p i))

theorem has_chi_succ : G.HasChromaticNumber (k+1) ↔ G.Colorable (k+1) ∧ ¬ G.Colorable k := by
  refine ⟨fun p => ⟨p.1,fun h => (Nat.not_succ_le_self k) (p.2 h)⟩,?_⟩
  rintro ⟨h,n⟩
  exact ⟨h,fun m c => Nat.lt_of_not_ge fun le => n (Colorable.mono c le)⟩

theorem chi_one : G.HasChromaticNumber 1 ↔ G.Edgeless := by
  constructor
  · rintro ⟨⟨f,h⟩,_⟩
    exact ⟨fun e => h _ _ ⟨e,(G.ends e).out_eq.symm⟩ (Subsingleton.elim _ _)⟩
  intro e
  exact ⟨⟨fun _ => 0,fun _ _ ⟨a,_⟩ => (e.false a).elim⟩,fun _ h => Colorable.positive h⟩

theorem colorable_two : G.Colorable 2 ↔ ¬Chain.HasOddCycle G.step := by
  cases subsingleton_or_nontrivial V with
  | inr nt =>
    rw [show (¬ Chain.HasOddCycle G.step) ↔ G.Bipartite from
      (and_iff_right nt).symm.trans G.bipartite_iff_no_odd.symm]
    constructor
    · rintro ⟨c,p⟩
      exact G.bipartite_of_coloring (finTwoEquiv ∘ c)
        fun _ _ e h => p _ _ e (finTwoEquiv.injective h)
    rintro ⟨f,_,p⟩
    exact ⟨finTwoEquiv.symm ∘ f,fun _ _ e h => p _ _ e (finTwoEquiv.symm.injective h)⟩
  | inl sub =>
    constructor
    · rintro ⟨c,p⟩
      exact Chain.no_odd_of_coloring (finTwoEquiv ∘ c)
        fun e _ _ a h => p _ _ ⟨e,a⟩ (finTwoEquiv.injective h)
    intro no
    refine ⟨fun _ => 0,?_⟩
    rintro x y ⟨e,adj⟩
    obtain rfl := Subsingleton.elim x y
    exact (no ⟨x,.cons e adj (.nil x),by simp [Chain.OddCycle,Chain.IsCycle,Chain.Trail,
      Chain.length,Chain.edges,Chain.vertices]⟩).elim

theorem chi_two : G.HasChromaticNumber 2 ↔ Nonempty E ∧ G.Bipartite := by
  constructor
  · intro h
    obtain ⟨c,p⟩ := show G.Colorable 2 from h.1
    refine ⟨?_,?_⟩
    · by_contra! t
      have z : G.HasChromaticNumber 1 := chi_one.mpr t
      exact (by decide : ¬2 ≤ 1) (h.2 z.1)
    exact ⟨finTwoEquiv ∘ c,fun i => by
      obtain ⟨x,hx⟩ := h.onto p (finTwoEquiv.symm i)
      exact ⟨x,by simp [hx]⟩,fun _ _ a e => p _ _ a (finTwoEquiv.injective e)⟩
  rintro ⟨⟨a⟩,h⟩
  refine has_chi_succ.mpr ⟨colorable_two.mpr (G.no_odd_of_bipartite h),?_⟩
  rintro ⟨c,p⟩
  exact p _ _ ⟨a,(G.ends a).out_eq.symm⟩ (Subsingleton.elim _ _)

theorem HasChromaticNumber.three (t : G.HasChromaticNumber k) :
    3 ≤ k ↔ Chain.HasOddCycle G.step := by
  rw [show 3 ≤ k ↔ ¬ k ≤ 2 by omega,← t.iff_colorable, colorable_two, not_not]

theorem chi_order [Fintype V] (s : G.Simple) :
    G.HasChromaticNumber G.order ↔ G.Complete := by
  have l : G.Loopless := s.1
  rw [l.chi_reduced,order,SimpleGraph.chromaticNumber_eq_card_iff]
  refine ⟨fun h => ⟨s,fun x y d => l.adj_iff.mp (by rw [h];exact d)⟩,fun h => ?_⟩
  ext x y
  exact l.adj_iff.trans ⟨l.ne,h.2 x y⟩

end
end Xu.UGraph
