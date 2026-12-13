import XuGraph.Chapter06.Chromatic

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {B : Set E}

def ColorsEdges (G : UGraph V E) (k : ℕ) (B : Set E) :=
  ∃ c : V → Fin k, ∀ e ∈ B, ∀ x y, G.ends e = s(x,y) → c x ≠ c y

theorem colors_univ : G.ColorsEdges k univ ↔ G.Colorable k := by
  constructor
  · rintro ⟨c,t⟩
    exact ⟨c,fun x y ⟨e,h⟩ => t e (mem_univ _) x y h⟩
  rintro ⟨c,p⟩
  exact ⟨c, fun e _ x y h => p x y ⟨e,h⟩⟩

theorem restrict_endpoints (G : UGraph V E) (H : Subgraph G.Inc)
    (e : H.edges) (x y : H.verts) :
    (G.restrict H).ends e = s(x,y) ↔ G.ends e.val = s(x.val,y.val) := by
  rw [← G.restrict_ends H e]
  obtain ⟨⟨u,v⟩,q⟩ := Sym2.mk_surjective ((G.restrict H).ends e)
  change s(u,v) = _ at q
  rw [← q,Sym2.map_mk,Sym2.eq_iff,Sym2.eq_iff]
  simp only [Subtype.ext_iff]

theorem colors_restrict (H : Subgraph G.Inc) :
    (G.restrict H).Colorable k ↔ G.ColorsEdges k H.edges := by
  constructor
  · rintro ⟨c,p⟩
    obtain ⟨v,u⟩ := H.nonempty
    refine ⟨fun x => if h : x ∈ H.verts then c ⟨x,h⟩ else c ⟨v,u⟩,?_⟩
    intro e m x y t
    have a : x ∈ H.verts := H.closed m (by simp [Inc,t])
    have b : y ∈ H.verts := H.closed m (by simp [Inc,t])
    simp only [dif_pos a,dif_pos b]
    exact p _ _ ⟨⟨e,m⟩,(G.restrict_endpoints H _ _ _).mpr t⟩
  rintro ⟨c,p⟩
  exact ⟨fun u => c u.val,fun x y ⟨e,t⟩ =>
    p e.val e.property _ _ ((G.restrict_endpoints H e x y).mp t)⟩

structure Critical (G : UGraph V E) (k : ℕ) : Prop where
  two : 2 ≤ k
  value : G.HasChromaticNumber k
  smaller : ∀ H : Subgraph G.Inc, H.Proper → (G.restrict H).Colorable (k-1)

theorem Critical.no (h : G.Critical k) : ¬ G.Colorable (k-1) := by
  intro m
  have := h.value.2 m
  have := h.two
  omega

theorem Critical.nontrivial (h : G.Critical k) : Nontrivial V := by
  by_contra! t
  have l := Colorable.loopless h.value.1
  have z : G.Colorable 1 := ⟨fun _ => 0,fun x y a => (l.ne a (Subsingleton.elim x y)).elim⟩
  exact (Nat.not_le.mpr h.two) (h.value.2 z)

theorem Critical.nonempty (h : G.Critical k) : Nonempty E := by
  by_contra! e
  exact (Nat.not_le.mpr h.two) (h.value.2 (chi_one.mpr e).1)

theorem Critical.omit (h : G.Critical k) (e : E) :
    G.ColorsEdges (k-1) ({e}ᶜ) := by
  let H := Subgraph.deleteEdges G.Inc {e} G.vertices
  have m : H.edges ≠ univ := fun r => (show e ∉ H.edges from fun t => t rfl) (r ▸ mem_univ _)
  exact (colors_restrict H).mp (h.smaller _ (.inr m))

theorem Critical.simple (h : G.Critical k) : G.Simple := by
  refine ⟨(Colorable.loopless h.value.1),?_⟩
  intro e f r
  by_contra d
  obtain ⟨c,p⟩ := h.omit e
  apply h.no
  refine ⟨c,?_⟩
  rintro x y ⟨a,t⟩
  by_cases b : a = e
  · subst a
    exact p f (Ne.symm d) x y (r.symm.trans t)
  exact p a b _ _ t

theorem Critical.of_edges (t : 2 ≤ k) (p : G.HasChromaticNumber k)
    (n : G.NoIsolates) (s : ∀ e : E, G.ColorsEdges (k-1) ({e}ᶜ)) :
    G.Critical k := by
  refine ⟨t,p,?_⟩
  intro H j
  have a : H.edges ≠ univ := by
    intro r
    apply j.resolve_right (not_not.mpr r)
    apply eq_univ_of_forall
    intro x
    obtain ⟨e,u⟩ := n x
    exact H.closed (r ▸ mem_univ e) u
  obtain ⟨e,_,q⟩ := exists_of_ssubset (ssubset_univ_iff.mpr a)
  obtain ⟨c,m⟩ := s e
  exact (colors_restrict H).mpr ⟨c,fun f i => m f fun d => q ((show f = e from d) ▸ i)⟩

theorem Critical.iff_smaller [Finite V] :
    G.Critical k ↔ 2 ≤ k ∧ G.HasChromaticNumber k ∧
      ∀ H : Subgraph G.Inc, H.Proper → (G.restrict H).chi < k := by
  refine ⟨fun h => ⟨h.two,h.value,fun H p => ?_⟩,?_⟩
  · have a := h.smaller H p
    have := a.loopless.chi_le.mpr a
    have := h.two
    omega
  rintro ⟨t,h,u⟩
  exact ⟨t,h,fun H p => ((Colorable.loopless h.1).restrict H).chi_le.mp
    (Nat.le_sub_one_of_lt (u H p))⟩

theorem HasChromaticNumber.critical [Finite E] (h : G.HasChromaticNumber k) (t : 2 ≤ k) :
    ∃ H : Subgraph G.Inc, (G.restrict H).Critical k := by
  let bad := {B : Set E | ¬ G.ColorsEdges (k-1) B}
  have q : bad.Nonempty := by
    refine ⟨univ,fun a => ?_⟩
    have := h.2 (colors_univ.mp a)
    omega
  obtain ⟨B,m,u⟩ := (toFinite bad).exists_minimal q
  have ne : B.Nonempty := by
    by_contra! n
    exact m ⟨fun _ => ⟨0,by omega⟩,fun e i => (by rw [n] at i;contradiction)⟩
  let H := Subgraph.edgeInduced G.Inc B ne (fun e => ⟨_,(G.ends e).out_fst_mem⟩)
  have p : (G.restrict H).HasChromaticNumber k := by
    refine ⟨Colorable.restrict h.1 H,?_⟩
    intro i a
    by_contra! r
    exact m ((colors_restrict H).mp (Colorable.mono a (Nat.le_sub_one_of_lt r)))
  have n : (G.restrict H).NoIsolates := by
    rintro ⟨x,e,i,b⟩
    let f : H.edges := ⟨e,i⟩
    have a : x ∈ ((G.restrict H).ends f).map Subtype.val := by
      rw [G.restrict_ends]
      exact b
    obtain ⟨v,z,rfl⟩ := Sym2.mem_map.mp a
    exact ⟨f,z⟩
  refine ⟨H,Critical.of_edges t p n ?_⟩
  intro e
  have a : G.ColorsEdges (k-1) (B \ {e.val}) := by
    by_contra d
    exact (u (show B \ {e.val} ∈ bad from d) diff_subset e.property).2 rfl
  obtain ⟨c,r⟩ := a
  exact ⟨fun v => c v.val,fun f i x y j => r f.val
    ⟨f.property,fun a => i (Subtype.ext a)⟩ _ _ ((G.restrict_endpoints H _ _ _).mp j)⟩

end Xu.UGraph
