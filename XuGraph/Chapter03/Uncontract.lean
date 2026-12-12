import XuGraph.Chapter03.Subcubic

namespace Xu.UGraph
open Set
universe u
variable {V E : Type*} {G : UGraph V E} {x y : V} {e : E}
  {A B : Type u} {K : UGraph A B}

theorem two_ends (G : UGraph V E) (n : x ≠ y) (a : G.Inc e x) (b : G.Inc e y) :
    G.ends e = s(x,y) := by
  obtain ⟨w,h⟩ := Sym2.mem_iff_exists.mp a
  rw [Inc,h,Sym2.mem_iff] at b
  rw [b.resolve_left n.symm,h]

theorem Preserves.loopless {W F : Type*} {H : UGraph W F} {φ : A ↪ W} {j : B ↪ F}
    (k : K.Preserves H φ j) (s : K.Simple) (d : B) : ¬ H.Loop (j d) := by
  rw [Loop,← k,← K.at_pair,Sym2.map_mk,Sym2.mk_isDiag_iff]
  intro h
  exact s.1 d (by rw [Loop,← K.at_pair,Sym2.mk_isDiag_iff];exact φ.injective h)

theorem Preserves.four_at_split (s : K.Simple) (n : x ≠ y)
    (p : G.ends e = s(x,y)) {φ : A ↪ {v // v ≠ y}} {j : B ↪ {d // d ≠ e}}
    (h : K.Preserves (G.contractEdge e n p) φ j)
    (w : ¬ ({d | G.Inc (j d).val x}.Subsingleton ∨ {d | G.Inc (j d).val y}.Subsingleton)) :
    ∃ v, φ v = ⟨x,n⟩ ∧ ∃ f : Fin 4 ↪ B, (∀ i, K.Inc (f i) v) ∧
      G.Inc (j (f 0)).val x ∧ G.Inc (j (f 1)).val x ∧
      G.Inc (j (f 2)).val y ∧ G.Inc (j (f 3)).val y := by
  let u : {v // v ≠ y} := ⟨x,n⟩
  have m {d : B} (i : G.Inc (j d).val x ∨ G.Inc (j d).val y) :
      (G.contractEdge e n p).Inc (j d) u := by
    apply Sym2.mem_map.mpr
    exact i.elim (fun k => ⟨x,k,identify_other n n⟩) (fun k => ⟨y,k,identify_self n⟩)
  have dis (a b : B) (i : G.Inc (j a).val x) (k : G.Inc (j b).val y) : a ≠ b := by
    rintro rfl
    apply h.loopless s a
    change (Sym2.map (identifyEnds n) (G.ends (j a).val)).IsDiag
    rw [G.two_ends n i k,Sym2.map_mk,identify_self,identify_other n n]
    rfl
  obtain ⟨a,i,b,k,ne⟩ := not_subsingleton_iff.mp (not_or.mp w).1
  obtain ⟨d,t,f,l,nf⟩ := not_subsingleton_iff.mp (not_or.mp w).2
  have u0 := m (d := a) (.inl i)
  rw [Inc,← h] at u0
  obtain ⟨v,z,r⟩ := Sym2.mem_map.mp u0
  have g (b : B) (d : G.Inc (j b).val x ∨ G.Inc (j b).val y) : K.Inc b v :=
    h.inc.mpr (by rw [r];exact m d)
  have ad := dis _ _ i t
  have af := dis _ _ i l
  have bd := dis _ _ k t
  have bf := dis _ _ k l
  let L : Fin 4 → B := ![a,b,d,f]
  have inj : Function.Injective L := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [L,ne,ne.symm,nf,nf.symm,ad,af,bd,bf,ad.symm,af.symm,
      bd.symm,bf.symm]
  refine ⟨v,r,⟨L,inj⟩,?_,i,k,t,l⟩
  intro u
  fin_cases u
  · exact z
  · exact g b (.inl k)
  · exact g d (.inr t)
  exact g f (.inr l)

theorem Preserves.few (s : K.Simple) (c : K.Subcubic) (n : x ≠ y)
    (p : G.ends e = s(x,y)) {φ : A ↪ {v // v ≠ y}} {j : B ↪ {d // d ≠ e}}
    (h : K.Preserves (G.contractEdge e n p) φ j) :
    {d | G.Inc (j d).val x}.Subsingleton ∨ {d | G.Inc (j d).val y}.Subsingleton := by
  by_contra w
  obtain ⟨v,_,f,i,_⟩ := h.four_at_split s n p w
  rcases c v _ _ _ _ (i 0) (i 1) (i 2) (i 3) with t|t|t|t|t|t <;>
    have z := f.injective t <;> revert z <;> decide

theorem lift_at_end (n : x ≠ y) (p : G.ends e = s(x,y)) {b : V} (m : b = x ∨ b = y) :
    ∃ f : {v // v ≠ y} ↪ V, (∀ u, f u ≠ b) ∧ (∀ z, z ≠ b → f (identifyEnds n z) = z) ∧
      G.Adj (f (identifyEnds n b)) b := by
  classical
  rcases m with rfl|rfl
  · let f := (Function.Embedding.subtype (fun v => v ≠ y)).trans (Equiv.swap b y).toEmbedding
    refine ⟨f,?_,?_,?_⟩
    · intro v h
      have k : Equiv.swap b y v.val = Equiv.swap b y y :=
        (show Equiv.swap b y v.val = b from h).trans (Equiv.swap_apply_right _ _).symm
      exact v.property ((Equiv.swap b y).injective k)
    · intro z h
      by_cases k : z = y
      · subst z;rw [identify_self];exact Equiv.swap_apply_left b y
      rw [identify_other n k]
      exact Equiv.swap_apply_of_ne_of_ne h k
    rw [identify_other n n]
    change G.Adj (Equiv.swap b y b) b
    rw [Equiv.swap_apply_left]
    exact G.adj_symm ⟨e,p⟩
  refine ⟨Function.Embedding.subtype _,fun u => u.property,fun z h => ?_,?_⟩
  · rw [identify_other n h];rfl
  rw [identify_self]
  exact ⟨e,p⟩

theorem Preserves.uncontract_of_few (s : K.Simple) (n : x ≠ y)
    (p : G.ends e = s(x,y)) {φ : A ↪ {v // v ≠ y}} {j : B ↪ {d // d ≠ e}}
    (h : K.Preserves (G.contractEdge e n p) φ j)
    (few : {d | G.Inc (j d).val x}.Subsingleton ∨ {d | G.Inc (j d).val y}.Subsingleton) :
    G.ContainsSubdivision K := by
  have q : ∃ b, (b = x ∨ b = y) ∧ {d | G.Inc (j d).val b}.Subsingleton := by
    rcases few with a|a
    · exact ⟨x,.inl rfl,a⟩
    exact ⟨y,.inr rfl,a⟩
  obtain ⟨b,m,small⟩ := q
  obtain ⟨f,avoid,stay,edge⟩ := lift_at_end n p m
  let S := {d | G.Inc (j d).val b}
  let g : A ⊕ ↥S ↪ V := ⟨Sum.elim (φ.trans f) (fun _ => b),by
    rintro (v|v) (w|w) r
    · exact congrArg Sum.inl ((φ.trans f).injective r)
    · exact (avoid _ r).elim
    · exact (avoid _ r.symm).elim
    exact congrArg Sum.inr (Subtype.ext (small v.property w.property))⟩
  apply ContainsSubdivision.one_round s S small.finite g
  · intro d nd u v r
    refine ⟨(j d).val,?_⟩
    have a := congrArg (Sym2.map f) (h d)
    rw [r,Sym2.map_mk,Sym2.map_mk] at a
    change s(f (φ u),f (φ v)) = Sym2.map f
      (Sym2.map (identifyEnds n) (G.ends (j d).val)) at a
    rw [Sym2.map_map,Sym2.map_congr (f := f ∘ identifyEnds n) (g := id)
      (fun z i => stay z (fun r => nd (show G.Inc (j d).val b from r ▸ i))),Sym2.map_id] at a
    exact a.symm
  intro d u i
  have a := h.inc.mp i
  obtain ⟨z,t,k⟩ := Sym2.mem_map.mp (show φ u ∈
    Sym2.map (identifyEnds n) (G.ends (j d.val).val) from a)
  change G.Adj (f (φ u)) b
  rw [← k]
  by_cases l : z = b
  · subst z;exact edge
  rw [stay z l]
  exact ⟨_,G.two_ends l t d.property⟩

theorem Preserves.uncontract (s : K.Simple) (c : K.Subcubic) (n : x ≠ y)
    (p : G.ends e = s(x,y)) {φ : A ↪ {v // v ≠ y}} {j : B ↪ {d // d ≠ e}}
    (h : K.Preserves (G.contractEdge e n p) φ j) : G.ContainsSubdivision K :=
  h.uncontract_of_few s n p (h.few s c n p)

theorem MinorOf.subdivision (m : K.MinorOf G) (s : K.Simple) (c : K.Subcubic) :
    G.ContainsSubdivision K := by
  induction m with
  | sub h => exact ⟨_,_,_,.refl,_,_,h⟩
  | contract n p _ ih =>
    obtain ⟨_,_,L,r,φ,j,h⟩ := ih
    obtain ⟨a,b⟩ := r.subcubic s c
    exact r.compose (h.uncontract a b n p)

theorem subcubic_minor_iff (s : K.Simple) (c : K.Subcubic) :
    G.ContainsMinor K ↔ G.ContainsSubdivision K :=
  ⟨fun m => MinorOf.subdivision m s c,ContainsSubdivision.minor⟩

end Xu.UGraph
