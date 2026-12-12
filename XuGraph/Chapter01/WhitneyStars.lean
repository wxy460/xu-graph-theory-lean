import XuGraph.Chapter01.LineObstructions
import Mathlib.Tactic.Choose

namespace Xu.UGraph
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

def Iso.line (i : G.Iso H) : G.line ≃g H.line := by
  have inc (a : E) (x : V) : H.Inc (i.edge a) (i.vertex x) ↔ G.Inc a x := by
    unfold Inc
    rw [i.map_ends,Sym2.mem_map]
    simp [i.vertex.injective.eq_iff]
  refine ⟨i.edge,?_⟩
  intro a b
  change H.EdgeAdj (i.edge a) (i.edge b) ↔ G.EdgeAdj a b
  unfold EdgeAdj
  rw [ne_eq,i.edge.injective.eq_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨y,h,k⟩
    obtain ⟨x,rfl⟩ := i.vertex.surjective y
    exact ⟨x,(inc _ _).mp h,(inc _ _).mp k⟩
  · rintro ⟨x,h,k⟩
    exact ⟨_,(inc _ _).mpr h,(inc _ _).mpr k⟩

theorem Isomorphic.symm (h : G.Isomorphic H) : H.Isomorphic G := by
  obtain ⟨p⟩ := h
  refine ⟨⟨p.vertex.symm,p.edge.symm,?_⟩⟩
  intro f
  obtain ⟨e,rfl⟩ := p.edge.surjective f
  rw [p.edge.symm_apply_apply,p.map_ends,Sym2.map_map]
  simp

theorem Isomorphic.line (h : G.Isomorphic H) : Nonempty (G.line ≃g H.line) :=
  h.map Iso.line

namespace Whitney

def Joint (G : UGraph V E) (a b c : E) := ∃ x, G.Inc a x ∧ G.Inc b x ∧ G.Inc c x

def Preserves (i : G.line ≃g H.line) :=
  ∀ a b c, Joint G a b c → Joint H (i a) (i b) (i c)

theorem endpoints (s : G.Simple) (a : E) :
    ∃ x y, x ≠ y ∧ G.ends a = s(x,y) := by
  obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective (G.ends a)
  have h := s.1 a
  unfold Loop at h
  rw [← eq] at h
  exact ⟨x,y,h,eq.symm⟩

theorem shared {a b : E} (s : G.Simple) (ne : a ≠ b) {x y : V}
    (ax : G.Inc a x) (bx : G.Inc b x) (ay : G.Inc a y) (by' : G.Inc b y) : x = y :=
  by_contra fun e => ne (G.incident_unique s e ax ay bx by')

theorem star_contained (t : H.Simple) (i : G.line ≃g H.line) (p : Preserves i) (x : V) :
    ∃ y, ∀ a, G.Inc a x → H.Inc (i a) y := by
  by_cases two : ∃ a b, G.Inc a x ∧ G.Inc b x ∧ a ≠ b
  · obtain ⟨a,b,ax,bx,ne⟩ := two
    obtain ⟨y,ay,by',_⟩ := p a b a ⟨x,ax,bx,ax⟩
    refine ⟨y,fun c cx => ?_⟩
    obtain ⟨z,az,bz,cz⟩ := p a b c ⟨x,ax,bx,cx⟩
    exact (shared t (i.injective.ne ne) az bz ay by') ▸ cz
  by_cases has : ∃ a, G.Inc a x
  · obtain ⟨a,ax⟩ := has
    obtain ⟨y,z,_,h⟩ := endpoints t (i a)
    refine ⟨y,fun b bx => ?_⟩
    have e : b = a := by_contra fun ne => two ⟨b,a,bx,ax,ne⟩
    unfold Inc
    rw [e,h]
    simp
  obtain ⟨y⟩ := H.vertices
  exact ⟨y,fun a ax => (has ⟨a,ax⟩).elim⟩

theorem touches (c : G.Connected) [Nonempty E] (x : V) : ∃ a, G.Inc a x := by
  obtain ⟨a⟩ := ‹Nonempty E›
  obtain ⟨⟨y,z⟩,eq⟩ := Sym2.mk_surjective (G.ends a)
  have r := c y x
  cases r with
  | refl => exact ⟨a,Sym2.mem_iff_exists.mpr ⟨z,eq.symm⟩⟩
  | tail _ step =>
    obtain ⟨e,h⟩ := step
    exact ⟨e,by unfold Inc;rw [h];simp⟩

theorem star_exact [Nonempty E] (s : G.Simple) (t : H.Simple) (c : G.Connected)
    (i : G.line ≃g H.line) (p : Preserves i) (q : Preserves i.symm) (x : V) :
    ∃ y, ∀ a, G.Inc a x ↔ H.Inc (i a) y := by
  obtain ⟨a,ax⟩ := touches c x
  by_cases many : ∃ b, G.Inc b x ∧ a ≠ b
  · obtain ⟨b,bx,ne⟩ := many
    obtain ⟨y,f⟩ := star_contained t i p x
    obtain ⟨z,g⟩ := star_contained s i.symm q y
    have rev (e : E) (h : H.Inc (i e) y) : G.Inc e z := by simpa using g (i e) h
    have eq := shared s ne (rev _ (f _ ax)) (rev _ (f _ bx)) ax bx
    subst z
    exact ⟨y,fun e => ⟨f e,rev e⟩⟩
  obtain ⟨z,az⟩ := Sym2.mem_iff_exists.mp ax
  obtain ⟨y,fy⟩ := star_contained t i p z
  have ay := fy a (by unfold Inc;rw [az];simp)
  obtain ⟨w,aw⟩ := Sym2.mem_iff_exists.mp ay
  have ne : y ≠ w := by
    have h := t.1 (i a)
    unfold Loop at h
    rw [aw] at h
    exact h
  refine ⟨w,fun e => ?_⟩
  by_cases eq : a = e
  · subst e
    exact iff_of_true ax (by unfold Inc;rw [aw];simp)
  have no : ¬ G.Inc e x := fun h => many ⟨e,h,eq⟩
  refine iff_of_false no (fun ew => ?_)
  have adj : G.line.Adj a e := i.map_rel_iff.mp ⟨i.injective.ne eq,w,
    by unfold Inc;rw [aw];simp,ew⟩
  have ez := ((G.line_adj az).mp adj).2.resolve_left no
  exact i.injective.ne eq (t.2 (aw.trans ((Sym2.mem_and_mem_iff ne).mp ⟨fy _ ez,ew⟩).symm))

theorem star_injective [Nontrivial E] (s : G.Simple) (c : G.Connected)
    {x y : V} (h : ∀ e, G.Inc e x ↔ G.Inc e y) : x = y := by
  by_contra ne
  have all (z : V) : z = x ∨ z = y := by
    have r := c x z
    induction r with
    | refl => exact .inl rfl
    | @tail u v _ step ih =>
      obtain ⟨e,eq⟩ := step
      have eu : G.Inc e u := by unfold Inc;rw [eq];simp
      have ex : G.Inc e x := ih.elim (fun k => k ▸ eu) (fun k => (h e).mpr (k ▸ eu))
      have ev : v ∈ G.ends e := by rw [eq];simp
      rw [(Sym2.mem_and_mem_iff ne).mp ⟨ex,(h e).mp ex⟩,Sym2.mem_iff] at ev
      exact ev
  have same (e : E) : G.ends e = s(x,y) := by
    obtain ⟨a,b,_,eq⟩ := endpoints s e
    have ea : G.Inc e a := by unfold Inc;rw [eq];simp
    have ex : G.Inc e x := (all a).elim (fun k => k ▸ ea) (fun k => (h e).mpr (k ▸ ea))
    exact (Sym2.mem_and_mem_iff ne).mp ⟨ex,(h e).mp ex⟩
  obtain ⟨a,b,ab⟩ := exists_pair_ne E
  exact ab (s.2 ((same a).trans (same b).symm))

theorem iso_of_stars [Nontrivial E] (s : G.Simple) (t : H.Simple) (c : G.Connected)
    (d : H.Connected) (i : G.line ≃g H.line) (p : Preserves i) (q : Preserves i.symm) :
    G.Isomorphic H := by
  haveI : Nontrivial F := i.injective.nontrivial
  choose f hf using star_exact s t c i p q
  have inj : Function.Injective f := by
    intro x y eq
    apply star_injective s c
    intro a
    rw [hf,hf,eq]
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := star_exact t s d i.symm q p y
    refine ⟨x,star_injective t d ?_⟩
    intro b
    obtain ⟨a,rfl⟩ := i.surjective b
    rw [← hf,hx,i.symm_apply_apply]
  let v := Equiv.ofBijective f ⟨inj,onto⟩
  refine ⟨⟨v,i.toEquiv,?_⟩⟩
  intro e
  apply Sym2.ext
  intro y
  obtain ⟨x,rfl⟩ := v.surjective y
  rw [Sym2.mem_map]
  simp only [v.injective.eq_iff,exists_eq_right]
  exact (hf x e).symm

end Whitney
end Xu.UGraph
