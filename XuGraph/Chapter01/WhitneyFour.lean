import XuGraph.Chapter01.WhitneyTriangle
import Mathlib.Logic.Equiv.Basic

namespace Xu.UGraph.Whitney
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

theorem onto_of_edges [Nonempty F] (d : H.Connected) (f : V → W) (j : E ≃ F)
    (map : ∀ a, H.ends (j a) = (G.ends a).map f) : Function.Surjective f := by
  intro w
  obtain ⟨b,hb⟩ := touches d w
  obtain ⟨a,rfl⟩ := j.surjective b
  unfold Inc at hb
  rw [map,Sym2.mem_map] at hb
  obtain ⟨x,_,eq⟩ := hb
  exact ⟨x,eq⟩

theorem fixed_point {a b : F} {x y u v : W} (xy : x ≠ y) (xv : x ≠ v) (yu : y ≠ u)
    (ha : H.ends a = s(x,u)) (hb : H.ends b = s(y,v)) (meet : ∃ w, H.Inc a w ∧ H.Inc b w) :
    u = v := by
  obtain ⟨w,aw,bw⟩ := meet
  unfold Inc at aw bw
  rw [ha,Sym2.mem_iff] at aw
  rw [hb,Sym2.mem_iff] at bw
  grind

variable {i : G.line ≃g H.line}
namespace Frame
variable (p : Frame i)

theorem all_inside (c : G.Connected) (t : H.Simple) (q : V) : p.Inside q := by
  refine closed_cover c p.Inside p.x (.inl rfl) ?_ q
  intro e u v h hu
  have eu : G.Inc e u := by unfold Inc; rw [h];simp
  have ev : v ∈ G.ends e := by rw [h];simp
  rcases p.touching t eu hu with rfl|rfl|rfl|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩
  · rw [p.ea,Sym2.mem_iff] at ev
    exact ev.imp_right Or.inl
  · rw [p.eb,Sym2.mem_iff] at ev
    exact ev.imp_right (fun z => .inr (.inl z))
  · rw [p.ec,Sym2.mem_iff] at ev
    exact ev.imp_right (fun w => .inr (.inr w))
  · rw [a,Sym2.mem_iff] at ev
    exact .inr (ev.imp_right Or.inl)
  · rw [a,Sym2.mem_iff] at ev
    exact .inr (.inr ev)
  · rw [a,Sym2.mem_iff] at ev
    exact .inr (ev.symm.imp_right Or.inr)

theorem all_shapes (c : G.Connected) (t : H.Simple) (e : E) : p.Shape e := by
  obtain ⟨⟨u,v⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  exact p.touching t (Sym2.mem_iff_exists.mpr ⟨v,h.symm⟩) (p.all_inside c t u)

open scoped Classical in
noncomputable def replace (t : W) (x : V) :=
  if x = p.x then p.r else if x = p.y then p.v else if x = p.z then p.u else t

theorem replace_values (t : W) :
    p.replace t p.x = p.r ∧ p.replace t p.y = p.v ∧ p.replace t p.z = p.u ∧
      p.replace t p.w = t := by
  simp [replace,p.xy.symm,p.xz.symm,p.xw.symm,p.yz.symm,p.yw.symm,p.zw.symm]

theorem replace_injective (c : G.Connected) (s : H.Simple) {t : W} (ht : p.Outside t) :
    Function.Injective (p.replace t) := by
  classical
  let g := fun y : W => if y = p.r then p.x else if y = p.v then p.y else
    if y = p.u then p.z else p.w
  suffices Function.LeftInverse g (p.replace t) from this.injective
  intro x
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.replace_values t
  obtain ⟨tu,tv,tr⟩ := ht
  rcases p.all_inside c s x with rfl|rfl|rfl|rfl <;>
    simp [h₁,h₂,h₃,h₄,g,p.vr,p.ur,p.uv,tu,tv,tr]

theorem swap_iso (s : G.Simple) (h : H.Simple) (c : G.Connected) (d : H.Connected)
    {e : E} (extra : p.Extra e p.y p.z p.r) : G.Isomorphic H := by
  classical
  obtain ⟨ea,t,ht,fa⟩ := extra
  let j := (Equiv.swap p.c e).trans i.toEquiv
  have non (a : E) (ha : G.ends a = s(p.x,p.y) ∨ G.ends a = s(p.x,p.z)) :
      a ≠ p.c ∧ a ≠ e := by
    have h1 := p.xw
    have h2 := p.yw
    have h3 := p.zw
    have h4 := p.xy
    have h5 := p.xz
    constructor
    · rintro rfl
      rw [p.ec,Sym2.eq_iff,Sym2.eq_iff] at ha
      tauto
    · rintro rfl
      rw [ea,Sym2.eq_iff,Sym2.eq_iff] at ha
      grind
  have fix {a : E} (ne : a ≠ p.c ∧ a ≠ e) : j a = i a := by
    change i (Equiv.swap p.c e a) = i a
    rw [Equiv.swap_apply_of_ne_of_ne ne.1 ne.2]
  have other {a : E} (ha : G.ends a = s(p.z,p.w) ∨ G.ends a = s(p.w,p.y)) :
      a ≠ p.c ∧ a ≠ e := by
    have h1 := p.xy
    have h2 := p.xz
    have h3 := p.xw
    have h4 := p.yw
    have h5 := p.zw
    constructor
    · rintro rfl
      rw [p.ec,Sym2.eq_iff,Sym2.eq_iff] at ha
      grind
    · rintro rfl
      rw [ea,Sym2.eq_iff,Sym2.eq_iff] at ha
      grind
  have map (a : E) : H.ends (j a) = (G.ends a).map (p.replace t) := by
    obtain ⟨fx,fy,fz,fw⟩ := p.replace_values t
    rcases p.all_shapes c h a with rfl|rfl|rfl|⟨h₀,_⟩|⟨h₀,w,hw,h₁⟩|⟨h₀,w,hw,h₁⟩
    · rw [fix (non _ (.inl p.ea)),p.fa,p.ea,Sym2.map_mk,fx,fy]
      exact Sym2.eq_swap
    · rw [fix (non _ (.inr p.eb)),p.fb,p.eb,Sym2.map_mk,fx,fz]
      exact Sym2.eq_swap
    · have jc : j p.c = i e := congrArg i (Equiv.swap_apply_left p.c e)
      rw [jc,fa,p.ec,Sym2.map_mk,fx,fw]
    · have eq := s.2 (h₀.trans ea.symm)
      subst a
      have je : j e = i p.c := congrArg i (Equiv.swap_apply_right p.c e)
      rw [je,p.fc,ea,Sym2.map_mk,fy,fz]
      exact Sym2.eq_swap
    · have mt := meet_image i (x := p.z) (a := e) (b := a)
        (by unfold Inc;rw [ea];simp) (by unfold Inc;rw [h₀];simp)
      have tw := fixed_point p.ur.symm hw.2.2.symm ht.1.symm fa h₁ mt
      rw [fix (other (.inl h₀)),h₁,h₀,Sym2.map_mk,fz,fw,tw]
    · have mt := meet_image i (x := p.y) (a := e) (b := a)
        (by unfold Inc;rw [ea];simp) (by unfold Inc;rw [h₀];simp)
      have tw := fixed_point p.vr.symm hw.2.2.symm ht.2.1.symm fa h₁ mt
      rw [fix (other (.inr h₀)),h₁,h₀,Sym2.map_mk,fw,fy,tw]
      exact Sym2.eq_swap
  haveI : Nonempty F := ⟨i e⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨p.replace_injective c h ht,onto_of_edges d _ j map⟩,j,map⟩⟩

end Frame
end Xu.UGraph.Whitney
