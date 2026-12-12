import XuGraph.Chapter01.WhitneySmall

namespace Xu.UGraph.Whitney
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

structure Frame (i : G.line ≃g H.line) where
  a : E
  b : E
  c : E
  x : V
  y : V
  z : V
  w : V
  u : W
  v : W
  r : W
  ea : G.ends a = s(x,y)
  eb : G.ends b = s(x,z)
  ec : G.ends c = s(x,w)
  fa : H.ends (i a) = s(v,r)
  fb : H.ends (i b) = s(u,r)
  fc : H.ends (i c) = s(u,v)
  xy : x ≠ y
  xz : x ≠ z
  xw : x ≠ w
  yz : y ≠ z
  yw : y ≠ w
  zw : z ≠ w
  uv : u ≠ v
  ur : u ≠ r
  vr : v ≠ r

theorem no_diag (s : G.Simple) {e : E} {x y : V} (h : G.ends e = s(x,y)) : x ≠ y := by
  have l := s.1 e
  unfold Loop at l
  rw [h] at l
  exact l

theorem meet_image (i : G.line ≃g H.line) {a b : E} {x : V}
    (ax : G.Inc a x) (bx : G.Inc b x) : ∃ y, H.Inc (i a) y ∧ H.Inc (i b) y := by
  by_cases ne : a = b
  · subst b
    obtain ⟨⟨y,z⟩,e⟩ := Sym2.mk_surjective (H.ends (i a))
    have h : H.Inc (i a) y := Sym2.mem_iff_exists.mpr ⟨z,e.symm⟩
    exact ⟨y,h,h⟩
  exact (show H.line.Adj (i a) (i b) from i.map_rel_iff.mpr ⟨ne,x,ax,bx⟩).2

theorem frame_of_failure (s : G.Simple) (i : G.line ≃g H.line) (h : ¬Preserves i) :
    Nonempty (Frame i) := by
  unfold Preserves at h
  push Not at h
  obtain ⟨a,b,c,⟨x,ax,bx,cx⟩,no⟩ := h
  obtain ⟨y,ea⟩ := Sym2.mem_iff_exists.mp ax
  obtain ⟨z,eb⟩ := Sym2.mem_iff_exists.mp bx
  obtain ⟨w,ec⟩ := Sym2.mem_iff_exists.mp cx
  obtain ⟨u,bu,cu⟩ := meet_image i bx cx
  obtain ⟨v,av,cv⟩ := meet_image i ax cx
  obtain ⟨r,ar,br⟩ := meet_image i ax bx
  have uv : u ≠ v := fun e => no ⟨u,e.symm ▸ av,bu,cu⟩
  have ur : u ≠ r := fun e => no ⟨u,e.symm ▸ ar,bu,cu⟩
  have vr : v ≠ r := fun e => no ⟨v,av,e.symm ▸ br,cv⟩
  refine ⟨⟨a,b,c,x,y,z,w,u,v,r,ea,eb,ec,(Sym2.mem_and_mem_iff vr).mp ⟨av,ar⟩,
    (Sym2.mem_and_mem_iff ur).mp ⟨bu,br⟩,(Sym2.mem_and_mem_iff uv).mp ⟨cu,cv⟩,
    no_diag s ea,no_diag s eb,no_diag s ec,?_,?_,?_,uv,ur,vr⟩⟩
  · exact fun e => no ⟨u,(s.2 (show G.ends a = G.ends b by rw [ea,eb,e])).symm ▸ bu,bu,cu⟩
  · exact fun e => no ⟨r,ar,br,s.2 (show G.ends a = G.ends c by rw [ea,ec,e]) ▸ ar⟩
  · exact fun e => no ⟨r,ar,br,s.2 (show G.ends b = G.ends c by rw [eb,ec,e]) ▸ br⟩

variable {i : G.line ≃g H.line}
namespace Frame
variable (p : Frame i)

def rotate : Frame i where
  a := p.b
  b := p.c
  c := p.a
  x := p.x
  y := p.z
  z := p.w
  w := p.y
  u := p.v
  v := p.r
  r := p.u
  ea := p.eb
  eb := p.ec
  ec := p.ea
  fa := p.fb.trans Sym2.eq_swap
  fb := p.fc.trans Sym2.eq_swap
  fc := p.fa
  xy := p.xz
  xz := p.xw
  xw := p.xy
  yz := p.zw
  yw := p.yz.symm
  zw := p.yw.symm
  uv := p.vr
  ur := p.uv.symm
  vr := p.ur.symm

def Inside (t : V) := t = p.x ∨ t = p.y ∨ t = p.z ∨ t = p.w

def Outside (t : W) := t ≠ p.u ∧ t ≠ p.v ∧ t ≠ p.r

def Extra (a : E) (y z : V) (r : W) :=
  G.ends a = s(y,z) ∧ ∃ t, p.Outside t ∧ H.ends (i a) = s(r,t)

def Shape (e : E) :=
  e = p.a ∨ e = p.b ∨ e = p.c ∨ p.Extra e p.y p.z p.r ∨
    p.Extra e p.z p.w p.u ∨ p.Extra e p.w p.y p.v

theorem hit {e a : E} {x y : V} {u v : W} (ne : a ≠ e) (l : G.ends a = s(x,y))
    (r : H.ends (i a) = s(u,v)) :
    G.Inc e x ∨ G.Inc e y ↔ H.Inc (i e) u ∨ H.Inc (i e) v := by
  have h := i.map_rel_iff (a := a) (b := e)
  rw [G.line_adj l,H.line_adj r,and_iff_right ne,and_iff_right (i.injective.ne ne)] at h
  exact h.symm

private theorem possibilities {x y z w u v r : Prop} (a : x ∨ y ↔ v ∨ r)
    (b : x ∨ z ↔ u ∨ r) (c : x ∨ w ↔ u ∨ v) (ar : ¬(v ∧ r)) (br : ¬(u ∧ r))
    (cr : ¬(u ∧ v)) (inc : x ∨ y ∨ z ∨ w) :
    y ∧ z ∧ r ∨ z ∧ w ∧ u ∨ w ∧ y ∧ v := by grind

theorem touching (t : H.Simple) {e : E} {z : V} (m : G.Inc e z) (hz : p.Inside z) :
    p.Shape e := by
  by_cases a : p.a = e
  · exact .inl a.symm
  by_cases b : p.b = e
  · exact .inr (.inl b.symm)
  by_cases c : p.c = e
  · exact .inr (.inr (.inl c.symm))
  have A := hit a p.ea p.fa
  have B := hit b p.eb p.fb
  have C := hit c p.ec p.fc
  have dis {j : E} {u v : W} (ne : j ≠ e) (eq : H.ends (i j) = s(u,v)) (uv : u ≠ v) :
      ¬ (H.Inc (i e) u ∧ H.Inc (i e) v) :=
    fun k => ne (i.injective (t.2 (eq.trans ((Sym2.mem_and_mem_iff uv).mp k).symm)))
  have ar := dis a p.fa p.vr
  have br := dis b p.fb p.ur
  have cr := dis c p.fc p.uv
  have inc : G.Inc e p.x ∨ G.Inc e p.y ∨ G.Inc e p.z ∨ G.Inc e p.w := by
    rcases hz with h|h|h|h
    · exact .inl (h ▸ m)
    · exact .inr (.inl (h ▸ m))
    · exact .inr (.inr (.inl (h ▸ m)))
    · exact .inr (.inr (.inr (h ▸ m)))
  have extra {y z : V} {r : W} (yz : y ≠ z) (ey : G.Inc e y) (ez : G.Inc e z)
      (er : H.Inc (i e) r) (tri : r = p.u ∨ r = p.v ∨ r = p.r) : p.Extra e y z r := by
    obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp er
    have rw' := no_diag t eq
    have ew : H.Inc (i e) w := by unfold Inc;rw [eq];simp
    refine ⟨(Sym2.mem_and_mem_iff yz).mp ⟨ey,ez⟩,w,?_,eq⟩
    unfold Outside
    have deny (f : W) (hf : w = f) : H.Inc (i e) f := hf ▸ ew
    rcases tri with rfl|rfl|rfl
    · exact ⟨rw'.symm,fun k => cr ⟨er,deny _ k⟩,fun k => br ⟨er,deny _ k⟩⟩
    · exact ⟨fun k => cr ⟨deny _ k,er⟩,rw'.symm,fun k => ar ⟨er,deny _ k⟩⟩
    · exact ⟨fun k => br ⟨deny _ k,er⟩,fun k => ar ⟨deny _ k,er⟩,rw'.symm⟩
  rcases possibilities A B C ar br cr inc with ⟨l,k,h⟩|⟨l,k,h⟩|⟨l,k,h⟩
  · exact .inr (.inr (.inr (.inl (extra p.yz l k h (by simp)))))
  · exact .inr (.inr (.inr (.inr (.inl (extra p.zw l k h (by simp))))))
  · exact .inr (.inr (.inr (.inr (.inr (extra p.yw.symm l k h (by simp))))))

end Frame
end Xu.UGraph.Whitney
