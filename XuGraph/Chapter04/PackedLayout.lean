import XuGraph.Chapter04.PackedCorners

namespace Xu.Tiling.Packed

variable {n m i w v : ℕ} {p q t : Piece} {T : List Piece} {F : Fin n → Piece}

theorem packed_fit (a : packedAt m w v p) : Fit m p := by
  simp only [packedAt,Bool.and_eq_true] at a
  exact ⟨a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2⟩

theorem placed (wf : Small m w) (vf : Small m v) (a : packedAt m w v p) (l : i < m) :
    0 < (read i p).s ∧ (read i p).r ≤ slot w i ∧ (read i p).b ≤ slot v i := by
  have u := packed_fit a
  simp only [packedAt,Bool.and_eq_true,beq_iff_eq] at a
  have nz := (eqv_correct u.ss small_zero l).absent a.1.1.2
  rw [← u.right l,← u.bottom l]
  rw [slot_zero] at nz
  exact ⟨Nat.pos_of_ne_zero nz,(leq_correct u.sr wf l).holds l a.1.2,
    (leq_correct u.sb vf l).holds l a.2⟩

theorem screened_certificate (len : n ≤ 100) (s : screened m w v (List.ofFn F)) (l : i < m) :
    Certificate (read i ∘ F) (slot w i) (slot v i) := by
  simp only [screened,Bool.and_eq_true,beq_iff_eq] at s
  obtain ⟨⟨⟨⟨⟨⟨wf,nz⟩,vf,nv⟩,pa⟩,_⟩,atc⟩,_⟩ := s
  have a := small_of_fits wf
  have va := small_of_fits vf
  have posv := (eqv_correct va small_zero l).absent nv
  have pos := (eqv_correct a small_zero l).absent nz
  rw [slot_zero] at pos posv
  have ap : ∀ j, packedAt m w v (F j) := by simpa using pa
  have pf := fun j => packed_fit (ap j)
  simp only [allCorners,Bool.and_eq_true,List.all_eq_true,List.mem_ofFn] at atc
  obtain ⟨⟨⟨⟨a₁,a₂⟩,a₃⟩,a₄⟩,a₅⟩ := atc
  refine ⟨⟨Nat.pos_of_ne_zero pos,Nat.pos_of_ne_zero posv⟩,fun j => placed a va (ap j) l,?_,?_⟩
  · rintro (_|_) (_|_) <;> simp only [Bool.false_eq_true,if_false,if_true]
    · simpa only [slot_zero] using testAt_correct len a va pf small_zero small_zero a₁ l
    · simpa only [slot_zero] using testAt_correct len a va pf small_zero va a₃ l
    · simpa only [slot_zero] using testAt_correct len a va pf a small_zero a₂ l
    · exact testAt_correct len a va pf a va a₄ l
  · intro j
    obtain ⟨⟨⟨u,v⟩,d⟩,e⟩ := a₅ (F j) ⟨j,rfl⟩
    have h := pf j
    rintro (_|_) (_|_) <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true]
    · exact testAt_correct len a va pf h.sx h.sy u l
    · rw [← h.bottom l]
      exact testAt_correct len a va pf h.sx h.sb v l
    · rw [← h.right l]
      exact testAt_correct len a va pf h.sr h.sy d l
    · rw [← h.right l,← h.bottom l]
      exact testAt_correct len a va pf h.sr h.sb e l

theorem cut_correct (hp : Fit m p) (hq : Fit m q) (ht : Fit m t) (l : i < m) :
    Signal i (cut m p.x q.r p.y q.b t)
      (slot t.x i < slot q.r i ∧ slot p.x i < slot t.r i ∧ slot t.y i < slot q.b i ∧
        slot p.y i < slot t.b i ∧
        ¬ (slot p.x i ≤ slot t.x i ∧ slot t.r i ≤ slot q.r i ∧
           slot p.y i ≤ slot t.y i ∧ slot t.b i ≤ slot q.b i)) := by
  have u := (((leq_correct hq.sr ht.sx l).or (leq_correct hq.sb ht.sy l)).or
    (leq_correct ht.sr hp.sx l)).or (leq_correct ht.sb hp.sy l)
  have v := (((leq_correct hp.sx ht.sx l).and (leq_correct hp.sy ht.sy l)).and
    (leq_correct ht.sr hq.sr l)).and (leq_correct ht.sb hq.sb l)
  apply ((u.or v).neg l).congr
  omega

theorem boxes_whole (wf : Small m w) (vf : Small m v) (hp : Fit m p) (hq : Fit m q) (ok : ∀ t ∈ T, Fit m t)
    (l : i < m) (e : boxes m w v T p q)
    (r : slot p.r i ≤ slot q.r i) (b : slot p.b i ≤ slot q.b i)
    (x : slot p.x i ≤ slot q.x i) (y : slot p.y i ≤ slot q.y i)
    (bl : ∃ t ∈ T, slot t.x i = slot p.x i ∧ slot t.b i = slot q.b i)
    (tr : ∃ t ∈ T, slot t.y i = slot p.y i ∧ slot t.r i = slot q.r i)
    (no : ∀ t ∈ T, slot t.x i < slot q.r i ∧ slot p.x i < slot t.r i ∧
      slot t.y i < slot q.b i ∧ slot p.y i < slot t.b i →
      slot p.x i ≤ slot t.x i ∧ slot t.r i ≤ slot q.r i ∧
      slot p.y i ≤ slot t.y i ∧ slot t.b i ≤ slot q.b i) :
    slot p.x i = 0 ∧ slot p.y i = 0 ∧ slot q.r i = slot w i ∧ slot q.b i = slot v i := by
  have h := (((leq_correct hp.sx hq.sx l).and (leq_correct hp.sy hq.sy l)).and
    (leq_correct hp.sr hq.sr l)).and (leq_correct hp.sb hq.sb l)
  have f := (((eqv_correct hp.sx small_zero l).and (eqv_correct hp.sy small_zero l)).and
    (eqv_correct hq.sr wf l)).and (eqv_correct hq.sb vf l)
  have u := exists_correct (T := T) fun t ht =>
    (eqv_correct (ok t ht).sx hp.sx l).and (eqv_correct (ok t ht).sb hq.sb l)
  have trSignal := exists_correct (T := T) fun t ht =>
    (eqv_correct (ok t ht).sy hp.sy l).and (eqv_correct (ok t ht).sr hq.sr l)
  have c := exists_correct (T := T) fun t ht => cut_correct hp hq (ok t ht) l
  have d := h.and (f.neg l)
  by_contra ne
  have z : ¬ (((slot p.x i = slot 0 i ∧ slot p.y i = slot 0 i) ∧
      slot q.r i = slot w i) ∧ slot q.b i = slot v i) := by
    simpa [and_assoc] using ne
  simp only [boxes,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with ((e|e)|e)|e
  · exact d.absent e ⟨⟨⟨⟨x,y⟩,r⟩,b⟩,z⟩
  · exact (d.and u).absent e ⟨⟨⟨⟨⟨x,y⟩,r⟩,b⟩,z⟩,bl⟩
  · exact ((d.and u).and trSignal).absent e ⟨⟨⟨⟨⟨⟨x,y⟩,r⟩,b⟩,z⟩,bl⟩,tr⟩
  · apply (((d.and u).and trSignal).and (c.neg l)).absent e
    refine ⟨⟨⟨⟨⟨⟨⟨x,y⟩,r⟩,b⟩,z⟩,bl⟩,tr⟩,?_⟩
    rintro ⟨t,ht,x₁,x₂,y₁,y₂,n⟩
    exact n (no t ht ⟨x₁,x₂,y₁,y₂⟩)

def rectangleAt (w v i : ℕ) (F : Fin n → Piece) : Template n :=
  ⟨slot w i,slot v i,read i ∘ F⟩

def decoded (w i : ℕ) (F : Fin n → Piece) := rectangleAt w w i F

theorem screened_good (len : n ≤ 100) (s : screened m w v (List.ofFn F)) (l : i < m) :
    (rectangleAt w v i F).Good := by
  have cert := screened_certificate len s l
  simp only [screened,Bool.and_eq_true,decide_eq_true_eq] at s
  obtain ⟨⟨⟨⟨⟨⟨wf,_⟩,vf,_⟩,pa⟩,dis⟩,_⟩,pairs⟩ := s
  have ap : ∀ j, packedAt m w v (F j) := by simpa using pa
  have pf := fun j => packed_fit (ap j)
  have inj : Function.Injective (Piece.s ∘ F) := by
    rw [List.map_ofFn,List.nodup_iff_injective_get] at dis
    intro a b e
    have z : (List.ofFn (Piece.s ∘ F)).length = n := List.length_ofFn
    have t := dis (a₁ := a.cast z.symm) (a₂ := b.cast z.symm)
    apply Fin.ext
    have r := t (by simpa using e)
    have r₀ := congrArg Fin.val r
    exact r₀
  have pair (a b : Fin n) (ne : a ≠ b) :
      eqv m (F a).s (F b).s = 0 ∧ boxes m w v (List.ofFn F) (F a) (F b) := by
    have q := List.all_eq_true.mp (List.all_eq_true.mp pairs (F a)
      (List.mem_ofFn.mpr ⟨a,rfl⟩)) (F b) (List.mem_ofFn.mpr ⟨b,rfl⟩)
    have d : (F a).s ≠ (F b).s := fun e => ne (inj e)
    simpa [d] using q
  refine ⟨cert,?_,?_⟩
  · intro a b h
    by_contra ne
    exact (eqv_correct (pf a).ss (pf b).ss l).absent (pair a b ne).1 h
  · intro a b ne r d x y bot top safe
    change (read i (F a)).r ≤ (read i (F b)).r at r
    change (read i (F a)).b ≤ (read i (F b)).b at d
    rw [← (pf a).right l,← (pf b).right l] at r
    rw [← (pf a).bottom l,← (pf b).bottom l] at d
    change slot (F a).x i = 0 ∧ slot (F a).y i = 0 ∧
      (read i (F b)).r = slot w i ∧ (read i (F b)).b = slot v i
    rw [← (pf b).right l,← (pf b).bottom l]
    apply boxes_whole (small_of_fits wf) (small_of_fits vf) (pf a) (pf b)
      (by simpa [List.mem_ofFn] using pf) l (pair a b ne).2 r d x y
    · obtain ⟨j,s,t⟩ := bot
      refine ⟨F j,List.mem_ofFn.mpr ⟨j,rfl⟩,s,?_⟩
      rw [(pf j).bottom l,(pf b).bottom l]
      exact t
    · obtain ⟨j,s,t⟩ := top
      refine ⟨F j,List.mem_ofFn.mpr ⟨j,rfl⟩,t,?_⟩
      rw [(pf j).right l,(pf b).right l]
      exact s
    · intro p hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      rw [(pf b).right l,(pf b).bottom l,(pf j).right l,(pf j).bottom l]
      exact safe j

end Xu.Tiling.Packed
