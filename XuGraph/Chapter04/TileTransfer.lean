import XuGraph.Chapter04.TileMotion

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem Axis.sample_all {k : ℝ} (hk : 0 < k) (w : ℝ) (r : Bool)
    (P : Finset I) (l u : I → ℝ) (b c x : ℝ) :
    ∃ t, band (start w k r b c) (finish w k r b c) x = band b c t ∧
    ∀ i ∈ P, band (start w k r (l i) (u i)) (finish w k r (l i) (u i)) x = band (l i) (u i) t := by
  obtain ⟨t,s⟩ := sample hk w r (stops P l u b c) x
  refine ⟨t,s b (by simp [stops]) c (by simp [stops]),fun i hi => ?_⟩
  apply s
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem l hi)))
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem u hi)))

namespace Squared
variable {R : Squared I} {S : Squared J} {k : ℝ} {lr ud : Bool} {e : I ≃ J}

theorem Aligned.tiles {F : Finset I} {l r a b : ℝ} (h : R.Aligned S k lr ud e)
    (p : Tiles R.tile F l r a b) :
    Tiles S.tile (F.map e.toEmbedding)
      (Axis.start S.width k lr l r) (Axis.finish S.width k lr l r)
      (Axis.start S.height k ud a b) (Axis.finish S.height k ud a b) := by
  refine ⟨Axis.grows h.pos _ _ p.wide,Axis.grows h.pos _ _ p.tall,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    obtain ⟨_,x,y,u,v⟩ := p.fits i hi
    refine ⟨S.side_pos _,?_⟩
    simp only [Equiv.toEmbedding_apply,h.left,h.right,h.top,h.bottom]
    obtain ⟨c,d⟩ := Axis.inside h.pos S.width lr x y
    exact ⟨c,d,Axis.inside h.pos S.height ud u v⟩
  intro x y
  obtain ⟨s,h₁,k₁⟩ := Axis.sample_all h.pos S.width lr F
    (fun i => (R.tile i).left) (fun i => (R.tile i).right) l r x
  obtain ⟨t,h₂,k₂⟩ := Axis.sample_all h.pos S.height ud F
    (fun i => (R.tile i).top) (fun i => (R.tile i).bottom) a b y
  rw [sum_map,h₁,h₂,← p.cover s t]
  refine sum_congr rfl fun i hi => ?_
  simp only [Equiv.toEmbedding_apply,Tile.X,Tile.Y,h.left,h.right,h.top,h.bottom]
  exact congrArg₂ (· * ·) (k₁ i hi) (k₂ i hi)

theorem Aligned.compound (h : R.Aligned S k lr ud e) (p : R.Compound) : S.Compound := by
  obtain ⟨F,proper,n,l,r,a,b,z⟩ := p
  refine ⟨F.map e.toEmbedding,?_,by simpa using n,_,_,_,_,h.tiles z⟩
  apply ssubset_iff_of_subset (subset_univ _)|>.mpr
  obtain ⟨i,_,hi⟩ := (ssubset_iff_of_subset (subset_univ _)).mp proper
  exact ⟨e i,mem_univ _,by simpa using hi⟩

theorem Similar.compound (h : R.Similar S) (p : R.Compound) : S.Compound := by
  obtain ⟨k,lr,ud,e,a|a⟩ := aligned_iff.mp h
  · exact a.compound p
  obtain ⟨F,u,n,_,_,_,_,r⟩ := p
  exact a.compound ⟨F,u,n,_,_,_,_,r.swap⟩

theorem Similar.simple_iff (h : R.Similar S) : R.Simple ↔ S.Simple :=
  not_congr ⟨h.compound,h.symm.compound⟩

theorem Similar.perfect (h : R.Similar S) (p : R.Perfect) : S.Perfect := by
  obtain ⟨v,s,lr,ud,f,pos,_,_,g⟩ := h
  intro x y eq
  obtain ⟨i,rfl⟩ := f.surjective x
  obtain ⟨j,rfl⟩ := f.surjective y
  change (S.tile (f i)).side = (S.tile (f j)).side at eq
  rw [(g i).1,(g j).1] at eq
  apply congrArg f
  apply p
  cases s <;> exact mul_left_cancel₀ pos.ne' eq

theorem Similar.square_iff (h : R.Similar S) : R.IsSquare ↔ S.IsSquare := by
  obtain ⟨v,s,lr,ud,f,pos,a,b,_⟩ := h
  unfold IsSquare
  rw [a,b,mul_right_inj' pos.ne']
  cases s <;> simp [eq_comm]

variable {n m b : ℕ} {P : Squared (Fin n) → Prop}

def AtLeast (n m : ℕ) (P : Squared (Fin n) → Prop) :=
  ∃ f : Fin m → Squared (Fin n), (∀ i, P (f i)) ∧
    (∀ i j, (f i).Similar (f j) → i = j)

theorem Count.atLeast (h : Count n m P) : AtLeast n m P := by
  obtain ⟨f,p,k,_⟩ := h
  exact ⟨f,p,k⟩

theorem AtLeast.le (h : AtLeast n m P) (c : Count n b P) : m ≤ b := by
  obtain ⟨f,p,k⟩ := h
  obtain ⟨g,_,_,r⟩ := c
  choose j s using fun i => r _ (p i)
  have inj : Function.Injective j := by
    intro a b eq
    apply k
    have q := s a
    rw [eq] at q
    exact q.trans (s b).symm
  simpa using Fintype.card_le_of_injective j inj

theorem Count.unique (c : Count n m P) (h : Count n b P) : m = b :=
  le_antisymm (c.atLeast.le h) (h.atLeast.le c)

end Squared
end
end Xu.Tiling
