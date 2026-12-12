import XuGraph.Chapter03.PlanarPatch

namespace Xu.UGraph
open Set unitInterval
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S A B : Set V} {f g : Mark V E → ℂ}

theorem Patch.map (h : G.Patch S f) (φ : ℂ → ℂ) (c : Continuous φ) (i : Function.Injective φ) :
    G.Patch S (φ ∘ f) where
  inj _ a _ b m := h.inj a b (i m)
  cont e k := c.comp (h.cont e k)
  first e k := congrArg φ (h.first e k)
  last e k := congrArg φ (h.last e k)

theorem PlanarOn.half [Finite V] [Finite E] (p : G.PlanarOn S) (v : V) (h : v ∈ S) :
    ∃ f, G.Patch S f ∧ f (.inl v) = 0 ∧ ∀ z ∈ G.marks S, z ≠ .inl v → 0 < (f z).re := by
  let H := Subgraph.induced G.Inc S ⟨v,h⟩
  have a : G.Full H := fun _ t => t
  obtain ⟨R⟩ := p.restrict H Subset.rfl
  obtain ⟨T,k,b⟩ := R.right_half ⟨v,h⟩
  have eq : T.localMap (.inl v) = 0 := (T.local_vertex h).trans k
  refine ⟨T.localMap,T.local_patch a,eq,fun z m n => b _ (T.local_mem a z m) ?_⟩
  exact fun e => n ((T.local_patch a).inj m
    (show (.inl v : Mark V E) ∈ G.marks S from h) (e.trans eq.symm))

theorem PlanarOn.shifted [Finite V] [Finite E] (p : G.PlanarOn S) (n : S.Nonempty) :
    ∃ f, G.Patch S f ∧ ∀ z ∈ G.marks S, 0 < (f z).re := by
  obtain ⟨v,h⟩ := n
  obtain ⟨f,a,k,b⟩ := p.half v h
  refine ⟨_,a.map (fun z => z+1) (continuous_id.add continuous_const)
    (fun _ _ e => add_right_cancel e),fun z m => ?_⟩
  simp only [Function.comp_apply,Complex.add_re,Complex.one_re]
  by_cases r : z = .inl v
  · simp [r,k]
  exact add_pos (b z m r) one_pos

def chooseSide (G : UGraph V E) (A : Set V) (f g : Mark V E → ℂ) : Mark V E → ℂ
  | .inl v => if v ∈ A then f (.inl v) else g (.inl v)
  | .inr (e,t) => if G.inside A e then f (.inr (e,t)) else g (.inr (e,t))

theorem chooseSide_spec (cut : ∀ e, G.inside (A ∪ B) e → G.inside A e ∨ G.inside B e)
    (z : Mark V E) (m : z ∈ G.marks (A ∪ B)) :
    (z ∈ G.marks A ∧ G.chooseSide A f g z = f z) ∨
    (z ∈ G.marks B ∧ G.chooseSide A f g z = g z) := by
  rcases z with v|⟨e,t⟩
  · by_cases a : v ∈ A
    · exact .inl ⟨a,if_pos a⟩
    exact .inr ⟨(show v ∈ A ∪ B from m).resolve_left a,if_neg a⟩
  change G.inside (A ∪ B) e ∧ t ∈ Ioo (0 : I) 1 at m
  by_cases a : G.inside A e
  · exact .inl ⟨⟨a,m.2⟩,if_pos a⟩
  exact .inr ⟨⟨(cut e m.1).resolve_left a,m.2⟩,if_neg a⟩

theorem chooseSide_right (eq : ∀ v ∈ A ∩ B, f (.inl v) = g (.inl v))
    {v : V} (h : v ∈ B) : G.chooseSide A f g (.inl v) = g (.inl v) := by
  rw [chooseSide]
  split
  · exact eq _ ⟨by assumption,h⟩
  rfl

theorem Patch.join (a : G.Patch A f) (b : G.Patch B g)
    (cut : ∀ e, G.inside (A ∪ B) e → G.inside A e ∨ G.inside B e)
    (eq : ∀ v ∈ A ∩ B, f (.inl v) = g (.inl v))
    (cross : ∀ z ∈ G.marks A, ∀ w ∈ G.marks B, f z = g w → z = w) :
    G.PlanarOn (A ∪ B) := by
  refine ⟨G.chooseSide A f g,?_⟩
  constructor
  · intro z m w n k
    rcases chooseSide_spec (f := f) (g := g) cut z m with ⟨u,r⟩|⟨u,r⟩ <;>
      rcases chooseSide_spec (f := f) (g := g) cut w n with ⟨v,s⟩|⟨v,s⟩ <;>
      rw [r,s] at k
    · exact a.inj u v k
    · exact cross z u w v k
    · exact (cross w v z u k.symm).symm
    exact b.inj u v k
  · intro e h
    by_cases k : G.inside A e
    · simpa only [chooseSide,if_pos k] using a.cont e k
    simpa only [chooseSide,if_neg k] using b.cont e ((cut e h).resolve_left k)
  · intro e h
    by_cases k : G.inside A e
    · simp only [chooseSide,if_pos k,if_pos k.left,a.first e k]
    have j := (cut e h).resolve_left k
    rw [chooseSide_right eq j.left];simp only [chooseSide,if_neg k,b.first e j]
  intro e h
  by_cases k : G.inside A e
  · simp only [chooseSide,if_pos k,if_pos k.right,a.last e k]
  have j := (cut e h).resolve_left k
  rw [chooseSide_right eq j.right];simp only [chooseSide,if_neg k,b.last e j]

theorem PlanarOn.join [Finite V] [Finite E] (a : G.PlanarOn A) (b : G.PlanarOn B)
    (na : A.Nonempty) (nb : B.Nonempty) (one : (A ∩ B).Subsingleton)
    (cut : ∀ e, G.inside (A ∪ B) e → G.inside A e ∨ G.inside B e) :
    G.PlanarOn (A ∪ B) := by
  by_cases m : (A ∩ B).Nonempty
  · obtain ⟨x,h⟩ := m
    obtain ⟨f,p,e,u⟩ := a.half x h.1
    obtain ⟨g,q,k,v⟩ := b.half x h.2
    apply p.join (q.map (fun z => -z) continuous_neg neg_injective) cut
    · intro y l
      simp [one l h,e,k]
    intro z l w r eq
    have t := congrArg Complex.re eq
    simp only [Function.comp_apply,Complex.neg_re] at t
    by_cases hz : z = .inl x <;> by_cases hw : w = .inl x
    · exact hz.trans hw.symm
    · rw [hz,e,Complex.zero_re] at t;linarith [v w r hw]
    · rw [hw,k,Complex.zero_re] at t;linarith [u z l hz]
    linarith [u z l hz,v w r hw]
  obtain ⟨f,p,u⟩ := a.shifted na
  obtain ⟨g,q,v⟩ := b.shifted nb
  apply p.join (q.map (fun z => -z) continuous_neg neg_injective) cut
  · exact fun y l => (m ⟨y,l⟩).elim
  intro z l w r eq
  have t := congrArg Complex.re eq
  simp only [Function.comp_apply,Complex.neg_re] at t
  linarith [u z l,v w r]

end
end Xu.UGraph
