import XuGraph.Chapter03.ThinCriterion
import XuGraph.Chapter01.WalkExamples
import XuGraph.Chapter01.Examples

namespace Xu.UGraph
open Set
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph V F} {σ : Equiv.Perm V}

def permutationGraph (G : UGraph V E) (σ : Equiv.Perm V) :
    UGraph (Bool × V) ((Bool × E) ⊕ V) :=
  ⟨G.vertices.map (Prod.mk false),
    Sum.elim (fun p => (G.ends p.2).map (Prod.mk p.1)) (fun x => s((false,x),(true,σ x)))⟩

def IsPermutationGraph (K : UGraph W F) : Prop :=
  ∃ (X Y : Type) (A : UGraph X Y) (f : Equiv.Perm X), (A.permutationGraph f).Isomorphic K

namespace Prism

def pentagon : Equiv.Perm (Fin 5) :=
  ⟨fun i => 3*i,fun i => 2*i,by unfold Function.LeftInverse; decide,by
    unfold Function.RightInverse Function.LeftInverse; decide⟩

def vertices : Equiv.Perm (Bool × Fin 5) :=
  ⟨fun p => (p.1,if p.1 then 2*p.2 else p.2),fun p => (p.1,if p.1 then 3*p.2 else p.2),
    by unfold Function.LeftInverse; decide,by unfold Function.RightInverse Function.LeftInverse; decide⟩

def edges : (Bool × Fin 5 ⊕ Fin 5) ≃ Fin 3 × Fin 5 :=
  ⟨Sum.elim (fun p => if p.1 then (1,2*p.2) else (0,p.2)) (fun v => (2,v)),
    fun p => if p.1 = 0 then .inl (false,p.2) else
      if p.1 = 1 then .inl (true,3*p.2) else .inr p.2,
    by unfold Function.LeftInverse; decide,by unfold Function.RightInverse Function.LeftInverse; decide⟩

def petersenIso : ((cycleGraph 4).permutationGraph pentagon).Iso petersen :=
  ⟨vertices,edges,by decide⟩

theorem petersen_perm : petersen.IsPermutationGraph :=
  ⟨_,_,cycleGraph 4,pentagon,⟨petersenIso⟩⟩

def copy (b : Bool) : V ↪ Bool × V := ⟨Prod.mk b,fun _ _ h => (Prod.mk.inj h).2⟩

def side (b : Bool) : E ↪ Bool × E ⊕ V :=
  ⟨fun e => .inl (b,e),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

theorem preserve (G : UGraph V E) (σ : Equiv.Perm V) (b : Bool) :
    G.Preserves (G.permutationGraph σ) (copy b) (side b) := fun _ => rfl

theorem same (G : UGraph V E) (σ : Equiv.Perm V) (b : Bool) (x y : V) :
    (G.permutationGraph σ).Adj (b,x) (b,y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨⟨a,e⟩|v,h⟩
    · exact ⟨e,by
        change (G.ends e).map (Prod.mk a) = _ at h
        simpa [Sym2.map_map,Function.comp_def] using congrArg (Sym2.map Prod.snd) h⟩
    cases b <;> simp [permutationGraph] at h
  rintro ⟨e,h⟩
  exact ⟨.inl (b,e),congrArg (Sym2.map (Prod.mk b)) h⟩

theorem across (G : UGraph V E) (σ : Equiv.Perm V) (x y : V) :
    (G.permutationGraph σ).Adj (false,x) (true,y) ↔ σ x = y := by
  constructor
  · rintro ⟨⟨a,e⟩|v,h⟩
    · cases a <;> simp [permutationGraph,← G.at_pair e] at h
    simp [permutationGraph] at h
    exact h.1 ▸ h.2
  rintro rfl
  exact ⟨.inr x,rfl⟩

theorem swap (p : (G.permutationGraph σ).Planar) [Finite V] [Finite E] :
    (G.permutationGraph σ.symm).Planar := by
  let f : (Bool × V) ↪ Bool × V := ⟨fun a => (!a.1,a.2),by
    rintro ⟨a,u⟩ ⟨b,v⟩ h; simpa using h⟩
  apply p.of_loopless_adj f
  rintro ⟨_|_,x⟩ ⟨_|_,y⟩ _ a
  · exact (same _ _ true _ _).mpr ((same _ _ _ _ _).mp a)
  · exact (G.permutationGraph σ).adj_symm ((across _ _ _ _).mpr
      (σ.symm_apply_eq.mp ((across _ _ _ _).mp a)).symm)
  · exact (across _ _ _ _).mpr (σ.symm_apply_eq.mp
      ((across _ _ _ _).mp ((G.permutationGraph σ.symm).adj_symm a))).symm
  exact (same _ _ false _ _).mpr ((same _ _ _ _ _).mp a)

theorem mono [Finite V] [Finite E] [Finite F] (p : (G.permutationGraph σ).Planar)
    (h : ∀ x y, x ≠ y → H.Adj x y → G.Adj x y) : (H.permutationGraph σ).Planar := by
  apply p.of_loopless_adj (Function.Embedding.refl _)
  rintro ⟨_|_,x⟩ ⟨_|_,y⟩ n a
  · exact (same _ _ false _ _).mpr (h _ _ (fun d => n (d ▸ rfl)) ((same _ _ _ _ _).mp a))
  · exact (across _ _ _ _).mpr ((across _ _ _ _).mp a)
  · exact (G.permutationGraph σ).adj_symm ((across _ _ _ _).mpr
      ((across _ _ _ _).mp ((H.permutationGraph σ).adj_symm a)))
  exact (same _ _ true _ _).mpr (h _ _ (fun d => n (d ▸ rfl)) ((same _ _ _ _ _).mp a))

theorem joined (σ : Equiv.Perm V) {S : Set V} (j : G.Joined S) (b : Bool) :
    (G.permutationGraph σ).Joined (Prod.mk b '' S) :=
  j.image (fun x y a => .inr ((same G σ b x y).mpr a))

theorem apex_minor [Finite V] (σ : Equiv.Perm V) (s : G.Simple) (h : G.Joined univ) :
    G.apex.MinorOf (G.permutationGraph σ) := by
  let L : Option V → Set (Bool × V) := fun u => u.elim (Prod.mk true '' univ) (fun v => {(false,v)})
  apply MinorModel.minor (B := L) _ (apex_simple s)
  have m (v : V) : (G.permutationGraph σ).AdjSets (L (some v)) (L none) :=
    ⟨_,rfl,_,mem_image_of_mem _ (mem_univ (σ v)),.inr v,rfl⟩
  haveI := G.vertices
  constructor
  · rintro (_|v)
    · exact univ_nonempty.image _
    exact singleton_nonempty _
  · rintro (_|v)
    · exact joined σ h true
    exact .singleton _ _
  · rintro (_|v) (_|w) a i j
    · rfl
    · obtain ⟨x,_,rfl⟩ := i;cases (show (true,x) = (false,w) from j)
    · obtain ⟨x,_,rfl⟩ := j;cases (show (true,x) = (false,v) from i)
    exact congrArg some (Prod.mk.inj ((show a = (false,v) from i).symm.trans j)).2
  rintro (_|v) (_|w) a
  · exact (distinct_adj (apex_simple s) a rfl).elim
  · exact (m w).symm
  · exact m v
  exact adj_singletons ((same _ _ _ _ _).mpr ((G.apex_adj v w).mp a))

theorem outer [Finite V] [Finite E] (s : G.Simple) (h : G.Joined univ)
    (p : (G.permutationGraph σ).Planar) : G.Outerplanar :=
  (outer_iff_apex G).mpr ((apex_minor σ s h).planar p)

end Prism
end Xu.UGraph
