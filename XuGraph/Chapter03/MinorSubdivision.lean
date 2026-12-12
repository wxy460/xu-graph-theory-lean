import XuGraph.Chapter03.Minors

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
universe u
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

namespace Pieces
variable {S : Set E} {e : E}

def tag : Pieces S → E × Bool
  | .inl d => (d.val,true)
  | .inr (d,b) => (d.val,b)

theorem tag_injective : Function.Injective (tag (S := S)) := by
  rintro (a|⟨a,b⟩) (d|⟨d,c⟩) h
  · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst h))
  · have k : d.val = a.val := (congrArg Prod.fst h).symm
    exact (a.property (k ▸ d.property)).elim
  · have k : a.val = d.val := congrArg Prod.fst h
    exact (d.property (k ▸ a.property)).elim
  have k : b = c := congrArg Prod.snd h
  exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst h)) k)

def retain (e : E) : Pieces S → Pieces (insert e S)
  | .inl d => if h : d.val = e then .inr (⟨e,mem_insert _ _⟩,true)
              else .inl ⟨d.val,fun w => (mem_insert_iff.mp w).elim h d.property⟩
  | .inr (d,b) => .inr (⟨d.val,mem_insert_of_mem e d.property⟩,b)

theorem tag_retain (e : E) (d : Pieces S) : tag (retain e d) = tag d := by
  rcases d with d|⟨d,b⟩
  · rw [retain]
    split
    · next h => simp [tag,h]
    rfl
  rfl

def front (S : Set E) (e : E) : Pieces (insert e S) := .inr (⟨e,mem_insert _ _⟩,false)

def skipFront (n : e ∉ S) : Pieces S ↪ {d // d ≠ front S e} where
  toFun d := ⟨retain e d,by
    intro r
    have h := (tag_retain e d).symm.trans (congrArg tag r)
    rcases d with d|⟨d,b⟩
    · exact Bool.noConfusion (show true = false from congrArg Prod.snd h)
    have k : d.val = e := congrArg Prod.fst h
    exact n (k ▸ d.property)⟩
  inj' a b h := tag_injective ((tag_retain e a).symm.trans
    ((congrArg tag (congrArg Subtype.val h)).trans (tag_retain e b)))

def retained (S : Set E) (e : E) (V : Type*) : V ⊕ ↥S ↪ V ⊕ ↥(insert e S) :=
  Function.Embedding.sumMap (Function.Embedding.refl _)
    (Set.embeddingOfSubset _ _ (subset_insert e S))

def middle (S : Set E) (e : E) (V : Type*) : V ⊕ ↥(insert e S) :=
  .inr ⟨e,mem_insert _ _⟩

def skipMiddle (V : Type*) (n : e ∉ S) :
    V ⊕ ↥S ↪ {v // v ≠ middle S e V} where
  toFun x := ⟨retained S e V x,by
    rcases x with v|d
    · exact Sum.inl_ne_inr
    intro r
    have k : d.val = e := congrArg Subtype.val (Sum.inr.inj r)
    exact n (k ▸ d.property)⟩
  inj' _ _ h := (retained _ _ _).injective (congrArg Subtype.val h)

end Pieces

open Pieces

theorem subdivide_step_minor (G : UGraph V E) {e : E} {S : Set E} (n : e ∉ S) :
    (G.subdivide S).MinorOf (G.subdivide (insert e S)) := by
  have p : (G.subdivide (insert e S)).ends (front S e) =
      s(Sum.inl (G.startAt e),middle S e V) := rfl
  have ne : Sum.inl (G.startAt e) ≠ middle S e V := Sum.inl_ne_inr
  apply MinorOf.contract ne p
  apply MinorOf.sub (φ := skipMiddle V n) (j := skipFront n)
  intro d
  have stay (x : V ⊕ ↥S) : identifyEnds ne (retained S e V x) = skipMiddle V n x :=
    identify_other _ (skipMiddle V n x).property
  change Sym2.map (skipMiddle V n) s(G.partStart S d,G.partFinish S d) =
    Sym2.map (identifyEnds ne) s(G.partStart _ (retain e d), G.partFinish _ (retain e d))
  rw [Sym2.map_mk,Sym2.map_mk]
  rcases d with a|⟨a,_|_⟩
  · rw [retain]
    split
    · next h =>
        change s(skipMiddle V n (.inl (G.startAt a.val)),skipMiddle V n (.inl (G.finishAt a.val))) =
          s(identifyEnds ne (middle S e V), identifyEnds ne (retained S e V (.inl (G.finishAt e))))
        rw [h,identify_self,stay]
        rfl
    exact congrArg₂ (fun a b => s(a,b)) (stay _).symm (stay _).symm
  · exact congrArg₂ (fun a b => s(a,b)) (stay _).symm (stay _).symm
  exact congrArg₂ (fun a b => s(a,b)) (stay _).symm (stay _).symm

theorem subdivide_minor (G : UGraph V E) (S : Set E) (a : S.Finite) :
    G.MinorOf (G.subdivide S) := by
  induction S, a using Set.Finite.induction_on with
  | empty =>
    let j : E ↪ Pieces (∅ : Set E) := ⟨fun e => .inl ⟨e,by simp⟩,
      fun _ _ h => congrArg Subtype.val (Sum.inl.inj h)⟩
    apply MinorOf.sub (φ := Function.Embedding.inl) (j := j)
    intro e
    rw [← G.at_pair,Sym2.map_mk]
    rfl
  | insert n _ ih => exact ih.trans (subdivide_step_minor G n)

variable {A B C D : Type u} {K : UGraph A B} {L : UGraph C D}

theorem Subdivision.minor (q : K.Subdivision L) : K.MinorOf L := by
  induction q with
  | refl => exact .refl _
  | split _ S n ih => exact ih.trans (subdivide_minor _ S n)
  | iso _ h ih => exact ih.trans (.iso h)

theorem ContainsSubdivision.minor (h : G.ContainsSubdivision K) : G.ContainsMinor K :=
  let ⟨_,_,_,q,_,_,m⟩ := h
  q.minor.lift m

theorem NoWagner.no_kuratowski (n : G.NoWagner) : G.NoKuratowski :=
  ⟨fun a => n.1 a.minor,fun a => n.2 a.minor⟩

theorem Kuratowski.wagner [Finite V] [Finite E] (k : G.Kuratowski) : G.Wagner :=
  ⟨Planar.no_wagner,fun n => k.mpr n.no_kuratowski⟩

theorem wagner_five [Fintype V] [Fintype E] (n : G.order ≤ 5) : G.Wagner :=
  (kuratowski_five n).wagner

end
end Xu.UGraph
