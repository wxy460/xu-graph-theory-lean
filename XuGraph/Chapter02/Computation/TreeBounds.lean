import XuGraph.Chapter02.Computation.TreeSequence

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {V E : Type} {G : UGraph V E} {S U : Set V} {x y : V} {t : ℕ → V}
open Finset

theorem forest_grow {F : Finset E} (h : (G.onEdges F).Forest)
    (s : (G.onEdges F).related.r x y) (z : V) (a : y = z ∨ G.Adj y z) :
    ∃ H : Finset E, (G.onEdges H).Forest ∧ H.card ≤ F.card+1 ∧
      (G.onEdges H).related.r x z ∧
      (∀ v, (G.onEdges F).related.r x v → (G.onEdges H).related.r x v) ∧
      ∀ e ∈ H, e ∈ F ∨ ∀ v, G.Inc e v → (G.onEdges H).related.r x v := by
  by_cases r : (G.onEdges F).related.r x z
  · exact ⟨F,h,Nat.le_succ _,r,fun _ => id,fun _ b => .inl b⟩
  obtain ⟨e,b⟩ := a.resolve_left (fun eq => r (eq ▸ s))
  let U := {v | (G.onEdges F).related.r x v}
  have miss : ∀ e ∈ F, e ∉ G.cut U := by
    intro i hi
    obtain ⟨⟨u,v⟩,eq⟩ := Sym2.mk_surjective (G.ends i)
    change s(u,v) = G.ends i at eq
    have q : (G.onEdges F).Adj u v := ⟨⟨i,hi⟩,eq.symm⟩
    exact (G.sides eq.symm).not.mpr (not_not.mpr
      ⟨fun t => Relation.ReflTransGen.tail t q,
       fun t => Relation.ReflTransGen.tail t ((G.onEdges F).adj_symm q)⟩)
  have cross : e ∈ G.cut U := (G.sides b).mpr fun q => r (q.mp s)
  have lift (v) : (G.onEdges F).related.r x v → (G.onEdges (insert e F)).related.r x v :=
    Relation.ReflTransGen.mono (r := (G.onEdges F).Adj) (p := (G.onEdges (insert e F)).Adj)
      (fun _ _ ⟨i,l⟩ => ⟨⟨i.val,mem_insert_of_mem i.property⟩,l⟩)
  have w : (G.onEdges (insert e F)).related.r x z :=
    Relation.ReflTransGen.tail (lift _ s) ⟨⟨e,mem_insert_self _ _⟩,b⟩
  refine ⟨_,G.forest_insert h miss cross,card_insert_le _ _,w,lift,fun i t => ?_⟩
  rcases mem_insert.mp t with rfl|l
  · right
    intro v u
    rw [UGraph.Inc,b,Sym2.mem_iff] at u
    rcases u with rfl|rfl
    · exact lift _ s
    exact w
  exact .inl l

theorem Parents.forest (p : Parents G.Adj t k) :
    ∃ F : Finset E, (G.onEdges F).Forest ∧ F.card ≤ k ∧
      ∀ v, v ∈ covered t k ∨ (∃ e ∈ F, G.Inc e v) → (G.onEdges F).related.r (t 0) v := by
  induction k with
  | zero =>
    refine ⟨∅,G.forest_on_iff.mpr (by simp),le_rfl,fun v h => ?_⟩
    simp [covered] at h
    exact h ▸ (G.onEdges ∅).related.refl _
  | succ k ih =>
    obtain ⟨F,h,n,l⟩ := ih fun i hi => p i (by omega)
    obtain ⟨j,jk,a⟩ := p (k+1) le_rfl (Nat.succ_pos k)
    have s := l (t j) (.inl ⟨j,by omega,rfl⟩)
    obtain ⟨H,b,m,q,f,d⟩ := forest_grow h s _ a
    refine ⟨H,b,by omega,fun v e => ?_⟩
    rcases e with ⟨i,hi,rfl⟩|⟨u,hu,g⟩
    · rcases hi.eq_or_lt with rfl|lt
      · exact q
      exact f _ (l _ (.inl ⟨i,by omega,rfl⟩))
    exact (d u hu).elim (fun j => f _ (l _ (.inr ⟨u,j,g⟩))) (fun z => z _ g)

def SmallConnection (G : UGraph V E) (S : Set V) (k : ℕ) :=
  S.Nonempty ∧ ∃ U : Set V, S ⊆ U ∧ G.Joined U ∧ U.ncard ≤ k+1

theorem connection_of_steiner [Finite V] {F : Finset E}
    (a : G.SteinerTree S F) (n : F.card ≤ k) : SmallConnection G S k := by
  obtain ⟨h,x,hx,p⟩ := a
  let H := G.onEdges F
  let L := H.component x
  letI : Fintype L.verts := Fintype.ofFinite _
  letI : Fintype L.edges := Fintype.ofFinite _
  have b := H.forest_iff_components.mp h x
  have e : Fintype.card L.edges + 1 = Fintype.card L.verts :=
    ((H.restrict L).tree_size.mp b).2
  have le : Fintype.card L.edges ≤ F.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_subtype_le _
  refine ⟨⟨x,hx⟩,L.verts,fun v hv => p v (.inl hv),?_,?_⟩
  · exact G.joined_of_reach (fun u : L.verts => u.val) (H.restrict L).Adj Subtype.property
      (fun v hv => ⟨⟨v,hv⟩,rfl⟩) (fun u v j => by
        obtain ⟨i,q⟩ := H.restrict_adj L u v j
        exact ⟨i.val,q⟩) b.1
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← e]
  omega

theorem connection_iff [Finite V] :
    SmallConnection G S k ↔ ∃ F, G.SteinerTree S F ∧ F.card ≤ k := by
  refine ⟨?_,fun ⟨_,h,m⟩ => connection_of_steiner h m⟩
  rintro ⟨⟨x,hx⟩,U,sub,h,l⟩
  obtain ⟨t,a,p,u⟩ := enumerate_all h (sub hx) l
  obtain ⟨F,b,n,r⟩ := p.forest
  exact ⟨F,⟨b,t 0,a.symm ▸ hx,fun v e => r v (e.imp_left fun z => u (sub z))⟩,n⟩


end

end Xu.Complexity.Stack
