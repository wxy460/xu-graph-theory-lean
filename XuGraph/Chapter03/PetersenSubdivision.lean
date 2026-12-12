import XuGraph.Chapter03.Subdivisions
import XuGraph.Chapter03.MinimalNonplanar
import XuGraph.Chapter03.CrossingExamples

namespace Xu.UGraph
open Set
universe u
section
variable {V E : Type u} {G : UGraph V E} {W F : Type*} {H : UGraph W F}

theorem ContainsSubdivision.one_round (s : G.Simple) (S : Set E) (a : S.Finite)
    (φ : V ⊕ ↥S ↪ W)
    (whole : ∀ e, e ∉ S → ∀ x y, G.ends e = s(x,y) → H.Adj (φ (.inl x)) (φ (.inl y)))
    (half : ∀ e : ↥S, ∀ x, G.Inc e.val x → H.Adj (φ (.inl x)) (φ (.inr e))) :
    H.ContainsSubdivision G := by
  apply ContainsSubdivision.of_adj (.split .refl S a) (subdivide_simple s S) φ
  have m (i : Pieces S) : H.Adj (φ (G.partStart S i)) (φ (G.partFinish S i)) := by
    rcases i with e|⟨e,_|_⟩
    · exact whole e.val e.property _ _ (G.at_pair e.val).symm
    · exact half e _ (G.ends e.val).out_fst_mem
    exact H.adj_symm (half e _ (G.ends e.val).out_snd_mem)
  rintro x y ⟨i,h⟩
  rcases Sym2.eq_iff.mp (show s(G.partStart S i,G.partFinish S i) = s(x,y) from h)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact m i
  exact H.adj_symm (m i)

end

variable {V E : Type*} {G : UGraph V E}

def NoKuratowski (G : UGraph V E) :=
  ¬G.ContainsSubdivision (Grid.graph Grid.k5E) ∧
  ¬G.ContainsSubdivision (biclique (Fin 3))

def Kuratowski (G : UGraph V E) := G.Planar ↔ G.NoKuratowski

theorem Planar.no_kuratowski (p : G.Planar) : G.NoKuratowski :=
  ⟨fun k => k.nonplanar (nonplanar_complete_five Grid.k5_complete (by decide)) p,
    fun k => k.nonplanar nonplanar_biclique_three p⟩

theorem contains_complete_five [Fintype V] (s : G.Complete) (n : G.order = 5) :
    G.ContainsSubdivision (Grid.graph Grid.k5E) := by
  let φ := (Fintype.equivFinOfCardEq (show Fintype.card V = 5 from n)).symm
  exact ContainsSubdivision.of_adj .refl Grid.k5_complete.1 φ.toEmbedding
    (fun _ _ h => s.2 _ _ (φ.injective.ne (distinct_adj Grid.k5_complete.1 h)))

theorem fig314 : ((Grid.graph Grid.k5E).splitEdge 0).Nonplanar :=
  (splitEdge_subdivision _ _).nonplanar (nonplanar_complete_five Grid.k5_complete (by decide))

namespace Fig315

abbrev marked : Set (Fin 3 × Fin 3) := {e | e.1 ≠ 0 ∧ e.2 ≠ 0}

def base : Fin 3 ⊕ Fin 3 → Bool × Fin 5
  | .inl i => ![(false,0),(true,3),(true,2)] i
  | .inr i => ![(true,0),(false,4),(false,1)] i

def added (e : ↥marked) : Bool × Fin 5 :=
  if e.val.1 = 1 then (if e.val.2 = 1 then (false,3) else (true,1))
  else (if e.val.2 = 1 then (true,4) else (false,2))

def label := Sum.elim base added

instance : DecidablePred (· ∈ marked) := fun e =>
  inferInstanceAs (Decidable (e.1 ≠ 0 ∧ e.2 ≠ 0))

theorem label_injective : Function.Injective label := by
  unfold Function.Injective
  decide +kernel

theorem unmarked : ∀ e : Fin 3 × Fin 3, e ∉ marked →
    petersen.Adj (base (.inl e.1)) (base (.inr e.2)) := by
  unfold Adj
  decide +kernel

theorem marked_edges : ∀ e : ↥marked,
    petersen.Adj (base (.inl e.val.1)) (added e) ∧
    petersen.Adj (base (.inr e.val.2)) (added e) := by
  unfold Adj
  decide +kernel

theorem subdivision : petersen.ContainsSubdivision (biclique (Fin 3)) := by
  apply ContainsSubdivision.one_round (biclique_simple _) marked (Set.toFinite _)
    ⟨label,label_injective⟩
  · intro e m x y h
    change s(Sum.inl e.1,Sum.inr e.2) = s(x,y) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact unmarked e m
    exact petersen.adj_symm (unmarked e m)
  intro e x h
  change x ∈ s(Sum.inl e.val.1,Sum.inr e.val.2) at h
  rcases Sym2.mem_iff.mp h with rfl|rfl
  · exact (marked_edges e).1
  exact (marked_edges e).2

theorem nonplanar : petersen.Nonplanar := subdivision.nonplanar nonplanar_biclique_three

def route (e : Fin 3 × Fin 3) : List (Bool × Fin 5) :=
  [base (.inl e.1)] ++ (if h : e ∈ marked then [added ⟨e,h⟩] else []) ++ [base (.inr e.2)]

def used (e : Fin 3 × Fin 3) :=
  ((route e).zip (route e).tail).map fun p => s(p.1,p.2)

def removed : List (Sym2 (Bool × Fin 5)) :=
  [s((true,4),(true,1)),s((false,3),(false,2))]

set_option maxHeartbeats 3000000 in
theorem coverage : ∀ x y,
    petersen.Adj x y ↔ s(x,y) ∈ removed ∨ ∃ e, s(x,y) ∈ used e := by
  unfold Adj
  decide +kernel

theorem disjoint_routes : ∀ i j, ∀ p ∈ used i, p ∈ used j → i = j := by
  have h : ∀ i j, (used i).all (fun p => decide (p ∈ used j → i = j)) = true := by
    decide +kernel
  intro i j p m
  exact of_decide_eq_true (List.all_eq_true.mp (h i j) _ m)

theorem omitted : ∀ i, ∀ p ∈ removed, p ∉ used i := by
  have h : ∀ i, removed.all (fun p => decide (p ∉ used i)) = true := by decide +kernel
  exact fun i p m => of_decide_eq_true (List.all_eq_true.mp (h i) _ m)

end Fig315
end Xu.UGraph
