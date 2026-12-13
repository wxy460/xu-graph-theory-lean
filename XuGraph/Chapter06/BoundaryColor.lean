import XuGraph.Chapter06.Reducible
import XuGraph.Chapter06.CriticalSeparator

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

variable {S T U : Set V}

structure Cap (G : UGraph V E) (S T : Set V) where
  sub : S ⊆ T
  hub : G.Cluster
  off : Disjoint hub.carrier T
  meet : ∀ v ∈ S, G.AdjSets hub.carrier {v}

theorem Cap.small (b : G.Cap S T) : T ≠ univ := by
  obtain ⟨v,i⟩ := b.hub.some
  exact fun e => disjoint_left.mp b.off i (by rw [e];trivial)

namespace MinimumFour
variable [Fintype V] [Fintype E]

theorem on_clusters (h : G.MinimumFour) (l : U.Nonempty) (s : U ≠ univ) (D : V → Set V)
    (mem : ∀ v ∈ U, v ∈ D v) (j : ∀ v ∈ U, G.Joined (D v))
    (d : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (D u) (D v)) :
    ∃ c : V → Fin 4, ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.AdjSets (D u) (D v) → c u ≠ c v := by
  letI := l.to_subtype
  let K : SimpleGraph U := {
    Adj u v := u ≠ v ∧ G.AdjSets (D u) (D v)
    symm := fun _ _ k => ⟨k.1.symm,k.2.symm⟩
    loopless := ⟨fun _ k => k.1 rfl⟩ }
  letI := Fintype.ofFinite K.edgeSet
  have m : G.MinorModel (asGraph K) (fun v => D v.val) :=
    MinorModel.of_disjoint (fun v => ⟨v.val,mem v v.property⟩) (fun v => j v v.property)
      (fun i u n => d _ i.property _ u.property (fun w => n (Subtype.ext w)))
      (fun k => ((asGraph_adj _ _ _).mp k).2)
  obtain ⟨x,_,a⟩ := not_subset.mp (show ¬ univ ⊆ U from fun i => s (eq_univ_of_univ_subset i))
  have lt : (asGraph K).order < G.order :=
    Fintype.card_subtype_lt (x := x) (p := (· ∈ U)) a
  obtain ⟨c,q⟩ := h.2.2.2 _ lt (asGraph_simple K) ((m.minor (asGraph_simple K)).planar h.2.1)
  refine ⟨fun v => if i : v ∈ U then c ⟨v,i⟩ else 0,?_⟩
  intro u a v b n i
  simp only [dif_pos a,dif_pos b]
  exact q _ _ ((asGraph_adj _ _ _).mpr ⟨fun e => n (congrArg Subtype.val e),i⟩)

def SamePair (S : Set V) (x y : V) (c : V → Fin 4) :=
  c x = c y ∧ ∀ z ∈ S, z ≠ x → z ≠ y → c x ≠ c z

theorem pair (h : G.MinimumFour) (a : G.Cap S T)
    (i : x ∈ S) (j : y ∈ S) (n : x ≠ y) (f : ¬G.Adj x y) :
    ∃ c : V → Fin 4, G.ProperOn T c ∧ SamePair S x y c := by
  let U := T \ {y}
  let B := (a.hub.carrier ∪ {x}) ∪ {y}
  have m : G.Joined B := (a.hub.conn.of_edge (Joined.singleton G x) (a.meet x i)).of_edge
    (Joined.singleton G y) ((a.meet y j).mono subset_union_left Subset.rfl)
  let D (v : V) := if v = x then B else {v}
  have dx : D x = B := if_pos rfl
  have on (v : V) : v ∈ D v := by
    by_cases r : v = x
    · rw [r,dx]
      exact .inl (.inr rfl)
    rw [show D v = {v} from if_neg r];rfl
  have off (v : V) (t : v ∈ U) (g : v ≠ x) : v ∉ B := by
    rintro ((q|q)|q)
    · exact disjoint_left.mp a.off q t.1
    · exact g q
    exact t.2 q
  have d (u : V) (p : u ∈ U) (v : V) (q : v ∈ U) (e : u ≠ v) : Disjoint (D u) (D v) := by
    by_cases r : u = x
    · subst u
      rw [dx,show D v = {v} from if_neg e.symm]
      exact disjoint_singleton_right.mpr (off v q e.symm)
    rw [show D u = {u} from if_neg r,disjoint_singleton_left]
    by_cases k : v = x
    · rw [k,dx]
      exact off _ p r
    rw [show D v = {v} from if_neg k]
    exact e
  have u : x ∈ U := ⟨a.sub i,n⟩
  obtain ⟨c,k⟩ := h.on_clusters ⟨x,u⟩ (fun e => (show y ∈ U by rw [e];trivial).2 rfl) D
    (fun v _ => on v) (by
      intro v _
      by_cases b : v = x
      · rwa [b,dx]
      rw [show D v = {v} from if_neg b]
      exact Joined.singleton _ _) d
  let r (v : V) := if v = y then x else v
  have rx : r x = x := if_neg n
  have ry : r y = x := if_pos rfl
  have im (v) (t : v ∈ T) : r v ∈ U ∧ v ∈ D (r v) := by
    by_cases b : v = y
    · rw [b,ry,dx];exact ⟨u,.inr rfl⟩
    rw [show r v = v from if_neg b];exact ⟨⟨t,b⟩,on _⟩
  refine ⟨c ∘ r,?_,?_⟩
  · intro v p w q e
    obtain ⟨g,l⟩ := im _ p
    obtain ⟨g',l'⟩ := im _ q
    apply k _ g _ g' _ ⟨v,l,w,l',e⟩
    have ne := distinct_adj h.1 e
    have b : ¬G.Adj y x := fun w => f (G.adj_symm w)
    unfold r
    split_ifs <;> grind
  simp only [SamePair,Function.comp_apply,rx,ry,true_and]
  intro z b l t
  rw [show r z = z from if_neg t]
  apply k x u z ⟨a.sub b,t⟩ l.symm
  rw [dx]
  exact (a.meet z b).mono (fun _ w => .inl (.inl w)) (singleton_subset_iff.mpr (on z))

end MinimumFour

end

end Xu.UGraph
