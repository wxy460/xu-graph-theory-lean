import XuGraph.Chapter02.MissingEdgeTrees
import XuGraph.Chapter01.Operations

namespace Xu
open Finset Function
variable {V E : Type*}

def liftEdges (a : E) : Finset {e // e ≠ a} → Finset E :=
  Finset.map (Embedding.subtype (fun e => e ≠ a))

theorem outside_lift (a : E) (F : Finset {e // e ≠ a}) : a ∉ liftEdges a F := by
  intro m
  obtain ⟨b,_,h⟩ := mem_map.mp m
  exact b.property h

theorem lift_of_avoiding [DecidableEq E] (a : E) {F : Finset E} (z : a ∉ F) :
    liftEdges a (F.subtype (· ≠ a)) = F :=
  subtype_map_of_mem fun _ m eq => z (eq ▸ m)

theorem lift_insert_injective [DecidableEq E] (a : E) :
    Injective (fun F => insert a (liftEdges a F)) := by
  intro F T h
  have e := congrArg (fun s : Finset E => s.erase a) h
  simp only [erase_insert (outside_lift _ _)] at e
  exact map_injective _ e

namespace DGraph
variable (D : DGraph V E) {a : E}

def crosses (e : E) (S : Set V) := ¬(D.tail e ∈ S ↔ D.head e ∈ S)

theorem tree_criterion [Fintype V] (F : Finset E) :
    D.underlying.SpanningTree F ↔
      (∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → ∃ b ∈ F, D.crosses b S) ∧
      F.card + 1 = D.order := by
  rw [UGraph.SpanningTree,UGraph.tree_size,UGraph.connected_iff_cut,UGraph.size,Fintype.card_coe]
  refine and_congr_left' ?_
  constructor
  · intro c S m n
    obtain ⟨e,u⟩ := c S m n
    exact ⟨e,e.property,(D.underlying.sides (e := e.val) rfl).mp u⟩
  rintro c S m n
  obtain ⟨e,h,v⟩ := c S m n
  exact ⟨⟨e,h⟩,(D.underlying.sides (e := e) rfl).mpr v⟩

theorem tree_delete_iff [Fintype V] (F : Finset {e // e ≠ a}) :
    (D.deleteArc a).underlying.SpanningTree F ↔ D.underlying.SpanningTree (liftEdges a F) := by
  rw [tree_criterion,tree_criterion,liftEdges,card_map]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro c S m n
    obtain ⟨e,h,v⟩ := c S m n
    exact ⟨e,mem_map.mpr ⟨e,h,rfl⟩,v⟩
  intro c S m n
  obtain ⟨e,h,v⟩ := c S m n
  obtain ⟨b,l,rfl⟩ := mem_map.mp h
  exact ⟨b,l,v⟩

variable [DecidableEq V] (p : ¬D.Loop a)

def identify (p : ¬D.Loop a) := merge (D.tail a) (D.head a) p

def contractArc (p : ¬D.Loop a) : DGraph {x // x ≠ D.head a} {e // e ≠ a} :=
  ⟨⟨⟨D.tail a,p⟩⟩,fun e => (D.identify p (D.tail e),D.identify p (D.head e))⟩

theorem identify_fixed (u : {x // x ≠ D.head a}) : D.identify p u = u :=
  dif_neg u.property

theorem identify_ends : D.identify p (D.tail a) = D.identify p (D.head a) := by
  simp [identify,merge,show D.tail a ≠ D.head a from p]

theorem contracted_order [Fintype V] : (D.contractArc p).order + 1 = D.order := by
  haveI := D.vertices
  have e := Fintype.card_subtype_compl (fun x => x = D.head a)
  rw [Fintype.card_subtype_eq] at e
  exact (congrArg (· + 1) e).trans (Nat.sub_add_cancel Fintype.card_pos)

theorem respects_identification {S : Set V} (h : ¬D.crosses a S) (v : V) :
    (D.identify p v).val ∈ S ↔ v ∈ S := by
  by_cases eq : v = D.head a
  · subst v
    rw [identify,merge,dif_pos rfl]
    exact not_not.mp h
  rw [identify,merge,dif_neg eq]

theorem tree_contract_iff [Fintype V] [DecidableEq E] (F : Finset {e // e ≠ a}) :
    (D.contractArc p).underlying.SpanningTree F ↔
      D.underlying.SpanningTree (insert a (liftEdges a F)) := by
  rw [tree_criterion,tree_criterion,card_insert_of_notMem (outside_lift _ _),liftEdges,card_map]
  refine and_congr ?_ (by have := D.contracted_order p;omega)
  constructor
  · rintro c S ⟨x,hx⟩ ⟨y,hy⟩
    by_cases h : D.crosses a S
    · exact ⟨a,mem_insert_self _ _,h⟩
    let T := {u : {v // v ≠ D.head a} | u.val ∈ S}
    have m (v : V) : D.identify p v ∈ T ↔ v ∈ S := D.respects_identification p h v
    obtain ⟨b,t,k⟩ := c T ⟨_,(m x).mpr hx⟩ ⟨D.identify p y,fun l => hy ((m y).mp l)⟩
    refine ⟨b,mem_insert_of_mem (mem_map.mpr ⟨b,t,rfl⟩),?_⟩
    exact fun v => k ((m _).trans (v.trans (m _).symm))
  rintro c S ⟨x,hx⟩ ⟨y,hy⟩
  let T := D.identify p ⁻¹' S
  have m (v : {u // u ≠ D.head a}) : v.val ∈ T ↔ v ∈ S := by
    rw [show T = D.identify p ⁻¹' S from rfl,Set.mem_preimage,D.identify_fixed]
  obtain ⟨b,t,k⟩ := c T ⟨_,(m x).mpr hx⟩ ⟨y.val,fun l => hy ((m y).mp l)⟩
  rcases mem_insert.mp t with rfl|w
  · exact (k (by simp only [T,Set.mem_preimage,D.identify_ends p])).elim
  obtain ⟨e,h,rfl⟩ := mem_map.mp w
  exact ⟨e,h,k⟩

variable [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
theorem delete_tree_count (a : E) :
    (D.deleteArc a).treeCount = #{F ∈ D.underlying.spanningTrees | a ∉ F} := by
  have eq : (D.deleteArc a).underlying.spanningTrees.image (liftEdges a) =
      D.underlying.spanningTrees.filter (fun F => a ∉ F) := by
    ext F
    rw [mem_image,mem_filter,UGraph.trees_mem]
    constructor
    · rintro ⟨T,m,rfl⟩
      exact ⟨(D.tree_delete_iff T).mp (UGraph.trees_mem _ |>.mp m),outside_lift _ _⟩
    rintro ⟨h,z⟩
    refine ⟨F.subtype (· ≠ a),?_,lift_of_avoiding _ z⟩
    rw [UGraph.trees_mem,D.tree_delete_iff,lift_of_avoiding _ z]
    exact h
  rw [← eq,card_image_of_injective _ (show Injective (liftEdges a) from map_injective _)]
  rfl

theorem contract_tree_count :
    (D.contractArc p).treeCount = #{F ∈ D.underlying.spanningTrees | a ∈ F} := by
  have eq : (D.contractArc p).underlying.spanningTrees.image (fun F => insert a (liftEdges a F)) =
      D.underlying.spanningTrees.filter (fun F => a ∈ F) := by
    ext F
    rw [mem_image,mem_filter,UGraph.trees_mem]
    constructor
    · rintro ⟨T,m,rfl⟩
      exact ⟨(D.tree_contract_iff p T).mp (UGraph.trees_mem _ |>.mp m),mem_insert_self _ _⟩
    rintro ⟨h,z⟩
    let T := (F.erase a).subtype (· ≠ a)
    have b : insert a (liftEdges a T) = F := by
      rw [show liftEdges a T = F.erase a from lift_of_avoiding a (notMem_erase _ _),insert_erase z]
    exact ⟨T,(UGraph.trees_mem _).mpr ((D.tree_contract_iff p _).mpr (b.symm ▸ h)),b⟩
  rw [← eq,card_image_of_injective _ (lift_insert_injective a)]
  rfl

theorem deletion_contraction :
    D.treeCount = (D.contractArc p).treeCount + (D.deleteArc a).treeCount := by
  rw [contract_tree_count,delete_tree_count,card_filter_add_card_filter_not]
  rfl

end DGraph
end Xu
