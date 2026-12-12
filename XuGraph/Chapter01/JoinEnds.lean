import XuGraph.Chapter01.Meyniel
import XuGraph.Chapter01.Induced

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) [DecidableEq V] {x y : V}

abbrev Remaining (y : V) := {v : V // v ≠ y}

def arrival (x y : V) (w : Remaining y) := if w.val = x then y else w.val

theorem arrival_ne (xy : x ≠ y) (v : Remaining y) : arrival x y v ≠ x := by
  unfold arrival
  split
  · exact xy.symm
  exact ‹_›

theorem arrival_eq (w : Remaining y) : arrival x y w = y ↔ w.val = x := by
  by_cases h : w.val = x <;> simp [arrival,h,w.property]

theorem arrival_injective (x y : V) : Function.Injective (arrival x y) := by
  intro u v eq
  by_cases h : u.val = x
  · exact Subtype.ext (h.trans ((arrival_eq v).mp (eq.symm.trans ((arrival_eq u).mpr h))).symm)
  have k : v.val ≠ x := fun k => h ((arrival_eq u).mp (eq.trans ((arrival_eq v).mpr k)))
  exact Subtype.ext (by simpa [arrival,h,k] using eq)

theorem arrival_range (xy : x ≠ y) {a : V} (ne : a ≠ x) : ∃ v, arrival x y v = a := by
  by_cases h : a = y
  · exact ⟨⟨x,xy⟩,by simp [arrival,h]⟩
  exact ⟨⟨a,h⟩,by simp [arrival,ne]⟩

def joinEnds (x y : V) : LooplessRel (Remaining y) where
  adj u v := u ≠ v ∧ D.Arc u.val (arrival x y v)
  irrefl _ h := h.1 rfl

theorem joined_distinct {u v : Remaining y} (ne : u ≠ v) : u.val ≠ arrival x y v := by
  unfold arrival
  split
  · exact u.property
  exact fun e => ne (Subtype.ext e)

variable [Fintype V] [Fintype E]

theorem remain_card (y : V) : Fintype.card (Remaining y) = Fintype.card V - 1 := by
  change Fintype.card {v : V // ¬v = y} = _
  rw [Fintype.card_subtype_compl (fun v => v = y)]
  simp

theorem join_out (s : D.Simple) (xy : x ≠ y) [Nonempty (Remaining y)] (u : Remaining y) :
    D.outDegree u.val ≤ (D.joinEnds x y).digraph.outDegree u + 1 := by
  let H := D.joinEnds x y
  let S := univ.filter (fun v => H.digraph.Arc u v)
  let loss := if u.val = x then y else x
  have sub : univ.filter (D.Arc u.val) ⊆ insert loss (S.image (arrival x y)) := by
    intro a m
    have arc := (mem_filter.mp m).2
    have diff : a ≠ u.val := fun e => no_self s u.val (e ▸ arc)
    by_cases gone : a = loss
    · exact mem_insert.mpr (.inl gone)
    have ax : a ≠ x := by
      by_cases k : u.val = x
      · exact k ▸ diff
      simpa [loss,k] using gone
    obtain ⟨v,rfl⟩ := arrival_range xy ax
    have ne : u ≠ v := by
      rintro rfl
      by_cases k : u.val = x
      · exact gone (by simp [arrival,loss,k])
      exact diff (by simp [arrival,k])
    exact mem_insert_of_mem (mem_image.mpr ⟨v,mem_filter.mpr
      ⟨mem_univ _,(H.digraph_arc _ _).mpr ⟨ne,arc⟩⟩,rfl⟩)
  rw [D.out_card s,H.digraph.out_card H.digraph_simple]
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_image_le))

theorem join_in (s : D.Simple) (x : V) [Nonempty (Remaining y)] (v : Remaining y) :
    D.inDegree (arrival x y v) ≤ (D.joinEnds x y).digraph.inDegree v + 1 := by
  let H := D.joinEnds x y
  let S := univ.filter (fun u => H.digraph.Arc u v)
  let loss := if v.val = x then x else y
  have sub : univ.filter (fun a => D.Arc a (arrival x y v)) ⊆ insert loss (S.image Subtype.val) := by
    intro a m
    have arc := (mem_filter.mp m).2
    have diff : a ≠ arrival x y v := fun e => no_self s a (e.symm ▸ arc)
    by_cases gone : a = loss
    · exact mem_insert.mpr (.inl gone)
    have ay : a ≠ y := by
      by_cases k : v.val = x
      · simpa [arrival,k] using diff
      simpa [loss,k] using gone
    let u : Remaining y := ⟨a,ay⟩
    have ne : u ≠ v := by
      intro e
      have hv : a = v.val := congrArg Subtype.val e
      by_cases k : v.val = x
      · exact gone (by simp [loss,k,hv])
      exact diff (by simp [arrival,k,hv])
    exact mem_insert_of_mem (mem_image.mpr ⟨u,mem_filter.mpr
      ⟨mem_univ _,(H.digraph_arc _ _).mpr ⟨ne,arc⟩⟩,rfl⟩)
  rw [in_card s,in_card H.digraph_simple]
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.succ_le_succ card_image_le))

def EndCondition := ∀ x y, x ≠ y → ¬D.Arc x y → D.order + 1 ≤ D.outDegree x + D.inDegree y

theorem joined_woodall (s : D.Simple) (xy : x ≠ y) [Nonempty (Remaining y)]
    (high : D.EndCondition) : (D.joinEnds x y).digraph.WoodallCondition := by
  intro u v ne miss
  have a := D.join_out s xy u
  have b := D.join_in s x v
  have k := high u.val (arrival x y v) (joined_distinct ne)
    (fun arc => miss (((D.joinEnds x y).digraph_arc _ _).mpr ⟨ne,arc⟩))
  rw [order,remain_card]
  unfold order at k
  omega

omit [Fintype V] [Fintype E] in
theorem lift_run [Nonempty (Remaining y)] {u v : Remaining y} (endx : v.val = x)
    (p : (D.joinEnds x y).digraph.DirectedWalk u v) (nd : p.Simple) :
    ∃ q : D.DirectedWalk (arrival x y u) (arrival x y v),
      q.vertices = p.vertices.map (arrival x y) := by
  induction p with
  | nil => exact ⟨.nil _,rfl⟩
  | @cons a b v e step p ih =>
    obtain ⟨absent,simple⟩ := List.nodup_cons.mp nd
    have ne : a.val ≠ x := fun eq => absent
      ((show v = a from Subtype.ext (endx.trans eq.symm)) ▸ p.end_mem)
    have arc : D.Arc a.val (arrival x y b) :=
      (((D.joinEnds x y).digraph_arc a b).mp ⟨e,step⟩).2
    have first : arrival x y a = a.val := if_neg ne
    obtain ⟨d,h⟩ : D.Arc (arrival x y a) (arrival x y b) := by rwa [first]
    obtain ⟨q,eq⟩ := ih endx simple
    exact ⟨.cons d h q,congrArg (List.cons _) eq⟩

omit [Fintype V] [Fintype E] in
theorem open_joined (xy : x ≠ y) [Nonempty (Remaining y)]
    {v : Remaining y} (endx : v.val = x)
    (p : (D.joinEnds x y).digraph.DirectedWalk v v) (hp : p.HamiltonCycle) :
    Chain.HamiltonPath D.step x y := by
  cases p with
  | nil => exact (Nat.lt_irrefl 0 hp.1.1).elim
  | @cons v b _ e step p =>
    obtain ⟨q,eq⟩ := D.lift_run endx p hp.1.2.1
    have arc : D.Arc v.val (arrival x y b) :=
      (((D.joinEnds x y).digraph_arc v b).mp ⟨e,step⟩).2
    rw [endx] at arc
    obtain ⟨d,h⟩ := arc
    let w : D.DirectedWalk x (arrival x y v) := .cons d h q
    have nd : w.Simple := by
      rw [Chain.Simple,show w.vertices = x :: q.vertices from rfl,eq,List.nodup_cons]
      refine ⟨?_,List.Nodup.map (arrival_injective x y) hp.1.2.1⟩
      rintro m
      obtain ⟨a,_,a_eq⟩ := List.mem_map.mp m
      exact arrival_ne xy a a_eq
    rw [← (arrival_eq v).mpr endx]
    refine ⟨w,⟨w.simple_path D.compatible nd,?_⟩,nd⟩
    intro z
    by_cases zx : z = x
    · exact zx.symm ▸ w.start_mem
    obtain ⟨a,ha⟩ := arrival_range xy zx
    refine List.mem_cons_of_mem _ ?_
    rw [eq]
    exact List.mem_map.mpr ⟨a,hp.1.mem_tail (hp.2 a),ha⟩

theorem end_small (s : D.Simple) (xy : x ≠ y) (small : D.order < 3)
    (high : D.EndCondition) : Chain.HamiltonPath D.step x y := by
  have full : ({x,y} : Finset V) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_pair xy,card_univ];exact Nat.le_of_lt_succ small)
  have all (v : V) : v = x ∨ v = y := by
    have m := mem_univ v
    rwa [← full,mem_insert,mem_singleton] at m
  have arc : D.Arc x y := by
    by_contra no
    have a : D.outDegree x = 0 := by
      rw [D.out_card s,card_eq_zero]
      exact filter_eq_empty_iff.mpr fun v _ => by
        rcases all v with rfl|rfl
        · exact no_self s _
        exact no
    have b : D.inDegree y = 0 := by
      rw [in_card s,card_eq_zero]
      exact filter_eq_empty_iff.mpr fun v _ => by
        rcases all v with rfl|rfl
        · exact no
        exact no_self s _
    have h := high x y xy no
    omega
  obtain ⟨d,h⟩ := arc
  let p : D.DirectedWalk x y := .cons d h (.nil _)
  have nd : p.Simple := List.nodup_cons.mpr ⟨by simpa [Chain.vertices] using xy,List.nodup_singleton _⟩
  exact ⟨p,⟨p.simple_path D.compatible nd,fun v => List.mem_cons.mpr
    ((all v).imp_right List.mem_singleton.mpr)⟩,nd⟩

theorem overbeck_larisch (s : D.Simple) (high : D.EndCondition) :
    Chain.HamiltonConnected D.step := by
  intro x y ne
  by_cases small : D.order < 3
  · exact D.end_small s ne small high
  let v : Remaining y := ⟨x,ne⟩
  haveI : Nonempty (Remaining y) := ⟨v⟩
  let H := D.joinEnds x y
  have n : 2 ≤ H.digraph.order := by rw [order,remain_card];unfold order at small;omega
  have ham := H.digraph.woodall H.digraph_simple n (D.joined_woodall s ne high)
  obtain ⟨p,hp⟩ := ham.at_vertex v
  exact D.open_joined ne (v := v) rfl p hp

end Xu.DGraph
