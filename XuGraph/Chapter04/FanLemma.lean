import XuGraph.Chapter04.Fans

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {Y : Finset V} {k : ℕ}

namespace Chain

theorem sink_lower [Fintype V] (h : k ≤ connectivity R) {T : Finset (Option V)}
    (s : Separator (toSink R Y).step (some x) none T) : min Y.card k ≤ T.card := by
  by_contra! l
  let S := T.preimage some (show Function.Injective (@some V) from fun _ _ p => Option.some.inj p).injOn
  have v : S.card ≤ T.card := by
    unfold S
    rw [card_preimage]
    exact card_filter_le _ _
  obtain ⟨y,j,m⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt v (lt_min_iff.mp l).1)
  have i : x ∉ S := fun z => s.1 (mem_preimage.mp z)
  have a := (after_deletion.mp h).2 S (lt_of_le_of_lt v (lt_min_iff.mp l).2) x i y m
  have lift {u w} (r : Avoiding R S u w) :
      Avoiding (toSink R Y).step T (some u) (some w) := by
    induction r with
    | refl => exact .refl
    | tail _ b ih =>
      exact ih.tail ⟨fun z => b.1 (mem_preimage.mpr z),fun z => b.2.1 (mem_preimage.mpr z),
        (sink_step _ _).mpr b.2.2⟩
  apply (separator_iff s.1 s.2.1).mp s
  exact (lift a).tail ⟨fun z => m (mem_preimage.mpr z),s.2.1,(sink_arc y).mpr j⟩

theorem fan_of_routes (i : x ∉ Y) (m : InnerPaths (toSink R Y).step (some x) none k) :
    Nonempty (Fan R x Y k) := by
  obtain ⟨L,rfl,_,a,_⟩ := m
  choose tip ends q simple first inside using fun j : Fin L.length => sink_prefix (L.get j)
  refine ⟨⟨i,tip,ends,q,simple,first,?_⟩⟩
  intro b c ne z u v
  have p := inside b _ u
  have r := inside c _ v
  have d : some z = some x ∨ some z = none := by
    rcases lt_or_gt_of_ne ne with f|f
    · exact a.rel_get_of_lt f _ p r
    exact a.rel_get_of_lt f _ r p
  simpa using d

theorem fan_lemma [Fintype V] (h : k ≤ connectivity R) (i : x ∉ Y) :
    Nonempty (Fan R x Y (min Y.card k)) := by
  apply fan_of_routes i
  apply ((toSink R Y).inner_iff (by simp) (mt (sink_arc _).mp i) _).mpr
  exact fun _ s => sink_lower h s

theorem Fan.between (F : Fan R x Y k) (sym : ∀ ⦃e u v⦄, R e u v → R e v u)
    (a : y ∈ F.tips) {z} (b : z ∈ F.tips) (ne : y ≠ z) :
    ∃ p : Chain R y z, p.Simple ∧ x ∈ p.vertices ∧
      ∀ v ∈ p.vertices, v ∈ Y → v = y ∨ v = z := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  obtain ⟨j,_,rfl⟩ := mem_image.mp b
  have t : i ≠ j := fun eq => ne (congrArg F.tip eq)
  let p := (F.branch i).reverse sym
  let q := F.branch j
  have pv : p.vertices = (F.branch i).vertices.reverse := reverse_vertices _ _
  refine ⟨p.append q,?_,(mem_append _ _ _).mpr (.inr q.start_mem),?_⟩
  · have qnd := F.simple j
    rw [Simple,(F.branch j).first_tail,List.nodup_cons] at qnd
    rw [Simple,append_vertices_full,List.nodup_append,pv]
    refine ⟨List.nodup_reverse.mpr (F.simple i),qnd.2,?_⟩
    rintro v u _ w rfl
    have e := F.separate _ _ t v (List.mem_reverse.mp u) (List.mem_of_mem_tail w)
    exact qnd.1 (e ▸ w)
  intro v u w
  rw [mem_append,pv,List.mem_reverse] at u
  exact u.imp (fun s => F.first i v s w) (fun s => F.first j v s w)

end Chain

theorem UGraph.fan_lemma [Fintype V] (G : UGraph V E) (h : G.KConnected k) (i : x ∉ Y) :
    Nonempty (Chain.Fan G.step x Y (min Y.card k)) := Chain.fan_lemma h i

theorem DGraph.fan_lemma [Fintype V] (D : DGraph V E) (h : D.KConnected k) (i : x ∉ Y) :
    Nonempty (Chain.Fan D.step x Y (min Y.card k)) := Chain.fan_lemma h i

end Xu
