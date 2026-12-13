import XuGraph.Chapter03.DMPConflicts
import XuGraph.Chapter03.DMPExchange

namespace Xu.DMP
open Set
variable {W V : Set ℕ} {x y : ℕ} {l h p r s t : Route} {g U Z : Set Edge} {F : Set Route}

abbrev Part (W : Set ℕ) (U : Set Edge) := {B : Set Edge // Cluster W U B}
def pins (i : Part W U) := tips W i.val
def Feasible (F : Set Route) (W : Set ℕ) (U : Set Edge) :=
  ∃ φ : Part W U → Route, Fits F pins φ

variable {i j : Part W U} {q : Part V Z}
theorem different_parts (a : i ≠ j) : Disjoint i.val j.val ∧ separated W i.val j.val :=
  ⟨i.property.apart j.property (fun e => a (Subtype.ext e)),
    fun _ u _ v _ => i.property.separate j.property (fun e => a (Subtype.ext e)) u v⟩

theorem part_ancestor (m : W ⊆ V) (u : Z ⊆ U) (q : Part V Z) :
    ∃ j : Part W U, q.val ⊆ j.val := by
  obtain ⟨e,h⟩ := q.property.exists_edge
  obtain ⟨B,c,k⟩ := cluster_of (u (q.property.sub h)) W
  exact ⟨⟨_,c⟩,c.includes q.property.inside m (q.property.sub.trans u) k h⟩

theorem part_tips (d : Ear W i.val x p y) : x ∈ pins i ∧ y ∈ pins i := by
  have m {v} (a : v ∈ W) (b : v ∈ arc x p y) : v ∈ pins i := by
    obtain ⟨e,u,v⟩ := links_at b
    exact ⟨a,e,d.way u,v⟩
  exact ⟨m d.start (by simp),m d.stop (by simp)⟩

theorem other_inside (d : Ear W i.val x p y) (b : i ≠ j) (v : V = W ∪ nodes (arc x p y))
    (u : Z = U \ links (arc x p y)) (a : q.val ⊆ j.val) :
    q.val = j.val ∧ pins q = pins j := by
  obtain ⟨s,t⟩ := different_parts b
  obtain ⟨e,h⟩ := q.property.exists_edge
  have sub : j.val ⊆ Z := by
    rw [u]
    exact fun _ w => ⟨j.property.sub w,fun r => Set.disjoint_left.mp s (d.way r) w⟩
  have m : Coherent V j.val := v.symm ▸ t.extend d j.property.inside
  have eq := Subset.antisymm a (q.property.includes m (Subset.refl _) sub h (a h))
  refine ⟨eq,?_⟩
  unfold pins;rw [eq,v]
  ext z
  constructor
  · rintro ⟨k,g1,f,l⟩
    refine ⟨?_,g1,f,l⟩
    rcases k with k|k
    · exact k
    obtain ⟨e,u,w⟩ := links_at k
    exact t (d.way u) f w l
  exact fun r => ⟨.inl r.1,r.2⟩

theorem new_pins (v : V = W ∪ nodes (arc x p y)) (a : q.val ⊆ i.val) :
    pins q ⊆ pins i ∪ nodes (arc x p y) := by
  rintro z ⟨u,e,t,l⟩
  rw [v] at u
  exact u.imp_left (fun k => ⟨k,e,a t,l⟩)

theorem Surface.parts {S : Surface g} {f : S.I → Prop} {P : Prop}
    (o : ∀ e ∈ g, e.1 ≤ e.2) (d : S.Dye f (rim r)) (a : Ring g r)
    (v : nodes r ⊆ W) (u : U ⊆ g) (sb : Disjoint (rim r) U) (m : i ≠ j)
    (b : S.Tone f i.val P) (c : S.Tone f j.val P)
    (t : pins i ⊆ nodes r) (k : pins j ⊆ nodes r) : Compatible r (pins i) (pins j) := by
  have w := different_parts m
  exact compatible o d a v (i.property.sub.trans u) (j.property.sub.trans u)
    i.property.inside j.property.inside (sb.mono_right i.property.sub)
    (sb.mono_right j.property.sub) w.1 w.2 b c t k

theorem Surface.beginning (S : Surface g) (o : ∀ e ∈ g, e.1 ≤ e.2)
    (a : Ring g r) : Feasible {r,r.reverse} (nodes r) (g \ rim r) := by
  classical
  let U := g \ rim r
  let ι := Part (nodes r) U
  obtain ⟨f,v⟩ := S.color r a
  have d : S.Dye f (rim r) := v
  have e : nodes r.reverse = nodes r := Set.ext fun _ => List.mem_reverse
  have q : Disjoint (rim r) U := Set.disjoint_right.mpr fun _ h => h.2
  have chooseSide (j : ι) : ∃ P, S.Tone f j.val P := d.on_ring (Subset.refl _)
    (j.property.sub.trans diff_subset) (q.mono_right j.property.sub)
    j.property.inside j.property.exists_edge
  choose P H using chooseSide
  let φ (j : ι) := if P j then r else r.reverse
  have t (i : ι) : pins i ⊆ nodes r := fun _ m => m.1
  have mem (i : ι) : φ i ∈ ({r,r.reverse} : Set Route) := by dsimp [φ];split <;> simp
  have sit (i : ι) : pins i ⊆ nodes (φ i) := by dsimp [φ];split <;> simpa [e] using t i
  refine ⟨φ,mem,sit,?_⟩
  intro i j h u
  have eq : P i = P j := by
    have := a.different
    dsimp only [φ] at u
    split at u <;> split at u <;> grind
  have k := parts o d a (Subset.refl _) diff_subset q h (H i) (eq.symm ▸ H j) (t i) (t j)
  exact k.change ((Frame.two (Agreement.rev a.simple)).agree (mem_insert _ _) (mem i))
    (t i) (t j) (sit i) (u.symm ▸ sit j)

end Xu.DMP
