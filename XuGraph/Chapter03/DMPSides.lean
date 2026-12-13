import XuGraph.Chapter03.DMPThreePaths

namespace Xu.DMP
open Set
variable {W V : Set ℕ} {x y z : ℕ} {l h p r : Route} {e : Edge} {g B C : Set Edge}
  {S : Surface g} {f k : S.I → Prop} {P : Prop}

def separated (W : Set ℕ) (B C : Set Edge) :=
  ∀ ⦃e⦄, e ∈ B → ∀ ⦃d⦄, d ∈ C → ∀ ⦃x⦄, Inc e x → Inc d x → x ∈ W

def touches (B : Set Edge) (v : ℕ) := ∃ e ∈ B, Inc e v

structure Paint (S : Surface g) (x y : ℕ) (l h p : Route) (k f : S.I → Prop) : Prop where
  paths : ThreePaths g x y l h p
  front : S.Dye k (rim (round x l y p.reverse))
  short : S.Tone k (links (arc y h x)) False
  back : S.Dye (fun i => ¬ (f i ↔ k i)) (rim (round x p y h))
  long : S.Tone (fun i => ¬ (f i ↔ k i)) (links (arc x l y)) True

theorem ThreePaths.paint (w : ThreePaths g x y l h p) (d : S.Dye f (rim (round x l y h)))
    (t : S.Tone f (links (arc x p y)) False) : ∃ k, Paint S x y l h p k f := by
  obtain ⟨k,a,b,c,e⟩ := w.color_split d t
  exact ⟨k,w,a,b,c,e⟩

theorem Paint.front_tip (w : Paint S x y l h p k f) (m : z ∈ l)
    (u : B ⊆ g) (b : S.Tone f B False) (c : S.Tone k B P) (a : touches B z) : P := by
  obtain ⟨e,i,j⟩ := a
  obtain ⟨v,n,o⟩ := links_inner m x y
  have r := w.back.unique (u i) j (w.paths.valid.1 n) o (b.combine c) i w.long n
    (fun _ s t => w.paths.off_back m (rim_in s t))
  simpa using r

theorem Paint.back_tip (w : Paint S x y l h p k f) (m : z ∈ h)
    (u : B ⊆ g) (c : S.Tone k B P) (a : touches B z) : ¬ P := by
  obtain ⟨e,i,j⟩ := a
  obtain ⟨v,n,o⟩ := links_inner m y x
  have r := w.front.unique (u i) j (w.paths.valid.2.1 n) o c i w.short n
    (fun _ s t => w.paths.off_front m (rim_in s t))
  simpa using r

theorem Paint.uniform (w : Paint S x y l h p k f) (a : B.Nonempty)
    (u : B ⊆ g) (m : Coherent W B) (v : nodes (round x l y h) ∪ nodes (arc x p y) ⊆ W)
    (j : Disjoint (rim (round x l y h)) B) (o : Disjoint (links (arc x p y)) B) :
    ∃ P, S.Tone k B P := by
  apply w.front.on_ring _ u _ m a
  · exact subset_union_left.trans (w.paths.fork.total.symm ▸ v :
      nodes (round x l y p.reverse) ∪ nodes (round x p y h) ⊆ W)
  rw [rim_round,links_rev]
  rw [rim_round] at j
  exact Set.disjoint_union_left.mpr ⟨j.mono_left subset_union_left,o⟩

theorem separated.symm (q : separated W B C) : separated W C B :=
  fun _ i _ j _ a b => q j i b a

theorem separated.extend (q : separated W B C)
    (d : Ear W B x p y) (m : Coherent W C) :
    Coherent (W ∪ nodes (arc x p y)) C := by
  intro e i z j
  refine m.propagate (Relation.ReflTransGen (Neigh _ C) e) ?_ i .refl j
  rintro a b ⟨v,w,t,o,h,n⟩ r
  refine r.tail ⟨v,w,t,fun l => ?_,h,n⟩
  obtain ⟨f,j1,j2⟩ := links_at (l.resolve_left o)
  exact o (q (d.way j1) v j2 h)

theorem Paint.side (w : Paint S x y l h p k f)
    (u : B ⊆ g) (b : S.Tone f B False) (c : S.Tone k B P)
    (d : V ⊆ nodes (round x l y h) ∪ nodes (arc x p y)) (m : ∀ z ∈ V, touches B z) :
    (P → V ⊆ nodes (round x l y p.reverse)) ∧
    (¬ P → V ⊆ nodes (round x p y h)) := by
  have all (z : ℕ) (i : z ∈ V) := d i
  simp only [Set.mem_union,mem_nodes,in_round,in_arc] at all
  constructor
  · intro q z i
    have j : z ∉ h := fun t => w.back_tip t u c (m z i) q
    have a := all z i
    simp only [mem_nodes,in_round,List.mem_reverse]
    tauto
  intro q z i
  have j : z ∉ l := fun t => q (w.front_tip t u b c (m z i))
  have a := all z i
  simp only [mem_nodes,in_round]
  tauto

theorem Ear.three (d : Ear W B x p y) (u : B ⊆ g) (r : Ring g (round x l y h))
    (v : nodes (round x l y h) ⊆ W) (j : Disjoint (rim (round x l y h)) B) :
    ThreePaths g x y l h p :=
  ⟨r,(d.rings r v u j).1,(d.rings r v u j).2⟩

theorem no_crossing (o : ∀ e ∈ g, e.1 ≤ e.2) (d : S.Dye f (rim r)) (a : Ring g r)
    (v : nodes r ⊆ W) (u : B ⊆ g) (q : C ⊆ g) (i : Coherent W B) (j : Coherent W C)
    (sb : Disjoint (rim r) B) (sc : Disjoint (rim r) C)
    (s : Disjoint B C) (m : separated W B C)
    (b : S.Tone f B False) (c : S.Tone f C False)
    {z w : ℕ} (kx : x ∈ r) (ky : y ∈ r) (kz : z ∈ r) (kw : w ∈ r)
    (hx : touches B x) (hy : touches B y) (hz : touches C z) (hw : touches C w) :
    ¬ cross r x y z w := by
  intro e
  obtain ⟨p,t⟩ := i.ear (fun a k => o _ (u k)) ⟨v kx,hx⟩ ⟨v ky,hy⟩ e.distinct.1
  obtain ⟨l,h,n⟩ := round_exists kx ky t.ne
  have eq : nodes (round x l y h) = nodes r := Set.ext fun _ => n.symm.mem_iff
  have a1 := a.rotate n
  have r1 := (cross.rotate n a.simple kx ky kz kw).mp e
  rw [rim_rot n] at sb sc d
  have r2 := t.three u a1 (eq.symm ▸ v) sb
  obtain ⟨k,g1⟩ := r2.paint d (b.mono t.way)
  obtain ⟨P,r3⟩ := g1.uniform (by obtain ⟨e,k,_⟩ := hz;exact ⟨e,k⟩) q (m.extend t j)
    (union_subset_union (eq.symm ▸ v) (Subset.refl _)) sc (s.mono_left t.way)
  rcases cross.sides a1.simple (n.mem_iff.mp kz) (n.mem_iff.mp kw) r1 with ⟨p1,q1⟩|⟨p1,q1⟩
  · exact g1.back_tip q1 q r3 hw (g1.front_tip p1 q c r3 hz)
  exact g1.back_tip p1 q r3 hz (g1.front_tip q1 q c r3 hw)

end Xu.DMP
