import XuGraph.Chapter03.DMPRings

namespace Xu.DMP
open Set Relation
variable {W V : Set ℕ} {U B C D : Set Edge} {e f : Edge} {x y z a b : ℕ}

def Meets (W : Set ℕ) (e f : Edge) := ∃ v ∉ W, Inc e v ∧ Inc f v
def Neigh (W : Set ℕ) (U : Set Edge) (e f : Edge) := e ∈ U ∧ f ∈ U ∧ Meets W e f
def tips (W : Set ℕ) (B : Set Edge) := {v | v ∈ W ∧ ∃ e ∈ B, Inc e v}

theorem Meets.swap (w : Meets W e f) : Meets W f e := by
  obtain ⟨v,i,h,k⟩ := w
  exact ⟨v,i,k,h⟩

theorem Meets.weaken (w : Meets W e f) (h : V ⊆ W) : Meets V e f := by
  obtain ⟨v,i,g,k⟩ := w
  exact ⟨v,fun m => i (h m),g,k⟩

theorem Neigh.swap (w : Neigh W U e f) : Neigh W U f e := ⟨w.2.1,w.1,w.2.2.swap⟩

def Coherent (W : Set ℕ) (B : Set Edge) :=
  ∀ ⦃e⦄, e ∈ B → ∀ ⦃f⦄, f ∈ B → ReflTransGen (Neigh W B) e f

structure Cluster (W : Set ℕ) (U B : Set Edge) : Prop where
  exists_edge : B.Nonempty
  sub : B ⊆ U
  inside : Coherent W B
  grow : ∀ ⦃e⦄, e ∈ B → ∀ ⦃f⦄, f ∈ U → Meets W e f → f ∈ B

theorem Cluster.of_class (i : e ∈ U)
    (u : ∀ f, f ∈ B ↔ ReflTransGen (Neigh W U) e f) : Cluster W U B := by
  have b : e ∈ B := (u e).mpr .refl
  have sub : B ⊆ U := by
    intro f k
    rcases (u _).mp k with _|⟨_,m⟩
    · exact i
    exact m.2.1
  have reach {f} (k : f ∈ B) : ReflTransGen (Neigh W B) e f := by
    have h := (u f).mp k
    clear k
    induction h with
    | refl => exact .refl
    | tail l m ih => exact ih.tail ⟨(u _).mpr l,(u _).mpr (l.tail m),m.2.2⟩
  exact ⟨⟨_,b⟩,sub,fun _ k _ l =>
    (ReflTransGen.symmetric (r := Neigh W B) (fun _ _ r => r.swap) (reach k)).trans (reach l),
    fun _ k _ l h => (u _).mpr (((u _).mp k).tail ⟨sub k,l,h⟩)⟩

theorem cluster_of (i : e ∈ U) (W : Set ℕ) : ∃ B, Cluster W U B ∧ e ∈ B :=
  ⟨{f | ReflTransGen (Neigh W U) e f},.of_class i fun _ => Iff.rfl,ReflTransGen.refl⟩

theorem Coherent.propagate (k : Coherent W B) (P : Edge → Prop)
    (step : ∀ ⦃e f⦄, Neigh W B e f → P e → P f) (i : e ∈ B) (h : P e)
    (j : f ∈ B) : P f := by
  have g := k i j
  clear j
  induction g with
  | refl => exact h
  | tail _ v ih => exact step v ih

theorem Coherent.restrict (k : Coherent W B) (h : V ⊆ W) : Coherent V B :=
  fun _ i _ j => k.propagate (ReflTransGen (Neigh V B) _)
    (fun _ _ m r => r.tail ⟨m.1,m.2.1,m.2.2.weaken h⟩) i .refl j

theorem Cluster.includes (k : Cluster W U B) (m : Coherent V C)
    (h : W ⊆ V) (s : C ⊆ U) (i : e ∈ B) (j : e ∈ C) : C ⊆ B :=
  fun _ l => m.propagate (· ∈ B) (fun _ _ w t => k.grow t (s w.2.1)
    (w.2.2.weaken h)) j i l

theorem Cluster.eq (k : Cluster W U B) (h : Cluster W U C)
    (i : e ∈ B) (j : e ∈ C) : B = C :=
  Subset.antisymm (h.includes k.inside (Subset.refl _) k.sub j i)
    (k.includes h.inside (Subset.refl _) h.sub i j)

theorem Cluster.apart (k : Cluster W U B) (h : Cluster W U C) (m : B ≠ C) :
    Disjoint B C := Set.disjoint_left.mpr fun _ i j => m (k.eq h i j)

theorem Cluster.separate (k : Cluster W U B) (h : Cluster W U C) (m : B ≠ C)
    (i : e ∈ B) (j : f ∈ C) (a : Inc e x) (b : Inc f x) : x ∈ W :=
  by_contra fun w => m (k.eq h (k.grow i (h.sub j) ⟨x,w,a,b⟩) j)

theorem Inc.other (i : Inc e x) (j : Inc e y) (k : x ≠ y)
    (o : ∀ f ∈ B, f.1 ≤ f.2) (m : e ∈ B) : edge x y = e := by
  obtain ⟨a,b⟩ := e
  specialize o _ m
  simp [edge,Inc] at *
  omega

def WalkTo (W : Set ℕ) (B : Set Edge) (x y : ℕ) :=
  x = y ∨ ∃ p, (arc x p y).Nodup ∧ (∀ v ∈ p, v ∉ W) ∧ links (arc x p y) ⊆ B

theorem WalkTo.step (u : WalkTo W B x y) (k : y ∉ W ∨ x = y)
    (m : e ∈ B) (i : Inc e y) (j : Inc e z)
    (o : ∀ f ∈ B, f.1 ≤ f.2) : WalkTo W B x z := by
  by_cases q : x = z
  · exact .inl q
  by_cases d : y = z
  · exact d ▸ u
  have g : edge y z ∈ B := (i.other j d o m).symm ▸ m
  right
  rcases u with rfl|⟨p,n,a,b⟩
  · exact ⟨[],arc_nodup.mpr (by simp [d]),by simp,fun f h => by
      have : f = edge x z := by simpa [links,arc,chain] using h
      exact this.symm ▸ g⟩
  have f := arc_nodup.mp n
  by_cases r : z ∈ p
  · obtain ⟨l,t,rfl,_⟩ := split_at r
    rw [links,chain_arc] at b
    have s : (arc x l z).Nodup :=
      (List.nodup_append.mp (show (arc x l z ++ (t ++ [y])).Nodup by
        simpa [arc] using n)).1
    exact ⟨l,s,fun v h => a v (List.mem_append_left _ h),fun e h => b (List.mem_append_left _ h)⟩
  have s : (arc x (p ++ [y]) z).Nodup := by
    simp only [arc_nodup,List.mem_append,List.mem_singleton,List.nodup_append]
    simp at f
    grind
  refine ⟨p ++ [y],s,?_,?_⟩
  · intro v h
    rcases List.mem_append.mp h with h|h
    · exact a _ h
    rw [List.mem_singleton.mp h];exact k.resolve_right f.1
  intro t h
  change t ∈ chain (arc x (p ++ y :: []) z) at h
  rw [chain_arc] at h
  rcases List.mem_append.mp h with h|h
  · exact b h
  simpa [show t = edge y z from by simpa [chain,arc] using h] using g

theorem Coherent.ear (k : Coherent W B) (o : ∀ f ∈ B, f.1 ≤ f.2)
    (i : x ∈ tips W B) (j : y ∈ tips W B) (d : x ≠ y) :
    ∃ p, Ear W B x p y := by
  obtain ⟨a,e,t,m⟩ := i
  obtain ⟨b,f,v,n⟩ := j
  have g : WalkTo W B x y := by
    apply k.propagate (fun e => ∀ z, Inc e z → WalkTo W B x z) _ t _ v y n
    · rintro u w ⟨_,l,h,r,s,p⟩ g z z1
      exact (g _ s).step (.inl r) l p z1 o
    exact fun z z1 => WalkTo.step (.inl rfl) (.inr rfl) t m z1 o
  obtain ⟨p,l,w,h⟩ := g.resolve_left d
  exact ⟨p,a,b,l,w,h⟩

end Xu.DMP
