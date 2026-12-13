import XuGraph.Chapter03.DMPClusters

namespace Xu.DMP
open Set
variable {W : Set ℕ} {D B U g : Set Edge} {e z : Edge} {x y v : ℕ} {r p : Route}

structure Surface (g : Set Edge) where
  I : Type
  a : Edge → I
  b : Edge → I
  color : ∀ r, Ring g r → ∃ f : I → Prop, ∀ e ∈ g, (¬ (f (a e) ↔ f (b e))) ↔ e ∈ rim r
  even : ∀ (f : I → Prop) v e, e ∈ g → Inc e v → ¬ (f (a e) ↔ f (b e)) →
    ∃ z ∈ g, Inc z v ∧ z ≠ e ∧ ¬ (f (a z) ↔ f (b z))
  flat : ∀ (f : I → Prop) v, (∀ e ∈ g, Inc e v → (f (a e) ↔ f (b e))) →
    ∀ e ∈ g, Inc e v → ∀ z ∈ g, Inc z v → (f (a e) ↔ f (a z))

namespace Surface
variable (S : Surface g) {f k : S.I → Prop} {P Q : Prop}

def Dye (f : S.I → Prop) (U : Set Edge) :=
  ∀ e ∈ g, (¬ (f (S.a e) ↔ f (S.b e))) ↔ e ∈ U

def Tone (f : S.I → Prop) (U : Set Edge) (P : Prop) :=
  ∀ e ∈ U, (f (S.a e) ↔ P) ∧ (f (S.b e) ↔ P)

variable {S}
theorem Tone.mono (h : S.Tone f U P) (i : B ⊆ U) : S.Tone f B P :=
  fun _ u => h _ (i u)

theorem Tone.flip (h : S.Tone f U P) : S.Tone (fun u => ¬ f u) U (¬ P) :=
  fun _ u => ⟨not_congr (h _ u).1,not_congr (h _ u).2⟩

theorem Dye.flip (d : S.Dye f D) : S.Dye (fun u => ¬ f u) D := by
  intro e i
  rw [← d _ i]
  tauto

theorem Dye.quiet (d : S.Dye f D) (i : e ∈ g) (m : e ∉ D) : f (S.a e) ↔ f (S.b e) :=
  not_not.mp (mt (d _ i).mp m)

theorem Dye.incident (d : S.Dye f D) (w : ∀ z ∈ D, ¬ Inc z v)
    (i : e ∈ g) (j : Inc e v) (k : z ∈ g) (l : Inc z v) :
    f (S.a e) ↔ f (S.a z) :=
  S.flat f v (fun _ b c => d.quiet b (fun m => w _ m c)) _ i j _ k l

theorem Dye.unique (d : S.Dye f D) (i : e ∈ g) (j : Inc e v) (k : z ∈ g) (l : Inc z v)
    (u : S.Tone f B P) (m : e ∈ B) (t : S.Tone f U Q) (n : z ∈ U)
    (w : ∀ a ∈ D, ¬ Inc a v) : P ↔ Q :=
  (u _ m).1.symm.trans ((d.incident w i j k l).trans (t _ n).1)

theorem Dye.uniform (d : S.Dye f D) (v : ∀ e ∈ D, ∀ x, Inc e x → x ∈ W)
    (u : B ⊆ g) (q : Disjoint D B) (k : Coherent W B) (m : e ∈ B) :
    S.Tone f B (f (S.a e)) := by
  intro z n
  have h : f (S.a z) ↔ f (S.a e) := by
    refine k.propagate (fun z => f (S.a z) ↔ f (S.a e)) ?_ m Iff.rfl n
    rintro i j ⟨a,b,x,c,p,o⟩ t
    exact (d.incident (fun a w l => c (v a w x l)) (u b) o (u a) p).trans t
  exact ⟨h,(d.quiet (u n) (Set.disjoint_right.mp q n)).symm.trans h⟩

theorem Dye.on_ring (d : S.Dye f (rim r)) (w : nodes r ⊆ W)
    (u : B ⊆ g) (q : Disjoint (rim r) B) (k : Coherent W B) (m : B.Nonempty) :
    ∃ P, S.Tone f B P := by
  obtain ⟨e,h⟩ := m
  exact ⟨_,d.uniform (fun _ i _ j => w (rim_in i j)) u q k h⟩

theorem avoid (S : Surface g) (k : Ring g r) (u : B ⊆ g)
    (q : Disjoint (rim r) B) (h : Coherent (nodes r) B) (m : B.Nonempty) :
    ∃ f, S.Dye f (rim r) ∧ S.Tone f B False := by
  obtain ⟨f,d⟩ := S.color r k
  have a : S.Dye f (rim r) := d
  obtain ⟨P,t⟩ := a.on_ring (Subset.refl _) u q h m
  by_cases i : P
  · exact ⟨_,a.flip,by simpa [i] using t.flip⟩
  exact ⟨_,a,by simpa [i] using t⟩

theorem Tone.combine (a : S.Tone f B P) (b : S.Tone k B Q) :
    S.Tone (fun i => ¬ (f i ↔ k i)) B (¬ (P ↔ Q)) :=
  fun _ h => ⟨not_congr (iff_congr (a _ h).1 (b _ h).1),
    not_congr (iff_congr (a _ h).2 (b _ h).2)⟩

theorem Dye.combine (a : S.Dye f B) (b : S.Dye k U)
    (u : ∀ e, e ∈ D ↔ ¬ (e ∈ B ↔ e ∈ U)) :
    S.Dye (fun i => ¬ (f i ↔ k i)) D := by
  intro e i
  rw [u,← a _ i,← b _ i]
  tauto

end Surface

theorem coherent_links (u : ∀ v ∈ p, v ∉ W) : Coherent W (links (arc x p y)) := by
  have h : ∃ e ∈ links (arc x p y), Inc e x ∧ ∀ f ∈ links (arc x p y),
      Relation.ReflTransGen (Neigh W (links (arc x p y))) e f := by
    induction p generalizing x with
    | nil =>
      refine ⟨edge x y,List.mem_cons_self,by simp,fun f i => ?_⟩
      have : f = edge x y := by simpa [links,arc,chain] using i
      rw [this]
    | cons z p ih =>
      obtain ⟨e,m,k,l⟩ := ih (x := z) (fun v i => u v (List.mem_cons_of_mem _ i))
      have inc : links (arc z p y) ⊆ links (arc x (z :: p) y) :=
        fun _ i => List.mem_cons_of_mem _ i
      refine ⟨edge x z,List.mem_cons_self,by simp,fun f i => ?_⟩
      rcases List.mem_cons.mp (show f ∈ edge x z :: chain (arc z p y) from i) with rfl|t
      · exact .refl
      refine .head ⟨List.mem_cons_self,inc m,z,u z List.mem_cons_self,by simp,k⟩ ?_
      have d := l f t
      clear i t
      induction d with
      | refl => exact .refl
      | tail _ a ih => exact ih.tail ⟨inc a.1,inc a.2.1,a.2.2⟩
  obtain ⟨e,_,_,f⟩ := h
  exact fun _ i _ j => (Relation.ReflTransGen.symmetric
    (r := Neigh W (links (arc x p y))) (fun _ _ r => r.swap) (f _ i)).trans (f _ j)

end Xu.DMP
