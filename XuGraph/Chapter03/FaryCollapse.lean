import XuGraph.Chapter03.FaryEar
import XuGraph.Chapter03.EdgeContraction

namespace Xu.Fary
open Set UGraph
open scoped Classical
noncomputable section

variable {V E : Type*} {G : UGraph V E} {r x a b : V} {D : Finset E}

def shrink (G : UGraph V E) (n : r ≠ x) (D : Finset E) : UGraph {v // v ≠ x} D :=
  ⟨⟨⟨r,n⟩⟩,fun d => (G.ends d.val).map (identifyEnds n)⟩

structure Kept (G : UGraph V E) (r x : V) (D : Finset E) : Prop where
  left : ∀ i u v, G.ends i = s(u,v) → u ≠ x → v ≠ x → i ∈ D
  new : ∀ i v, G.ends i = s(x,v) → v ≠ r → ¬G.Adj r v → i ∈ D
  unique : ∀ i ∈ D, ∀ v, G.ends i = s(x,v) → v ≠ r ∧ ¬G.Adj r v

theorem Ear.kept [Fintype E] (h : Ear G r x a b) (s : G.Simple) :
    ∃ D, Kept G r x D ∧ D.card + 3 = G.size := by
  obtain ⟨e,i⟩ := G.adj_symm h.rx
  obtain ⟨f,j⟩ := h.xa
  obtain ⟨g,k⟩ := h.xb
  have ab := h.ne
  have ra := distinct_adj s h.ra
  have rb := distinct_adj s h.rb
  have eq (u v : V) (t : s(x,u) = s(x,v)) : u = v := by
    rcases Sym2.eq_iff.mp t with m|m <;> grind
  have ef : e ≠ f := fun z => ra (eq _ _ ((z ▸ i : G.ends f = _).symm.trans j))
  have eg : e ≠ g := fun z => rb (eq _ _ ((z ▸ i : G.ends g = _).symm.trans k))
  have fg : f ≠ g := fun z => ab (eq _ _ ((z ▸ j : G.ends g = _).symm.trans k))
  let T : Finset E := {e,f,g}
  have ct : T.card = 3 := by simp [T,ef,eg,fg]
  refine ⟨Finset.univ \ T,⟨?_,?_,?_⟩,by rw [← ct,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ];rfl⟩
  · intro d u v w l m
    have q : ¬ G.Inc d x := by simp [Inc,w,Ne.symm l,Ne.symm m]
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp only [T,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl) <;> apply q
    · simp [Inc,i]
    · simp [Inc,j]
    simp [Inc,k]
  · intro d v w l m
    simp only [T,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact l (eq _ _ (w.symm.trans i))
    · exact m ((eq _ _ (j.symm.trans w)) ▸ h.ra)
    exact m ((eq _ _ (k.symm.trans w)) ▸ h.rb)
  intro d l v w
  simp only [T,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] at l
  refine ⟨fun z => l (.inl (s.2 (w.trans (by rw [z,i])))),fun u => ?_⟩
  rcases h.common v u ⟨d,w⟩ with rfl|rfl
  · exact l (.inr (.inl (s.2 (w.trans j.symm))))
  exact l (.inr (.inr (s.2 (w.trans k.symm))))

theorem collapse_eq (n : r ≠ x) {u v : V} (h : identifyEnds n u = identifyEnds n v) :
    u = v ∨ u = r ∧ v = x ∨ u = x ∧ v = r := by
  by_cases a : u = x <;> by_cases b : v = x <;>
    simp [identifyEnds,a,b] at h ⊢ <;> grind

variable {n : r ≠ x}

theorem Kept.distinct (k : Kept G r x D) (s : G.Simple) (i : D) {u v : V}
    (h : G.ends i.val = s(u,v)) : identifyEnds n u ≠ identifyEnds n v := by
  intro t
  rcases collapse_eq n t with q|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact distinct_adj s ⟨_,h⟩ q
  · exact (k.unique _ i.property _ (h.trans Sym2.eq_swap)).1 rfl
  exact (k.unique _ i.property _ h).1 rfl

theorem Kept.left_eq (k : Kept G r x D) (s : G.Simple) (i j : D) {u v w z : V}
    (a : G.ends i.val = s(u,v)) (b : G.ends j.val = s(w,z))
    (l : identifyEnds n u = identifyEnds n w) (m : identifyEnds n v = identifyEnds n z) :
    u = w := by
  have q := k.distinct (n := n) s _ a
  have both : identifyEnds n r = identifyEnds n x := (identify_other n n).trans (identify_self n).symm
  rcases collapse_eq n l with e|⟨p,t⟩|⟨p,t⟩
  · exact e
  · have r1 : v = z := by have o := collapse_eq n m;grind
    exact ((k.unique _ j.property _ (by rw [b,t])).2 ⟨_,by rw [a,p,r1]⟩).elim
  have r1 : v = z := by have o := collapse_eq n m;grind
  exact ((k.unique _ i.property _ (by rw [a,p])).2 ⟨_,by rw [b,t,r1]⟩).elim

theorem Kept.simple (k : Kept G r x D) (s : G.Simple) (n : r ≠ x) : (shrink G n D).Simple := by
  constructor
  · intro i
    rw [Loop,shrink]
    dsimp
    rw [← G.at_pair,Sym2.map_mk,Sym2.mk_isDiag_iff]
    exact k.distinct s i (G.at_pair _).symm
  intro i j h
  change (G.ends i.val).map _ = (G.ends j.val).map _ at h
  rw [← G.at_pair,← G.at_pair j.val,Sym2.map_mk,Sym2.map_mk,Sym2.eq_iff] at h
  have step {u v w z : V} (a : G.ends i.val = s(u,v)) (b : G.ends j.val = s(w,z))
      (l : identifyEnds n u = identifyEnds n w) (m : identifyEnds n v = identifyEnds n z) : i = j := by
    have p := k.left_eq s i j a b l m
    have t := k.left_eq s i j (a.trans Sym2.eq_swap) (b.trans Sym2.eq_swap) m l
    exact Subtype.ext (s.2 (by rw [a,b,p,t]))
  rcases h with h|h
  · exact step (G.at_pair _).symm (G.at_pair _).symm h.1 h.2
  exact step (G.at_pair _).symm ((G.at_pair _).symm.trans Sym2.eq_swap) h.1 h.2

end
end Xu.Fary
