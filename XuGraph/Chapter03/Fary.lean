import XuGraph.Chapter03.FarySplice
import XuGraph.Chapter03.FaryDrawing

namespace Xu
open Set UGraph
open scoped Classical
universe u v

namespace Fary
variable {V E : Type*} {G : UGraph V E} {r x : V} {q : List V}

theorem base [Fintype V] (s : G.Simple) (o : G.order = 3) (k : Belt G r q)
    (l : 2 ≤ q.length) : ∃ P, Drawing G.Adj P {v | v ≠ r} q := by
  have sub : (q.toFinset : Set V) ⊆ univ \ {r} := by
    intro v i
    exact ⟨trivial,(distinct_adj s ((k.mem v).mp (List.mem_toFinset.mp i))).symm⟩
  have n : (univ \ {r} : Set V).ncard = 2 := by
    rw [ncard_diff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_eq_fintype_card]
    exact congrArg (· - 1) o
  have d : (q.toFinset : Set V).ncard = q.length := by
    rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup k.nd]
  have e := eq_of_subset_of_ncard_le sub (by rw [n,d];exact l)
  obtain ⟨a,b,p,rfl⟩ := ends_form l
  have len : p = [] := by
    rw [e,n] at d
    simp at d
    omega
  subst p
  have ne : a ≠ b := by simpa using k.nd
  have eq : {v | v ≠ r} = ({a,b} : Set V) := by
    rw [show {v | v ≠ r} = (univ \ {r} : Set V) by ext; simp,← e]
    simp
  rw [eq]
  exact two_points (fun _ _ => G.adj_symm) (fun _ g => distinct_adj s g rfl) ne

theorem Border.back {D : Finset E} (b : Border G r x q) (k : Kept G r x D)
    (n : r ≠ x) {P : {v // v ≠ x} → ℂ}
    (d : Drawing (shrink G n D).Adj P {v | v ≠ ⟨r,n⟩} (q.map (identifyEnds n))) :
    Drawing G.Adj (P ∘ identifyEnds n) {v | v ≠ r ∧ v ≠ x} q := by
  apply Drawing.pull (identifyEnds n) d
  · intro a i c j h
    rw [identify_other n i.2,identify_other n j.2] at h
    exact congrArg Subtype.val h
  · intro a i t
    rw [identify_other n i.2] at t
    exact i.1 (congrArg Subtype.val t)
  · intro v i
    have h := (b.mem v).mp i
    exact ⟨h.2.1,h.1⟩
  exact fun _ i _ j => k.remains n i.2 j.2

theorem disk (k : ℕ) : ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V] [Fintype E],
    G.order = k → 3 ≤ k → G.MaximalPlanar →
    ∀ r l, Belt G r l → 2 ≤ l.length → ∃ P, Drawing G.Adj P {v | v ≠ r} l := by
  induction k with
  | zero => intro _ _ _ _ _ _ n;omega
  | succ i ih =>
    intro V E G _ _ o n m r l b len
    by_cases f : G.order = 3
    · exact base m.1 f b len
    have z : 4 ≤ G.order := by omega
    obtain ⟨x,a,c,g,h,rfl,u⟩ := b.ear m z
    obtain ⟨p,nd,w,t⟩ := u.path m z
    have border := u.splice m.1 b nd w t
    obtain ⟨D,k,ct⟩ := u.kept m.1
    have rx := distinct_adj m.1 u.rx
    have mh := k.maximal ct m z u.rx rx
    have card : (shrink G rx D).order = i := by have j := shrink_order G rx D;omega
    obtain ⟨Q,d⟩ := ih _ card (by omega) mh _ _ (border.belt m.1 u.rx k rx)
      (by simp only [List.length_map,List.length_append,List.length_cons,List.length_nil];omega)
    have e := border.back k rx d
    have l : ∀ v ∈ {v | v ≠ r ∧ v ≠ x}, G.Adj x v → v = a ∨ v ∈ p ∨ v = c := by
      intro v j a
      simpa using (t _).mpr ⟨j.1,a⟩
    have y := e.raise (fun _ _ => G.adj_symm) (fun g => distinct_adj m.1 g rfl)
      (fun j => j.2 rfl) l
    rw [show insert x {v | v ≠ r ∧ v ≠ x} = {v | v ≠ r} by ext;simp;grind] at y
    exact y

theorem maximal [Fintype V] [Fintype E] (m : G.MaximalPlanar) (o : 4 ≤ G.order) :
    G.StraightPlanar := by
  let r := G.vertices.some
  obtain ⟨l,b⟩ := get_belt m o r
  have len : 2 ≤ l.length := by rw [b.size m.1];have j := m.degree_three o r;omega
  obtain ⟨P,d⟩ := disk G.order G rfl (by omega) m r l b len
  obtain ⟨_,t,_⟩ := insert_high d.toPlot (fun _ _ => G.adj_symm)
    (x := r) (fun a => distinct_adj m.1 a rfl) (fun a => a rfl)
    (fun v _ a => d.exposed _ ((b.mem v).mpr a)) univ Set.infinite_univ
  rw [show insert r {v | v ≠ r} = univ by ext;simp;tauto] at t
  exact t.straight m.1

end Fary

theorem UGraph.fary {V E : Type*} (G : UGraph V E) [Fintype V] [Fintype E] : G.Fary :=
  fary_reduction fun _ _ _ n m => Xu.Fary.maximal m (by omega)

end Xu
