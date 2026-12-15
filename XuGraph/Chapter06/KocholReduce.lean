import XuGraph.Chapter06.KocholSpokes

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}
variable {a b c d : V} {C : Finset V}

structure Core (P : ModThree.Task V) (x : V) (L M : Multiset (Sym2 V)) : Prop where
  within : Within M P.nodes
  eval : ∀ ⦃A⦄, A ⊆ P.nodes.erase x → width M A = width L A + P.total A

theorem Star.core (h : Star P x a b c d L) : ∃ M, Core P x L M := by
  obtain ⟨N,w,f⟩ := extra P (P.nodes.erase x) x
  rw [insert_erase h.loc] at w
  refine ⟨L + N,?_,?_⟩
  · intro u v k
    rcases Multiset.mem_add.mp k with l|l
    · exact ⟨(mem_erase.mp (h.rest l).1).2,(mem_erase.mp (h.rest l).2).2⟩
    exact w l
  intro A j
  rw [width_add,f A (fun u => notMem_erase x _ (j u)),inter_eq_right.mpr j]

theorem first_cost (g : x ∉ A) (y : V) : crosses A s(x,y) = bit A y := by
  by_cases t : y ∈ A <;> simp [t,g]

theorem second_cost (n : y ≠ x) (A : Finset V) :
    crosses (insert x A) s(x,y) + bit A y = 1 := by
  by_cases t : y ∈ A <;> simp [t,n]

theorem Star.cost (h : Star P x a b c d L) (c₀ : Core P x L M) (j : A ⊆ P.nodes.erase x) :
    P.degree A = width M A + headCount A a b c d ∧
      P.degree (insert x A) + headCount A a b c d = width M A + 4 := by
  have n : x ∉ A := fun r => notMem_erase x _ (j r)
  have f := second_cost (mem_erase.mp h.first).1 A
  have g := second_cost (mem_erase.mp h.second).1 A
  have i := second_cost (mem_erase.mp h.third).1 A
  have e : width L (insert x A) = width L A := by
    unfold width
    congr 1
    apply Multiset.map_congr rfl
    intro z
    induction z using Sym2.inductionOn with
    | _ u v =>
      intro l
      have w := h.rest l
      simp [(mem_erase.mp w.1).1,(mem_erase.mp w.2).1]
  have z : P.total (insert x A) = P.total {x} + P.total A := by simp [total,n]
  simp only [degree,h.eqn,spokes,width_cons,first_cost n,c₀.eval j,z,h.outside,headCount]
  by_cases l : d = x
  · subst d
    simp only [remaining,if_true,e,bit_out n]
    omega
  have := second_cost l A
  simp only [remaining,if_neg l,width_cons,first_cost n,e]
  omega

theorem Star.one (h : Star P x a b c d L) (t : Ready P) (c₀ : Core P x L M)
    (j : A ⊆ P.nodes) (v : headCount A a b c d = 1) : 3 ≤ width M A := by
  by_cases g : x ∈ A
  · let B := P.nodes \ A
    have r : B ⊆ P.nodes.erase x := by
      intro y u
      exact mem_erase.mpr ⟨fun k => (mem_sdiff.mp u).2 (k.symm ▸ g),(mem_sdiff.mp u).1⟩
    have u (y : V) (m : y ∈ P.nodes) : bit A y + bit B y = 1 := by
      by_cases p : y ∈ A <;> simp [p,B,m]
    have k : headCount B a b c d = 3 := by
      have := u a (mem_erase.mp h.first).2
      have := u b (mem_erase.mp h.second).2
      have := u c (mem_erase.mp h.third).2
      have := u d h.last
      unfold headCount at v ⊢
      omega
    have w : 4 ≤ P.degree (insert x B) := by
      by_cases o : P.nodes ⊆ insert x B
      · have p : insert x B = P.nodes := Subset.antisymm (insert_subset h.loc sdiff_subset) o
        have l : A = {x} := by
          ext y
          exact ⟨fun y₁ => mem_singleton.mpr ((mem_insert.mp (o (j y₁))).resolve_right
            fun w => (mem_sdiff.mp w).2 y₁),by simp; rintro rfl;exact g⟩
        have q : d = x := by
          by_contra n
          simp [l,headCount,bit,n,(mem_erase.mp h.first).1,(mem_erase.mp h.second).1,
            (mem_erase.mp h.third).1] at v
        have eq := h.outside
        rw [if_pos q] at eq
        have m : P.total {x} ≤ P.total P.nodes :=
          sum_le_sum_of_subset (singleton_subset_iff.mpr h.loc)
        rw [p,degree]
        have := t.top
        omega
      exact t.cuts ⟨insert_subset h.loc sdiff_subset,insert_nonempty _ _,o⟩
    have l := (h.cost c₀ r).2
    rw [k,show width M B = width M A from width_compl c₀.within] at l
    omega
  have a₀ : A.Nonempty := by
    by_contra i
    simp [not_nonempty_iff_eq_empty.mp i,headCount] at v
  have e := t.cuts (A := A) ⟨j,a₀,fun l => g (l h.loc)⟩
  have r : A ⊆ P.nodes.erase x := subset_erase.mpr ⟨j,g⟩
  rw [(h.cost c₀ r).1,v] at e
  omega

theorem Star.selected (h : Star P x a b c d L) (t : Ready P) :
    ∃ a b c, Star P x a b c d L ∧ ∀ A, Piece (P.nodes.erase x) A →
      4 ≤ width L A + P.total A + crosses A s(a,b) + crosses A s(c,d) := by
  obtain ⟨M,m⟩ := h.core
  have ok {i j k : V} (u : Star P x i j k d L) (w : Works M P.nodes i j k d) :
      ∀ A, Piece (P.nodes.erase x) A →
        4 ≤ width L A + P.total A + crosses A s(i,j) + crosses A s(k,d) := by
    intro A v
    have n : x ∉ A := fun l => notMem_erase x _ (v.1 l)
    have s := v.1.trans (erase_subset x P.nodes)
    have r := t.cuts (A := A) ⟨s,v.2.1,fun f => n (f h.loc)⟩
    have g := t.cuts (A := insert x A) ⟨insert_subset h.loc s,insert_nonempty _ _,by
      intro l
      exact v.2.2 fun z y => (mem_insert.mp (l (mem_erase.mp y).2)).resolve_left (mem_erase.mp y).1⟩
    obtain ⟨p,q⟩ := u.cost m v.1
    rw [← m.eval v.1]
    exact w.usable m.within (mem_erase.mp u.first).2 (mem_erase.mp u.second).2 s
      (p ▸ r) (by omega)
  rcases choose_pair (fun _ => h.one t m) with u|u|u
  · exact ⟨_,_,_,h,ok h u⟩
  · exact ⟨_,_,_,h.flipB,ok h.flipB u⟩
  exact ⟨_,_,_,h.flipA,ok h.flipA (u.flip m.within (mem_erase.mp h.first).2 h.last)⟩

end Kochol

end
end Xu
