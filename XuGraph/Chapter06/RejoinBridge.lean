import XuGraph.Chapter06.BridgeTerminals

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}
variable [DecidableEq V] [Fintype V] [Fintype E]
  {P : Finset E} {t : V → ZMod 2} {f : E → ZMod 2} {g : E → ZMod 3}

variable [DecidableEq E]

omit [Fintype V] in
theorem Single.rescale (s : Single D I S i) (h : Rooted D I U)
    (p : Live (I \ {i}) g)
    (l : ∀ v, bd D g v ≠ 0 ↔ Active D (I \ {i}) (U ∪ Touched D {i}) v) :
    ∃ q : E → ZMod 3, Live I q ∧ (∀ j, j ≠ i → g j ≠ 0 → q j ≠ 0) ∧ q i ≠ 0 ∧
      ∀ v, bd D q v ≠ 0 ↔ Active D I U v := by
  have product : ∀ a b : ZMod 3, a*b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by decide
  obtain ⟨a,an,ar⟩ := pick_factor _ 1 one_ne_zero
    (fun b => (l _).mpr (s.marked h (.inl rfl) b))
  obtain ⟨b,bn,br⟩ := pick_factor _ (-1) (neg_ne_zero.mpr one_ne_zero)
    (fun z => (l _).mpr (s.marked h (.inr rfl) z))
  let w := fun v => if Link D (I \ {i}) (D.tail i) v then a else b
  have c : ∀ j ∈ I \ {i}, w (D.tail j) = w (D.head j) := by
    intro j m
    have e : Link D (I \ {i}) (D.tail i) (D.tail j) ↔ Link D (I \ {i}) (D.tail i) (D.head j) :=
      closed_comp _ m
    simp only [w,e]
  have o : ∀ v, w v ≠ 0 := fun v => by unfold w; split <;> assumption
  let q := fun j => w (D.tail j) * g j
  have li : Live (I \ {i}) q := fun j n => by simp [q,p n]
  refine ⟨q+atom i 1,(li.mono sdiff_subset).add (live_atom s.1),?_,?_,?_⟩
  · intro j n v
    rw [Pi.add_apply,atom_ne n,add_zero]
    exact (product _ _).mpr ⟨o _,v⟩
  · rw [Pi.add_apply,li (by simp),atom_self,zero_add]
    exact one_ne_zero
  intro v
  rw [bd_add,bd_atom,Pi.add_apply,bd_rescale w c p]
  by_cases n : v ∈ Touched D {i}
  · obtain ⟨x,d,y,k,e,u,r⟩ := s.active h n
    have m : Active D I U v ↔ v ∈ U := ⟨fun t => t.1,active_of_two d k e r u.symm⟩
    rw [m]
    obtain ⟨j,f,a⟩ := n
    obtain rfl := mem_singleton.mp f
    rcases a with rfl|rfl
    · rw [pulse_tail s.2.1.ne]
      simp only [w,if_pos (Link.refl (D := D) (I := I \ {j}) (x := D.tail j))]
      exact ar
    rw [pulse_head s.2.1.ne]
    simp only [w,if_neg s.not_link]
    exact br
  rw [pulse_other (fun e => n ⟨_,mem_singleton_self i,.inl e⟩)
    (fun e => n ⟨_,mem_singleton_self i,.inr e⟩),add_zero,product,l]
  exact ⟨fun r => active_back n (fun _ t => s.active h t) r.2,fun r => ⟨o v,keep_active n r⟩⟩

theorem bridge (r : Request D I U t) (ih : Smaller D I) (s : Single D I S i) :
    Solved D I U t := by
  obtain ⟨p,a,e⟩ := r.balance.solve
  let u := atom i (p i)
  have v : Live (I \ {i}) (p-u) := by
    intro j n
    by_cases m : j = i
    · subst j; simp [u]
    have k : j ∉ I := fun q => n (mem_sdiff.mpr ⟨q,mt mem_singleton.mp m⟩)
    unfold u
    rw [Pi.sub_apply,atom_ne m,a k,sub_zero]
  have req : Request D (I \ {i}) (U ∪ Touched D {i}) (t - bd D u) := by
    refine ⟨fun x b => ?_,?_,r.roots.remove (fun _ m => .inr m) (fun _ m => .inl m)⟩
    · by_cases n : x ∈ Touched D {i}
      · exact .inr n
      rw [Pi.sub_apply,live_bd D (live_atom (mem_singleton_self i)) n,sub_zero] at b
      exact .inl (r.support b)
    intro T c
    rw [← e, ← bd_sub]
    exact mass_bd v c
  obtain ⟨f,g,w⟩ := ih (remove_lt s.1 (mem_singleton_self _)) req
  obtain ⟨q,k,l,b,d⟩ := s.rescale r.roots w.three w.terminals
  refine ⟨f+u,q,(w.two.mono sdiff_subset).add (live_atom s.1),k,?_,d,?_⟩
  · rw [bd_add,w.prescribed,sub_add_cancel]
  intro j m
  by_cases n : j = i
  · subst j; exact .inr b
  unfold u
  rw [Pi.add_apply,atom_ne n,add_zero]
  exact (w.cover j (mem_sdiff.mpr ⟨m,mt mem_singleton.mp n⟩)).imp id (l _ n)

end DGraph.Six

end
end Xu
