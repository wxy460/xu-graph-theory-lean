import XuGraph.Chapter06.ThreeConnected

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

theorem single_pair (h : P.Counter) (d : Within L {x,y})
    (s : ∀ e ∈ L, e ∈ P.edges) :
    L = Multiset.replicate L.card s(x,y) := by
  rw [Multiset.eq_replicate_card]
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro m
    obtain ⟨a,b⟩ := d m
    simp only [mem_insert,mem_singleton] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl
    · exact (h.no_loop _ (s _ m)).elim
    · rfl
    · exact Sym2.eq_swap
    exact (h.no_loop _ (s _ m)).elim

theorem pair_width (t : x ≠ y) (n : ℕ) : width (Multiset.replicate n s(x,y)) {x} = n := by
  induction n with
  | zero => simp
  | succ i ih => simp [Multiset.replicate_succ,t.symm,ih,add_comm]

theorem pair_half {n : ℕ} (e : n % 2 = 0) (x y : V) :
    ∃ D, forget D = Multiset.replicate n s(x,y) ∧ ∀ A, net D A = 0 := by
  let T := Multiset.replicate (n/2) (x,y)
  refine ⟨T + oppose T,?_,fun A => by simp⟩
  have v : forget T = Multiset.replicate (n/2) s(x,y) := Multiset.map_replicate _ _ _
  rw [forget_add,forget_oppose,v,← Multiset.replicate_add,show n/2 + n/2 = n by omega]

theorem Border.none (b : Border H {x,y}) (w : Within (forget H) S)
    (s : ∀ z, s(x,z) ∈ forget H → z = y) : Within (forget H) (S.erase x) := by
  have k : ∀ z, s(x,z) ∉ forget H := by
    intro z m
    obtain rfl := s z m
    obtain ⟨⟨i,j⟩,u,e⟩ := Multiset.mem_map.mp m
    apply b u
    rcases Sym2.eq_iff.mp (show s(i,j) = s(x,z) from e) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  intro i j m
  have a : i ≠ x := by rintro rfl; exact k j m
  have c : j ≠ x := by rintro rfl; exact k i (Sym2.eq_swap ▸ m)
  exact ⟨mem_erase.mpr ⟨a,(w m).1⟩,mem_erase.mpr ⟨c,(w m).2⟩⟩

theorem Counter.parallel (h : P.Counter) (a : x ∈ P.nodes) (u : P.want x = 0)
    (t : P.total {x} = 0) (e : s(x,y) ∈ P.edges) (o : ∀ z, s(x,z) ∈ P.edges → z = y) :
    False := by
  have c := (h.ends e).2
  have l : x ≠ y := by rintro rfl; exact h.no_loop _ e
  have j : ({x,y} : Finset V) ⊆ P.nodes := insert_subset a (singleton_subset_iff.mpr c)
  obtain ⟨T,f,_,p⟩ := h.shrink j (by rw [card_pair l];decide)
  obtain ⟨D,H,rfl,d,b⟩ := split_off T {x,y}
  rw [forget_add] at f
  have rl : ∀ v ∈ forget D, v ∈ P.edges := fun v m => f ▸ Multiset.mem_add.mpr (Or.inl m)
  have rr : ∀ v ∈ forget H, v ∈ P.edges := fun v m => f ▸ Multiset.mem_add.mpr (Or.inr m)
  have r := single_pair h d rl
  have k := b.none (S := P.nodes) (fun _ _ m => h.ends (rr _ m)) (fun z m => o z (rr _ m))
  have i : width (forget H) {x} = 0 := by
    by_contra! g
    obtain ⟨v,s,z,_,m⟩ := width_pos.mp (Nat.pos_of_ne_zero g)
    exact (mem_erase.mp (k m).1).1 (mem_singleton.mp s)
  have well := h.parity {x} (singleton_subset_iff.mpr a)
  rw [degree,← f,width_add,i,t,add_zero,add_zero,r,pair_width l,goal_one,u,gap_zero,Nat.zero_mod] at well
  obtain ⟨I,q,w⟩ := pair_half well x y
  apply h.bad
  apply h.last (D := I + H) (by rw [forget_add,q,← r,f]) c
  intro v m z
  rw [net_add,w,zero_add]
  by_cases g : v = x
  · subst v
    rw [total_one] at t
    simp [net_outside k (notMem_erase _ _),u,(Nat.add_eq_zero_iff.mp t).1,(Nat.add_eq_zero_iff.mp t).2]
  have n : v ∉ ({x,y} : Finset V) := by simp [g,z]
  simpa only [net_add,net_outside d n,zero_add] using p v m n

end Task

end ModThree

end
end Xu
