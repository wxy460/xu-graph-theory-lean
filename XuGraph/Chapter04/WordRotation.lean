import XuGraph.Chapter04.ShortRoutes
import XuGraph.Chapter01.WordNetworks
import Mathlib.Data.List.Rotate

namespace Xu.FreeWord
open Finset
variable {d n : ℕ} {h : 2 ≤ d}

abbrev W (h : 2 ≤ d) (n : ℕ) := (freeLetters d h).Word n
abbrev D (h : 2 ≤ d) (n : ℕ) := (freeLetters d h).graph n

def letters (x : W h n) := List.ofFn x.val

theorem size (x : W h n) : (letters x).length = n+1 := List.length_ofFn

theorem realize (L : List (Fin d)) (m : L.length = n+1) :
    ∃ x : W h n, letters x = L := by
  let u : ∀ k, L.length = k → ∃ f : Fin k → Fin d, List.ofFn f = L :=
    fun k e => by subst k;exact ⟨_,List.ofFn_get L⟩
  obtain ⟨f,t⟩ := u _ m
  exact ⟨⟨f,fun _ => trivial⟩,t⟩

theorem arc (x y : W h n) :
    (D h n).Arc x y ↔ (letters x).tail = (letters y).dropLast := by
  rw [D,Alphabet.shift,letters,letters,List.ofFn_succ,List.ofFn_succ' y.val,List.tail_cons,
    List.concat_eq_append,List.dropLast_concat]
  exact ⟨fun a => congrArg List.ofFn (funext a.1),fun t =>
    ⟨fun i => congrFun (List.ofFn_injective t) i,trivial⟩⟩

theorem steps (x : W h n) (k : ℕ) :
    ∃ z : W h n, letters z = (letters x).rotate k ∧
      ∃ p : (D h n).DirectedWalk x z, p.length = k ∧
        ∀ v ∈ p.vertices, (letters v).Perm (letters x) := by
  induction k with
  | zero => exact ⟨x,by simp,.nil _,rfl,by simp [Chain.vertices]⟩
  | succ k ih =>
    obtain ⟨y,t,p,a,m⟩ := ih
    obtain ⟨z,u⟩ := realize (h := h) (n := n) ((letters y).rotate 1)
      (by rw [List.length_rotate,size])
    have r := u.trans (by rw [t,List.rotate_rotate])
    have i : (D h n).Arc y z := by
      rw [arc,u]
      cases letters y with
      | nil => simp
      | cons x l => rw [List.rotate_cons_succ,List.rotate_zero,List.dropLast_concat,List.tail_cons]
    obtain ⟨e,b⟩ := i
    refine ⟨z,r,p.snoc e b,?_,?_⟩
    · rw [Chain.snoc,Chain.append_length,a];rfl
    rw [Chain.snoc_vertices]
    intro v j
    rcases List.mem_append.mp j with w|w
    · exact m _ w
    obtain rfl := List.mem_singleton.mp w
    rw [r]
    exact List.rotate_perm _ _

theorem rotate_between (x y : W h n) (s : List (Fin d)) (u : Fin d)
    (a : (letters x).tail = s) (b : (letters y).dropLast = s) :
    ∃ v w, (D h n).Arc x v ∧ (D h n).Arc w y ∧
      ∃ p : (D h n).DirectedWalk v w, p.length = n ∧
        ∀ z ∈ p.vertices, (letters z).Perm (s ++ [u]) := by
  have l : s.length = n := by rw [← a,List.length_tail,size,Nat.add_sub_cancel]
  obtain ⟨v,t⟩ := realize (h := h) (n := n) (s ++ [u]) (by simp [l])
  obtain ⟨w,r,p,i,m⟩ := steps v n
  have j : letters w = [u] ++ s := by
    rw [r,t]
    exact l ▸ List.rotate_append_length_eq s [u]
  refine ⟨v,w,?_,?_,p,i,fun z e => by rw [← t];exact m z e⟩
  · rw [arc,t,a,List.dropLast_concat]
  rw [arc,j,b];rfl

theorem unique (s : List (Fin d)) {u v : Fin d} (a : (s ++ [u]).Perm (s ++ [v])) :
    u = v := by simpa using (List.perm_append_left_iff s).mp a

theorem via_letter (x y : W h n) (a : (D h n).Arc x y) (b : x ≠ y)
    (u : Fin d) (i : u ≠ x.val 0) (j : u ≠ y.val (Fin.last n)) :
    ∃ p : (D h n).DirectedWalk x y, p.Simple ∧ p.length ≤ n+2 ∧
      (∃ v ∈ p.vertices, v ≠ x ∧ v ≠ y) ∧
      ∀ z ∈ p.vertices, z = x ∨ z = y ∨ (letters z).Perm ((letters x).tail ++ [u]) := by
  let s := (letters x).tail
  obtain ⟨v,w,⟨e,t⟩,⟨g,r⟩,p,m,l⟩ := rotate_between x y s u rfl ((arc x y).mp a).symm
  obtain ⟨q,k,f,o⟩ := p.shorten
  have z (v) (b : v ∈ q.vertices) := l v (f b)
  have xx : x ∉ q.vertices := by
    intro e
    apply i
    apply unique s
    apply (z x e).symm.trans
    dsimp [s,letters]
    rw [List.ofFn_succ,List.tail_cons]
    exact List.perm_append_comm (l₁ := [x.val 0]) (l₂ := List.ofFn (fun i : Fin n => x.val i.succ))
  have yy : y ∉ q.vertices := by
    intro e
    apply j
    apply unique s
    apply (z y e).symm.trans
    rw [show s = (letters y).dropLast from (arc x y).mp a,letters,List.ofFn_succ',
      List.concat_eq_append,List.dropLast_concat]
  refine ⟨.cons e t (q.snoc g r),?_,?_,?_,?_⟩
  · rw [Chain.Simple,Chain.vertices,Chain.snoc_vertices,List.nodup_cons,List.nodup_append]
    exact ⟨by simp [xx,b],k,List.nodup_singleton _,by
      intro a m b i e
      obtain rfl := List.mem_singleton.mp i
      exact yy (e ▸ m)⟩
  · change (q.snoc g r).length + 1 ≤ n+2
    rw [Chain.snoc,Chain.append_length]
    change q.length+1+1 ≤ n+2
    omega
  · rw [Chain.vertices,Chain.snoc_vertices]
    refine ⟨v,List.mem_cons_of_mem _ (List.mem_append_left _ q.start_mem),?_,?_⟩
    · exact fun h => xx (h ▸ q.start_mem)
    exact fun h => yy (h ▸ q.start_mem)
  rw [Chain.vertices,Chain.snoc_vertices]
  intro a l
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at l
  exact l.elim Or.inl (fun c => .inr (c.symm.imp_right (z _)))

end Xu.FreeWord
