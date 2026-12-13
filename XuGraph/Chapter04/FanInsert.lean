import XuGraph.Chapter04.FanArc
import XuGraph.Chapter01.OddWalk

namespace Xu.Chain
open Finset
open scoped Classical
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {A Y : Finset V} {k : ℕ}

theorem simple_tail (p : Chain R x y) (h : p.Simple) :
    x ∉ p.vertices.tail ∧ p.vertices.tail.Nodup := by
  rw [Simple,p.first_tail,List.nodup_cons] at h
  exact h

theorem end_in_tail (p : Chain R x y) (n : x ≠ y) : y ∈ p.vertices.tail := by
  have h := p.end_mem
  rw [p.first_tail] at h
  exact (List.mem_cons.mp h).resolve_left n.symm

theorem RoundOn.insert_fan (r : RoundOn R A) (F : Fan R x A k) (m : 2 ≤ k)
    (sym : ∀ ⦃e u v⦄, R e u v → R e v u)
    (s : Y ⊆ A) (l : (Y \ F.tips).card < k) :
    ∃ B, RoundOn R B ∧ 3 ≤ B.card ∧ insert x Y ⊆ B := by
  have dis : Disjoint F.tips (Y \ F.tips) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 u
  obtain ⟨u,hu,v,hv,ne,q,dq,sub,keep⟩ := r.keep F.subset
    (sdiff_subset.trans s) dis (by rw [F.tip_count];exact m) (by rw [F.tip_count];exact l)
  obtain ⟨p,dp,hit,only⟩ := F.between sym hu hv ne
  obtain ⟨i,j⟩ := p.simple_tail dp
  obtain ⟨a,b⟩ := q.simple_tail dq
  have nd : (p.append q).vertices.tail.Nodup := by
    rw [tail_append,List.nodup_append]
    refine ⟨j,b,?_⟩
    rintro z hz _ w rfl
    have t := only z (List.mem_of_mem_tail hz) (sub (List.mem_toFinset.mpr (List.mem_of_mem_tail w)))
    exact t.elim (fun e => i (e ▸ hz)) (fun e => a (e ▸ w))
  let B := (p.append q).vertices.tail.toFinset
  have full : q.vertices.toFinset ⊆ B := by
    intro z hz
    have t := List.mem_toFinset.mp hz
    rw [q.first_tail] at t
    refine List.mem_toFinset.mpr ?_
    rw [tail_append,List.mem_append]
    exact (List.mem_cons.mp t).imp (fun r : z = v => r.symm ▸ p.end_in_tail ne) id
  have yb : Y ⊆ B := by
    intro z hz
    by_cases f : z ∈ F.tips
    · exact full (keep (mem_union_left _ f))
    exact full (keep (mem_union_right _ (mem_sdiff.mpr ⟨hz,f⟩)))
  have xq : x ∉ q.vertices.toFinset := fun h => F.outside (sub h)
  have xb : x ∈ B := by
    refine List.mem_toFinset.mpr ?_
    rw [tail_append]
    apply List.mem_append_left
    rw [p.first_tail] at hit
    exact (List.mem_cons.mp hit).resolve_left (fun e => xq (List.mem_toFinset.mpr (e.symm ▸ q.end_mem)))
  refine ⟨B,⟨u,_,nd,rfl⟩,?_,insert_subset xb yb⟩
  have lt := card_lt_card (show q.vertices.toFinset ⊂ B from
    ⟨full,fun s => xq (s xb)⟩)
  have t := card_le_card (show F.tips ⊆ q.vertices.toFinset from subset_union_left.trans keep)
  rw [F.tip_count] at t
  omega

theorem RoundOn.realize (r : RoundOn R A) {ends : E → Sym2 V} (ok : Compatible R ends)
    (h : 3 ≤ A.card) :
    ∃ v, ∃ p : Chain R v v, p.IsCycle ∧ p.length = A.card ∧ p.vertices.toFinset = A := by
  obtain ⟨v,p,nd,rfl⟩ := r
  have t : p.vertices.tail.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup nd,List.length_tail,p.length_vertices,Nat.add_sub_cancel]
  have c := p.reduced_cycle ok nd (by omega) (by omega)
  refine ⟨v,p,c,t.symm,?_⟩
  ext z
  simp only [List.mem_toFinset]
  exact ⟨c.mem_tail,List.mem_of_mem_tail⟩

theorem RoundOn.extend [Fintype V] (r : RoundOn R A) (c : 2 ≤ A.card)
    (sym : ∀ ⦃e u v⦄, R e u v → R e v u)
    (h : k ≤ connectivity R) (pos : 2 ≤ k) (i : x ∉ A) (s : Y ⊆ A)
    (l : Y.card < k ∨ A.card < 2*k) :
    ∃ B, RoundOn R B ∧ 3 ≤ B.card ∧ insert x Y ⊆ B := by
  obtain ⟨F⟩ := fan_lemma h i
  refine r.insert_fan F (by omega) sym s ?_
  have t := card_le_card (show Y \ F.tips ⊆ A \ F.tips from sdiff_subset_sdiff s (Subset.refl _))
  rw [card_sdiff_of_subset F.subset,F.tip_count] at t
  have z := card_le_card (show Y \ F.tips ⊆ Y from sdiff_subset)
  omega

end Xu.Chain
