import XuGraph.Chapter04.CubeRotation
import XuGraph.Chapter01.Fan

namespace Xu.CubeRoutes
open Finset
variable {n d : ℕ} {x y : Word n} (e : Fin d ≃ ↥(changed x y))

def flip (i : Fin n) (v : Word n) : Word n := fun j => if j = i then !(v j) else v j

theorem toggle (i : Fin n) (v : Word n) : (graph n).Adj v (flip i v) := by
  apply neighbor i
  intro j
  by_cases h : j = i <;> simp [flip,h]

theorem flip_inj (i : Fin n) : Function.Injective (flip i) := by
  have a (v : Word n) : flip i (flip i v) = v := by
    funext j
    by_cases h : j = i <;> simp [flip,h]
  exact Function.LeftInverse.injective (g := flip i) a

theorem flip_adj (i : Fin n) {v w : Word n} (h : (graph n).Adj v w) :
    (graph n).Adj (flip i v) (flip i w) := by
  rw [graph,UGraph.asGraph_adj] at h ⊢
  have a : changed (flip i v) (flip i w) = changed v w := by
    ext j
    rw [mem_changed,mem_changed]
    by_cases t : j = i <;> simp [flip,t]
  exact (congrArg card a).trans h

theorem first_step (a : Fin d) : state e a 1 = flip (e a) x := by
  funext i
  by_cases p : i ∈ changed x y
  · obtain ⟨c,hc⟩ := e.surjective ⟨i,p⟩
    obtain rfl : (e c).val = i := congrArg Subtype.val hc
    simp only [at_rank,flip,Subtype.val_inj,e.injective.eq_iff]
    have u : rank a c < 1 ↔ c = a := by unfold rank;split <;> omega
    simp only [u]
    split
    · have t := mem_changed.mp (e c).property
      revert t
      cases x (e c) <;> cases y (e c) <;> decide
    rfl
  have v : i ≠ (e a).val := fun t => p (t.symm ▸ (e a).property)
  simp [fixed e _ _ p,flip,v]

theorem distinct (a : Fin d) : ((List.range (d+1)).map (state e a)).Nodup := by
  apply List.Nodup.map_on _ List.nodup_range
  intro t i u j h
  rw [List.mem_range] at i j
  rcases lt_trichotomy t u with l|l|l
  · exact (strict e a l (by omega) h).elim
  · exact l
  exact (strict e a l (by omega) h.symm).elim

structure Spec (i : Fin n) (p : (graph n).Walk x y) : Prop where
  simple : p.Simple
  size : p.length = if i ∈ changed x y then d else d+2
  next : p.vertices[1]? = some (flip i x)
  marker : ∀ z ∈ p.vertices, z ≠ x → z ≠ y → ∀ j ∉ changed x y, (z j ≠ x j ↔ j = i)
  rotation : ∀ z ∈ p.vertices, z ≠ x → z ≠ y → ∀ h : i ∈ changed x y,
    ∃ t, 0 < t ∧ t < d ∧ z = state e (e.symm ⟨i,h⟩) t

def route (base : Fin d) (i : Fin n) : List (Word n) :=
  if h : i ∈ changed x y then (List.range (d+1)).map (state e (e.symm ⟨i,h⟩))
  else x :: ((List.range (d+1)).map (flip i ∘ state e base) ++ [y])

theorem direct (base a : Fin d) : ∃ p : (graph n).Walk x y,
    Spec e (e a) p ∧ p.vertices = route e base (e a) := by
  obtain ⟨p,h⟩ := Chain.of_sequence (R := (graph n).step) (m := d) (state e a) (step e a)
  have v : ∃ q : (graph n).Walk x y, q.vertices = (List.range (d+1)).map (state e a) := by
    have s : ∃ q : (graph n).Walk (state e a 0) (state e a d),
        q.vertices = (List.range (d+1)).map (state e a) := ⟨p,h⟩
    rw [first,last] at s
    exact s
  obtain ⟨q,r⟩ := v
  refine ⟨q,⟨?_,?_,?_,?_,?_⟩,by simp [route,(e a).property,r]⟩
  · rw [Chain.Simple,r];exact distinct e a
  · have t := q.length_vertices
    rw [r,List.length_map,List.length_range] at t
    rw [if_pos (e a).property];omega
  · rw [r,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range];have := a.isLt;omega),List.getElem_range]
    exact congrArg some (first_step e a)
  · intro z hz _ _ i hi
    rw [r] at hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    have v : i ≠ (e a).val := fun t => hi (t.symm ▸ (e a).property)
    simp [fixed e _ _ hi,v]
  intro z hz hx hy _
  rw [r] at hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  rw [List.mem_range] at ht
  have m : t ≠ 0 := fun u => hx (u.symm ▸ first e a)
  have l : t ≠ d := fun u => hy (u.symm ▸ last e a)
  exact ⟨t,by omega,by omega,by simp⟩

theorem detour (a : Fin d) (i : Fin n) (hi : i ∉ changed x y) :
    ∃ p : (graph n).Walk x y, Spec e i p ∧ p.vertices = route e a i := by
  let f := flip i ∘ state e a
  obtain ⟨p,h⟩ := Chain.of_sequence (R := (graph n).step) (m := d) f
    (fun t ht => flip_adj i (step e a t ht))
  obtain ⟨b,l⟩ : (graph n).Adj x (f 0) := by simpa [f,first] using toggle i x
  obtain ⟨c,m⟩ : (graph n).Adj (f d) y := by
    have g := toggle i y
    rw [graph,UGraph.asGraph_adj] at g ⊢
    simpa [f,last] using g.symm
  let q : (graph n).Walk x y := .cons b l (p.append (.cons c m (.nil y)))
  have r : q.vertices = x :: ((List.range (d+1)).map f ++ [y]) := by
    simp only [q,Chain.vertices,Chain.append_vertices_full,h,List.tail_cons]
  have marker (t : ℕ) (j : Fin n) (w : j ∉ changed x y) : f t j ≠ x j ↔ j = i := by
    by_cases g : j = i <;> simp only [f,Function.comp_apply,flip,fixed e a t w] <;> simp [g]
  have out (z : Word n) (eq : z i = x i) : z ∉ (List.range (d+1)).map f := by
    intro u
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp u
    exact (marker t i hi).mpr rfl eq
  have xy : y i = x i := (not_ne_iff.mp (mt mem_changed.mpr hi)).symm
  have ne : x ≠ y := fun u => mem_changed.mp (e a).property (congrFun u _)
  refine ⟨q,⟨?_,?_,?_,?_,?_⟩,by rw [route,dif_neg hi];exact r⟩
  · have nd : ((List.range (d+1)).map f).Nodup := by
      rw [show f = flip i ∘ state e a from rfl,← List.map_map]
      exact (distinct e a).map (flip_inj _)
    rw [Chain.Simple,r,List.nodup_cons,List.nodup_append]
    exact ⟨by simp [out x rfl,ne],nd,by simp,by simpa using out y xy⟩
  · have t := q.length_vertices
    rw [r,List.length_cons,List.length_append,List.length_map,List.length_range] at t
    rw [if_neg hi];simp at t;omega
  · simp [r,List.range_succ_eq_map (n := d),f,first]
  · intro z hz hx hy
    rw [r,List.mem_cons,List.mem_append,List.mem_singleton] at hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ((hz.resolve_left hx).resolve_right hy)
    exact marker t
  exact fun _ _ _ _ t => (hi t).elim

end Xu.CubeRoutes
