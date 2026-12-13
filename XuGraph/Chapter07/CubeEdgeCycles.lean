import XuGraph.Chapter07.CubeAction
import XuGraph.Chapter07.EdgeOrbits
import XuGraph.Chapter01.CubeCycles

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

theorem carry_edge (a : G.EdgeTransitive) {j : ℕ} (h : Chain.CycleLength G.step j) (lo : 3 ≤ j)
    (e : E) : ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = j ∧ e ∈ p.edges := by
  obtain ⟨x,p,hp,rfl⟩ := h
  cases p with
  | nil => exact (Nat.lt_irrefl _ hp.1).elim
  | @cons x y _ g s p =>
    obtain ⟨f,m⟩ := a g e
    obtain ⟨q,d,l⟩ := p.map_vertices (T := G.step) f.val
      (fun i u v k => (f.property u v).mp ⟨i,k⟩)
    have step : G.step e (f.val x) (f.val y) := by
      rw [UGraph.step,← m,show G.ends g = _ from s]
      rfl
    have nq : q.Simple := by
      rw [Chain.Simple,d]
      exact List.Nodup.map f.val.injective (show p.Simple from hp.2.1)
    change 3 ≤ p.length + 1 at lo
    exact ⟨_,.cons e step q,Chain.cycle_cons (ends := G.ends) (fun _ _ _ i => i) step q nq (by omega),
      congrArg Nat.succ l,List.mem_cons_self⟩

open CubeRoutes

theorem send_pair {x y u v : Word n} (a : (graph n).Adj x y) (b : (graph n).Adj u v) :
    ∃ p : aut n, p.val x = u ∧ p.val y = v := by
  obtain ⟨i,rfl⟩ := change_dim a
  obtain ⟨j,rfl⟩ := change_dim b
  let σ := Equiv.swap i j
  let p : Signed n := ⟨fun k => Equiv.swap (x (σ.symm k)) (u k),σ⟩
  have h : (action n p).val x = u := by
    funext k
    change Equiv.swap (x (σ.symm k)) (u k) (x (σ.symm k)) = _
    exact Equiv.swap_apply_left _ _
  refine ⟨action n p,h,?_⟩
  have e := ((action n p).property _ _).mp (toggle i x)
  rw [h] at e
  obtain ⟨k,hk⟩ := change_dim e
  have r : (action n p).val (flip i x) j ≠ u j := by
    rw [← h]
    intro eq
    have s := (p.left j).injective eq
    change flip i x (σ.symm j) = x (σ.symm j) at s
    simp [σ,CubeRoutes.flip] at s
  have eq : j = k := by
    by_contra ne
    rw [hk] at r
    simp [CubeRoutes.flip,ne] at r
  rwa [eq]

theorem edge_transitive (n : ℕ) : (graph n).EdgeTransitive := by
  intro a b
  obtain ⟨⟨x,y⟩,i⟩ := Sym2.mk_surjective ((graph n).ends a)
  obtain ⟨⟨u,v⟩,j⟩ := Sym2.mk_surjective ((graph n).ends b)
  obtain ⟨f,h,k⟩ := send_pair (n := n) (x := x) (y := y) (u := u) (v := v) ⟨a,i.symm⟩ ⟨b,j.symm⟩
  refine ⟨f,?_⟩
  rw [← i,← j]
  change s(f.val x,f.val y) = s(u,v)
  rw [h,k]

theorem edge_even (n : ℕ) (e : (cube n).edgeSet) (l : ℕ) (ev : Even l)
    (lo : 4 ≤ l) (hi : l ≤ 2^n) :
    ∃ x, ∃ p : (graph n).Walk x x, p.IsCycle ∧ p.length = l ∧ e ∈ p.edges := by
  have b := Cube.vertex_even_pancyclic n (fun _ => false) l ev lo (by rwa [cube_order])
  exact carry_edge (edge_transitive n) ⟨_,b⟩ (by omega) e

end Boxes

end
end Xu
