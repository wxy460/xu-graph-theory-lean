import XuGraph.Chapter03.PrismPlanarity
import XuGraph.Chapter03.Wheels

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E} {a b : V} {n : ℕ}

def PolygonOrder (G : UGraph V E) (f : Fin (n+3) ≃ V) :=
  ∀ i j, G.Adj (f i) (f j) ↔ i+1 = j ∨ j+1 = i

namespace Prism

theorem adjacent_at (p : G.Walk a b) (i : ℕ) (h : i+1 < p.vertices.length) :
    G.Adj p.vertices[i] p.vertices[i+1] := by
  induction p generalizing i with
  | nil => simp [Chain.vertices] at h
  | @cons x y z e s p ih =>
    cases i with
    | zero =>
      have eq : p.vertices[0]'(by rw [p.length_vertices];omega) = y := by
        cases p <;> rfl
      simp only [Chain.vertices,List.getElem_cons_zero,List.getElem_cons_succ,eq]
      exact ⟨e,s⟩
    | succ i =>
      simp only [Chain.vertices,List.length_cons] at h
      exact ih i (by omega)

theorem last_at (p : G.Walk a b) (i : ℕ) (h : i = p.length) :
    p.vertices[i]'(by rw [p.length_vertices];omega) = b := by
  induction p generalizing i with
  | nil => subst i;rfl
  | cons e s p ih =>
    cases i with
    | zero => simp [Chain.length,Chain.edges] at h
    | succ i => exact ih i (Nat.succ.inj h)

theorem polygon_steps [Fintype V] (c : G.Hamiltonian) (o : G.order = n+3) :
    ∃ f : Fin (n+3) ≃ V, ∀ i, G.Adj (f i) (f (i+1)) := by
  obtain ⟨x,p,h⟩ := c
  have t : p.length = n+3 := h.length_eq.trans o
  have l : p.vertices.tail.length = n+3 := by
    rw [List.length_tail,p.length_vertices,Nat.add_sub_cancel,t]
  let r (i : Fin (n+3)) := p.vertices.tail[i.val]'(by omega)
  have inj : Function.Injective r := fun _ _ e => Fin.ext (h.1.2.1.getElem_inj_iff.mp e)
  refine ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,(Fintype.card_fin _).trans o.symm⟩),?_⟩
  intro i
  change G.Adj (r i) (r (i+1))
  simp only [r,List.getElem_tail]
  by_cases d : i = Fin.last (n+2)
  · have q := last_at p (i.val+1) (by rw [t,d,Fin.val_last])
    rw [q,d,Fin.last_add_one]
    have u := adjacent_at p 0 (by rw [p.length_vertices,t];omega)
    have s : p.vertices[0]'(by rw [p.length_vertices];omega) = x := by cases p <;> rfl
    rwa [s] at u
  have o' := Fin.val_add_one i
  rw [if_neg d] at o'
  simp only [o']
  have z := (i+1).isLt
  rw [o'] at z
  exact adjacent_at p (i.val+1) (by rw [p.length_vertices,t];omega)

theorem rim_adj (i j : Fin (n+3)) : (cycleGraph (n+2)).Adj i j ↔ i+1 = j ∨ j+1 = i := by
  constructor
  · rintro ⟨k,h⟩
    change s(k,k+1) = s(i,j) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨i,rfl⟩
  exact ⟨j,Sym2.eq_swap ..⟩

theorem polygon_of_steps [Fintype E] {f : Fin (n+3) ≃ V} (l : G.size = n+3)
    (a : ∀ i, G.Adj (f i) (f (i+1))) : G.PolygonOrder f := by
  have u : ∀ i j, (cycleGraph (n+2)).Adj i j → G.Adj (f i) (f j) := by
    intro i j e
    rcases (rim_adj i j).mp e with rfl|rfl
    · exact a i
    exact G.adj_symm (a j)
  obtain ⟨k,v⟩ := preserves_of_adj (H := G) (Wheel.simple_rim n) f.toEmbedding u
  have onto := ((Fintype.bijective_iff_injective_and_card k).mpr
    ⟨k.injective,(Fintype.card_fin _).trans l.symm⟩).2
  intro i j
  rw [← rim_adj]
  refine ⟨?_,u _ _⟩
  rintro ⟨e,d⟩
  obtain ⟨r,rfl⟩ := onto e
  exact ⟨r,Sym2.map.injective f.injective ((v r).trans d)⟩

theorem order_exists [Fintype V] {C : Finset E} (c : G.HamiltonEdges C) (o : G.order = n+3) :
    ∃ f : Fin (n+3) ≃ V, (G.onEdges C).PolygonOrder f := by
  obtain ⟨f,h⟩ := polygon_steps c.spans o
  exact ⟨f,polygon_of_steps ((Fintype.card_coe _).trans (c.2.trans o)) h⟩

end Prism
end Xu.UGraph
