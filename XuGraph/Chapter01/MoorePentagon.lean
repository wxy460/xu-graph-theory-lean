import XuGraph.Chapter01.MooreRules

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

abbrev F := Fin 5

def Rim (i j : F) := j = i+1 ∨ i = j+1

def Across (i j : F) := j = i+2 ∨ i = j+2

instance (i j : F) : Decidable (Rim i j) := by unfold Rim; infer_instance

instance (i j : F) : Decidable (Across i j) := by unfold Across; infer_instance

theorem compare5 (i j : F) : i = j ∨ Rim i j ∨ Across i j := by revert i j; decide

theorem across_iff (i j : F) : Across i j ↔ i ≠ j ∧ ¬Rim i j := by revert i j;decide

structure Pentagon (G : UGraph V E) where
  atV : F → V
  step : ∀ i, G.Adj (atV i) (atV (i+1))

namespace Pentagon

variable (p : Pentagon G) (r : Local G) {i j : F}

def Has (x : V) := ∃ i, p.atV i = x

theorem contains (i : F) : p.Has (p.atV i) := ⟨i,rfl⟩

theorem join (a : Rim i j) : G.Adj (p.atV i) (p.atV j) := by
  rcases a with rfl|rfl
  · exact p.step _
  exact G.adj_symm (p.step _)

include r

theorem gap (i : F) : p.atV i ≠ p.atV (i+2) := by
  intro e
  have c := p.step (i+4)
  rw [(by decide : ∀ k : F, k+4+1=k) i,e] at c
  apply r.triangle (p.step (i+2)) (G.adj_symm c)
  exact p.join ((by decide : ∀ k : F, Rim (k+2+1) (k+4)) i)

theorem inj : Function.Injective p.atV := by
  intro i j eq
  rcases compare5 i j with t|t|rfl|rfl
  · exact t
  · exact (r.ne (p.join t) eq).elim
  · exact (p.gap r _ eq).elim
  exact (p.gap r _ eq.symm).elim

theorem induced (i j : F) : G.Adj (p.atV i) (p.atV j) ↔ Rim i j := by
  refine ⟨fun h => ?_,p.join⟩
  rcases compare5 i j with rfl|t|rfl|rfl
  · exact (r.ne h rfl).elim
  · exact t
  · exact (r.triangle (p.step _) h (p.join ((by decide : ∀ k : F, Rim (k+1) (k+2)) i))).elim
  exact (r.triangle (p.step _) (G.adj_symm h) (p.join ((by decide : ∀ k : F, Rim (k+1) (k+2)) j))).elim

theorem one_neighbor (hx : ¬p.Has x) (a : G.Adj x (p.atV i))
    (b : G.Adj x (p.atV j)) : i = j := by
  rcases compare5 i j with t|t|t
  · exact t
  · exact (r.triangle a b (p.join t)).elim
  have f : ∀ i j, Across i j → ∃ k, Rim i k ∧ Rim j k := by decide
  obtain ⟨k,u,v⟩ := f i j t
  have ne : p.atV i ≠ p.atV j := (p.inj r).ne ((across_iff i j).mp t).1
  exact (hx ⟨k,r.square ne (p.join u) (p.join v) (G.adj_symm a) (G.adj_symm b)⟩).elim

end Pentagon

theorem first_pentagon [Fintype V] (r : Rules G d) (hd : 2 ≤ d) : Nonempty (Pentagon G) := by
  obtain ⟨a⟩ := G.vertices
  have ge (x : V) : 1 < #(near G x) := (r.degree x).symm ▸ hd
  obtain ⟨b,bm⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) (ge a))
  obtain ⟨c,cm,ca⟩ := exists_mem_ne (ge b) a
  obtain ⟨x,xm,xb⟩ := exists_mem_ne (ge c) b
  have ab := mem_near.mp bm
  have bc := mem_near.mp cm
  have cx := mem_near.mp xm
  obtain ⟨z,az,xz⟩ := r.close ab bc cx ca.symm xb.symm
  refine ⟨⟨![a,b,c,x,z],?_⟩⟩
  intro i
  fin_cases i
  · exact ab
  · exact bc
  · exact cx
  · exact xz
  exact G.adj_symm az

end MooreUnique

end
end Xu
