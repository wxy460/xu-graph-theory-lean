import XuGraph.Chapter03.DMPContinue
import XuGraph.Chapter03.DMPRun

namespace Xu.DMP
open UGraph Set
variable {n m : ℕ} {E : Fin m → Fin n × Fin n} {i j : Fin m} {e : Edge} {r p : Route}

def tag (E : Fin m → Fin n × Fin n) (i : Fin m) : Edge := edge (E i).1.val (E i).2.val
abbrev net (E : Fin m → Fin n × Fin n) := graphSet (edgeList E)

theorem normalized : (edgeList E).map normal = (List.finRange m).map (tag E) := by
  rw [edgeList,List.map_map];rfl

theorem mem_net : e ∈ net E ↔ ∃ i, tag E i = e := by
  simp [net,graphSet,normalized,eds,List.mem_finRange]

theorem tag_mem (E : Fin m → Fin n × Fin n) (i : Fin m) : tag E i ∈ net E :=
  mem_net.mpr ⟨i,rfl⟩

theorem tag_bound {v : ℕ} (a : e ∈ net E) (b : Inc e v) : v < n := by
  obtain ⟨i,rfl⟩ := mem_net.mp a
  rw [tag,inc_edge] at b
  rcases b with rfl|rfl <;> exact Fin.isLt _

theorem eq_edge {x y a b : ℕ} : edge x y = edge a b ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp [edge];omega

def hit (v x : ℕ) := if x = v then 1 else 0
def mult (v : ℕ) (e : Edge) := hit v e.1 + hit v e.2

theorem mult_edge (v x y : ℕ) : mult v (edge x y) = hit v x + hit v y := by
  rcases le_total x y with h|h
  · simp [mult,edge,min_eq_left h,max_eq_right h]
  simp [mult,edge,min_eq_right h,max_eq_left h,add_comm]

theorem arc_sum (v x y : ℕ) (l : Route) :
    ((chain (arc x l y)).map (mult v)).sum =
      hit v x + hit v y + 2 * (l.map (hit v)).sum := by
  induction l generalizing x with
  | nil => simpa [chain,arc] using mult_edge v x y
  | cons a l ih =>
    change ((edge x a :: chain (arc a l y)).map (mult v)).sum = _
    rw [List.map_cons,List.sum_cons,ih,mult_edge,List.map_cons,List.sum_cons]
    omega

theorem ring_sum (v : ℕ) (r : Route) : Even (((border r).map (mult v)).sum) := by
  match r with
  | [] => simp [border,chain]
  | x :: l =>
    change Even (((chain (arc x l x)).map (mult v)).sum)
    rw [arc_sum]
    exact ⟨hit v x + (l.map (hit v)).sum,by omega⟩

def row (E : Fin m → Fin n × Fin n) (r : Route) :=
  Finset.univ.filter (fun i => tag E i ∈ border r)

theorem in_row : i ∈ row E r ↔ tag E i ∈ rim r := by simp [row,rim]

variable [Nonempty (Fin n)]

theorem tag_inj (h : (Grid.graph E).Simple) : Function.Injective (tag E) := by
  intro i j u
  apply h.2
  apply Sym2.eq_iff.mpr
  exact (eq_edge.mp u).imp (fun a => ⟨Fin.ext a.1,Fin.ext a.2⟩)
    (fun a => ⟨Fin.ext a.1,Fin.ext a.2⟩)

theorem tag_inc {v : Fin n} : Inc (tag E i) v.val ↔ (Grid.graph E).Inc i v := by
  simp [tag,UGraph.Inc,Grid.graph,Fin.ext_iff]

theorem tag_step {x y : Fin n} :
    tag E i = edge x.val y.val ↔ (Grid.graph E).ends i = s(x,y) := by
  rw [tag,eq_edge,Grid.graph,Sym2.eq_iff]
  simp [Fin.ext_iff]

theorem mult_tag (E : Fin m → Fin n × Fin n) (v : Fin n) (i : Fin m) :
    mult v.val (tag E i) = UGraph.multiplicity v ((Grid.graph E).ends i) := by
  rw [tag,mult_edge]
  simp [hit,UGraph.multiplicity,Grid.graph,Fin.ext_iff]

theorem row_even (h : (Grid.graph E).Simple) (w : Ring (net E) r) :
    (Grid.graph E).EvenOn (row E r) := by
  intro v
  have a : (Grid.graph E).degreeOn (row E r) v =
      ∑ e ∈ (border r).toFinset, mult v.val e := by
    apply Finset.sum_bij (fun i _ => tag E i)
    · exact fun _ m => List.mem_toFinset.mpr (in_row.mp m)
    · exact fun _ _ _ _ k => tag_inj h k
    · intro b t
      obtain ⟨i,rfl⟩ := mem_net.mp (w.valid (List.mem_toFinset.mp t))
      exact ⟨i,in_row.mpr (List.mem_toFinset.mp t),rfl⟩
    exact fun i _ => (mult_tag E v i).symm
  rw [a,List.sum_toFinset _ w.once]
  exact ring_sum _ _

end Xu.DMP
