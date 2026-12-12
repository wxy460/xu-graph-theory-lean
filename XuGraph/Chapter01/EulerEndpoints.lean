import XuGraph.Chapter01.EulerCut

namespace Xu
open Finset
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E)

def addArc (x y : V) : DGraph V (Option E) :=
  ⟨D.vertices,fun e => e.elim (x,y) D.ends⟩

theorem connected_addArc (c : D.Connected) (x y : V) : (D.addArc x y).Connected := by
  have sub (a b : V) : D.Arc a b → (D.addArc x y).Arc a b := by
    rintro ⟨e,h⟩
    exact ⟨some e,h⟩
  exact fun u v => Relation.ReflTransGen.mono (fun a b h => h.imp (sub a b) (sub b a)) (c u v)

variable [Fintype E] [DecidableEq V]

theorem addArc_degrees (x y v : V) :
    (D.addArc x y).outDegree v = (if x = v then 1 else 0) + D.outDegree v ∧
    (D.addArc x y).inDegree v = (if y = v then 1 else 0) + D.inDegree v := by
  rw [outDegree,inDegree,Fintype.sum_option,Fintype.sum_option]
  exact ⟨rfl,rfl⟩

theorem endBalance_iff (ne : x ≠ y) : D.EndBalance x y ↔
    D.outDegree x = D.inDegree x + 1 ∧ D.inDegree y = D.outDegree y + 1 ∧
      ∀ v, v ≠ x → v ≠ y → D.BalancedAt v := by
  constructor
  · intro h
    exact ⟨by simpa [ne.symm] using h x,by simpa [ne] using (h y).symm,
      fun v vx vy => by simpa [BalancedAt,vx.symm,vy.symm] using h v⟩
  rintro ⟨a,b,c⟩ v
  by_cases vx : v = x
  · subst v;simpa [ne.symm] using a
  by_cases vy : v = y
  · subst v;simpa [ne] using b.symm
  simpa [BalancedAt,Ne.symm vx,Ne.symm vy] using c v vx vy

variable [Fintype V]

theorem euler_from_iff : Chain.EulerFrom D.step x y ↔ D.Connected ∧ D.EndBalance x y := by
  refine ⟨fun h => ⟨D.connected_of_euler ⟨x,y,h⟩,D.euler_balance h⟩,?_⟩
  rintro ⟨c,b⟩
  have bal : (D.addArc y x).Balanced := by
    intro v
    rw [BalancedAt,(D.addArc_degrees _ _ _).1,(D.addArc_degrees _ _ _).2,add_comm,add_comm _ (D.inDegree _)]
    exact b v
  have tour := (D.addArc y x).euler_iff.mpr ⟨D.connected_addArc c _ _,bal⟩
  obtain ⟨a,f,h,t⟩ := Chain.euler_cut (S := D.step) (fun _ _ _ m => m) tour
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (y,x) = (a,f) from h)
  exact t

theorem open_euler (c : D.Connected) (ne : x ≠ y) :
    Chain.EulerFrom D.step x y ↔
    D.outDegree x = D.inDegree x + 1 ∧ D.inDegree y = D.outDegree y + 1 ∧
      ∀ v, v ≠ x → v ≠ y → D.BalancedAt v := by
  rw [D.euler_from_iff,D.endBalance_iff ne,and_iff_right c]

end DGraph

namespace UGraph
variable (G : UGraph V E)

def addEdge (x y : V) : UGraph V (Option E) :=
  ⟨G.vertices,fun e => e.elim s(x,y) G.ends⟩

theorem connected_addEdge (c : G.Connected) (x y : V) : (G.addEdge x y).Connected := by
  intro a b
  refine Relation.ReflTransGen.mono ?_ (c a b)
  rintro u v ⟨e,h⟩
  exact ⟨some e,h⟩

variable [Fintype E] [DecidableEq V]

theorem addEdge_degree (x y v : V) : (G.addEdge x y).degree v =
    (if x = v then 1 else 0) + (if y = v then 1 else 0) + G.degree v := by
  rw [degree,Fintype.sum_option]
  rfl

theorem euler_from_iff : Chain.EulerFrom G.step x y ↔ G.Connected ∧ G.EndParity x y := by
  refine ⟨fun h => ⟨G.connected_of_euler ⟨x,y,h⟩,G.euler_parity h⟩,?_⟩
  rintro ⟨c,p⟩
  have even : (G.addEdge y x).EvenGraph := by
    intro v
    rw [G.addEdge_degree,Nat.even_add,p v]
    by_cases a : x = v <;> by_cases b : y = v <;> simp [a,b]
  have tour := (G.addEdge y x).euler_iff.mpr ⟨G.connected_addEdge c _ _,even⟩
  obtain ⟨a,b,h,t⟩ := Chain.euler_cut (S := G.step) (fun _ _ _ m => m) tour
  rcases Sym2.eq_iff.mp (show s(y,x) = s(a,b) from h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  exact Chain.reverse_euler (fun _ _ _ e => e.trans Sym2.eq_swap) t

variable [Fintype V]

def oddVertices := univ.filter (fun v => Odd (G.degree v))

theorem odd_mem (v : V) : v ∈ G.oddVertices ↔ ¬ Even (G.degree v) := by
  simp [oddVertices,Nat.not_even_iff_odd]

theorem odd_pair (ne : x ≠ y) : G.EndParity x y ↔ G.oddVertices = {x,y} := by
  constructor
  · intro p
    ext v
    rw [G.odd_mem,p v,mem_insert,mem_singleton]
    grind
  intro eq v
  have h := G.odd_mem v
  rw [eq,mem_insert,mem_singleton] at h
  grind

theorem euler_open_iff : (∃ x y, x ≠ y ∧ Chain.EulerFrom G.step x y) ↔
    G.Connected ∧ #G.oddVertices = 2 := by
  constructor
  · rintro ⟨a,b,ne,h⟩
    obtain ⟨c,p⟩ := G.euler_from_iff.mp h
    exact ⟨c,by rw [(G.odd_pair ne).mp p,card_pair ne]⟩
  rintro ⟨c,h⟩
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp h
  exact ⟨a,b,ne,G.euler_from_iff.mpr ⟨c,(G.odd_pair ne).mpr eq⟩⟩

theorem even_iff_no_odd : G.EvenGraph ↔ #G.oddVertices = 0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [odd_mem,not_not,EvenGraph]

theorem euler_trail_iff : Chain.HasEulerTrail G.step ↔ G.Connected ∧ #G.oddVertices ≤ 2 := by
  constructor
  · rintro ⟨a,b,h⟩
    by_cases e : a = b
    · subst b
      obtain ⟨c,ev⟩ := G.euler_iff.mp ⟨a,h⟩
      exact ⟨c,by rw [G.even_iff_no_odd.mp ev];decide⟩
    obtain ⟨c,n⟩ := G.euler_open_iff.mp ⟨a,b,e,h⟩
    exact ⟨c,n.le⟩
  rintro ⟨c,le⟩
  have ev : Even #G.oddVertices := G.even_odd_degree_count
  by_cases z : #G.oddVertices = 0
  · exact (G.euler_iff.mpr ⟨c,G.even_iff_no_odd.mpr z⟩).hasTrail
  rw [Nat.even_iff] at ev
  obtain ⟨a,b,_,h⟩ := G.euler_open_iff.mpr ⟨c,by omega⟩
  exact ⟨a,b,h⟩

end UGraph
end Xu
