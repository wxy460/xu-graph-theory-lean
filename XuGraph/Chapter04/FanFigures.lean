import XuGraph.Chapter04.FanTree
import XuGraph.Chapter03.RimCheck
import Mathlib.Data.Fin.VecNotation

namespace Xu
open Finset
open scoped Sym2
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000

namespace FanData
variable {V E : Type*} {k : ℕ} (G : UGraph V E) (x : V) (Y : Finset V)
    (tip : Fin k → V) (route : Fin k → List (E × V)) [DecidableEq V]

def check : Bool :=
  decide (x ∉ Y) &&
  (List.finRange k).all fun i =>
    let l := x :: (route i).map Prod.snd
    decide (tip i ∈ Y) && Rim.walk G x (tip i) (route i) && decide l.Nodup &&
    l.all (fun z => decide (z ∉ Y ∨ z = tip i)) &&
    (List.finRange k).all (fun j => decide (i = j) ||
      l.all fun z => decide (z ∉ (route j).map Prod.snd ∨ z = x))

theorem certified (h : check G x Y tip route) :
    ∃ F : Chain.Fan G.step x Y k, F.tip = tip ∧
      ∀ i, (F.branch i).vertices = x :: (route i).map Prod.snd := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,Bool.or_eq_true] at h
  choose p _ r using fun i => Rim.walk_sound G x (tip i) (route i) (h.2 i).1.1.1.2
  refine ⟨⟨h.1,tip,fun i => (h.2 i).1.1.1.1,p,?_,?_,?_⟩,rfl,r⟩
  · intro i
    rw [Chain.Simple,r]
    exact (h.2 i).1.1.2
  · intro i z m v
    rw [r] at m
    exact ((h.2 i).1.2 z m).resolve_left (not_not.mpr v)
  intro i j n z a b
  rw [r] at a b
  rcases List.mem_cons.mp b with t|t
  · exact t
  exact (((h.2 i).2 j).resolve_left n z a).resolve_left (not_not.mpr t)

theorem ring (l : List (E × V)) (h : Rim.walk G x x l) (t : 3 ≤ l.length)
    (d : (l.map Prod.snd).Nodup) :
    ∃ p : G.Walk x x, p.IsCycle ∧ p.vertices = x :: l.map Prod.snd ∧ p.length = l.length := by
  obtain ⟨p,e,v⟩ := Rim.walk_sound _ _ _ _ h
  have b : p.length = l.length := by rw [Chain.length,e,List.length_map]
  exact ⟨p,p.reduced_cycle (ends := G.ends) (fun _ _ _ i => i)
    (by rw [v,List.tail_cons];exact d) (by omega) (by omega),v,b⟩

end FanData

namespace Figure413

def G : UGraph (Fin 14) (Fin 13) := ⟨inferInstance,
  ![s(0,5),s(5,6),s(6,7),s(7,1),s(0,8),s(8,2),s(0,9),s(9,10),s(10,3),s(0,11),s(11,12),s(12,13),s(13,4)]⟩

def Y : Finset (Fin 14) := {1,2,3,4}
def tip : Fin 4 → Fin 14 := ![1,2,3,4]
def route : Fin 4 → List (Fin 13 × Fin 14) :=
  ![[(0,5),(1,6),(2,7),(3,1)],[(4,8),(5,2)],[(6,9),(7,10),(8,3)],[(9,11),(10,12),(11,13),(12,4)]]

def arms := List.ofFn (fun i => 0 :: (route i).map (fun t => t.2.val))

theorem fan : ∃ F : Chain.Fan G.step 0 Y 4, F.tip = tip ∧
    ∀ i, (F.branch i).vertices = 0 :: (route i).map Prod.snd :=
  FanData.certified G 0 Y tip route (by decide +kernel)

theorem lengths : arms.map (·.length - 1) = [4,2,3,4] := by decide +kernel

theorem highlighted : ∃ p : G.Walk 2 3, p.Simple ∧ p.length = 5 ∧
    p.vertices = [2,8,0,9,10,3] := by
  obtain ⟨p,h,m⟩ := Rim.walk_sound G 2 3 [(5,8),(4,0),(6,9),(7,10),(8,3)] (by decide +kernel)
  exact ⟨p,by rw [Chain.Simple,m];decide,by rw [Chain.length,h];rfl,m⟩

end Figure413

namespace Figure414

def G : UGraph (Fin 12) (Fin 17) := ⟨inferInstance,
  ![s(1,2),s(2,3),s(3,4),s(4,5),s(5,6),s(6,1),s(0,7),s(7,1),s(0,2),s(0,8),s(8,3),s(0,9),s(9,4),s(0,5),s(0,10),s(10,11),s(11,6)]⟩

def Y : Finset (Fin 12) := {1,2,3,4,5,6}
def tip : Fin 6 → Fin 12 := ![1,2,3,4,5,6]
def route : Fin 6 → List (Fin 17 × Fin 12) :=
  ![[(6,7),(7,1)],[(8,2)],[(9,8),(10,3)],[(11,9),(12,4)],[(13,5)],[(14,10),(15,11),(16,6)]]

def arms := List.ofFn (fun i => 0 :: (route i).map (fun t => t.2.val))

theorem fan : ∃ F : Chain.Fan G.step 0 Y 6, F.tip = tip ∧
    ∀ i, (F.branch i).vertices = 0 :: (route i).map Prod.snd :=
  FanData.certified G 0 Y tip route (by decide +kernel)

def perimeter : List (Fin 17 × Fin 12) := [(0,2),(1,3),(2,4),(3,5),(4,6),(5,1)]
def replacement : Fin 6 → List (Fin 17 × Fin 12) :=
  ![[(7,7),(6,0),(8,2),(1,3),(2,4),(3,5),(4,6),(5,1)],
    [(8,0),(9,8),(10,3),(2,4),(3,5),(4,6),(5,1),(0,2)],
    [(10,8),(9,0),(11,9),(12,4),(3,5),(4,6),(5,1),(0,2),(1,3)],
    [(12,9),(11,0),(13,5),(4,6),(5,1),(0,2),(1,3),(2,4)],
    [(13,0),(14,10),(15,11),(16,6),(5,1),(0,2),(1,3),(2,4),(3,5)],
    [(16,11),(15,10),(14,0),(6,7),(7,1),(0,2),(1,3),(2,4),(3,5),(4,6)]]

def cycles := List.ofFn (fun i => (tip i).val :: (replacement i).map (fun t => t.2.val))

theorem initial : ∃ p : G.Walk 1 1, p.IsCycle ∧ p.vertices = [1,2,3,4,5,6,1] ∧ p.length = 6 :=
  FanData.ring G 1 perimeter (by decide) (by decide) (by decide)

theorem longer (i : Fin 6) : ∃ p : G.Walk (tip i) (tip i),
    p.IsCycle ∧ p.vertices = tip i :: (replacement i).map Prod.snd ∧
    6 < p.length ∧ 0 ∈ p.vertices ∧ ∀ y ∈ Y, y ∈ p.vertices := by
  have a : ∀ j, Rim.walk G (tip j) (tip j) (replacement j) ∧
      6 < (replacement j).length ∧ ((replacement j).map Prod.snd).Nodup ∧
      0 ∈ (replacement j).map Prod.snd ∧ ∀ y ∈ Y, y ∈ (replacement j).map Prod.snd := by decide +kernel
  obtain ⟨c,b,d,z,w⟩ := a i
  obtain ⟨p,e,v,l⟩ := FanData.ring G _ _ c (by omega) d
  exact ⟨p,e,v,by omega,by rw [v];exact List.mem_cons_of_mem _ z,
    fun y t => by rw [v];exact List.mem_cons_of_mem _ (w _ t)⟩

theorem lengths : cycles.map (·.length - 1) = [8,8,9,8,9,10] := by decide +kernel

end Figure414

end Xu
