import XuGraph.Chapter02.ScanTree

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [AddCommMonoid W] [LinearOrder W]
  (D : DGraph V E) (w : E → W) (A : V → V → Option E) (vs : List V)

def scanRound (t : DistanceScan V E W) :=
  let select := t.pending.length + (t.pending.filterMap Prod.snd).length + 3
  match scanChoice t with
  | none => select
  | some p =>
    let rest := t.pending.filter fun (c : V × Option (E × W)) => c.1 != D.head p.1
    select + t.pending.length + (rest.map fun c =>
      3 + (scanCells w A (D.head p.1) p.2 c).length).sum

def scanWork (r : V) (rounds : ℕ) :=
  2*vs.length + 2 + ∑ k ∈ range rounds, D.scanRound w A (D.scanRun w A vs r k)

theorem pending_length (r : V) (k : ℕ) :
    (D.scanRun w A vs r k).pending.length ≤ vs.length := by
  induction k with
  | zero =>
    simp only [scanRun,initialScan,List.length_map]
    exact List.length_filter_le _ _
  | succ k ih =>
    rw [scanRun]
    cases scanChoice (D.scanRun w A vs r k) with
    | none => exact ih
    | some p =>
      simp only [scanAdd,List.length_map]
      exact (List.length_filter_le _ _).trans ih

theorem round_bound (t : DistanceScan V E W) :
    D.scanRound w A t ≤ 8*t.pending.length + 3 := by
  have a := List.length_filterMap_le Prod.snd t.pending
  unfold scanRound
  dsimp only
  cases scanChoice t with
  | none =>
    change t.pending.length + (t.pending.filterMap Prod.snd).length + 3 ≤ _
    omega
  | some p =>
    let rest := t.pending.filter fun (c : V × Option (E × W)) => c.1 != D.head p.1
    let cost := fun c => 3 + (scanCells w A (D.head p.1) p.2 c).length
    have h : rest.length ≤ t.pending.length := List.length_filter_le _ _
    have k := (rest.map cost).sum_le_card_nsmul 5 (by
      intro z hz
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
      unfold cost scanCells
      rw [List.length_append]
      have b := @Option.length_toList_le _ c.2
      have d := @Option.length_toList_le _ (scanRow w A (D.head p.1) p.2 c.1)
      omega)
    rw [List.length_map,smul_eq_mul] at k
    change _ + (rest.map cost).sum ≤ _
    omega

theorem scan_quadratic (r : V) (n : ℕ) (positive : 0 < n) (len : vs.length = n) :
    D.scanWork w A vs r (n-1) ≤ 15*n^2 := by
  have h := sum_le_card_nsmul (range (n-1))
    (fun k => D.scanRound w A (D.scanRun w A vs r k)) (8*n + 3) (fun k _ => by
      apply (D.round_bound w A _).trans
      have := D.pending_length w A vs r k
      omega)
  rw [card_range,smul_eq_mul] at h
  unfold scanWork
  rw [len]
  have l := h.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 1))
  nlinarith

theorem all_pairs_cubic [Fintype V] (len : vs.length = D.order) :
    (∑ r, D.scanWork w A vs r (D.order-1)) + D.order^2 ≤ 16*D.order^3 ∧
    16*D.order^3 ≤ 16*D.order^5 := by
  haveI := D.vertices
  have pos : 0 < D.order := Fintype.card_pos
  have h := sum_le_card_nsmul univ (fun r => D.scanWork w A vs r (D.order-1))
    (15*D.order^2) (fun r _ => D.scan_quadratic w A vs r D.order pos len)
  rw [card_univ,smul_eq_mul] at h
  change _ ≤ D.order * (15*D.order^2) at h
  constructor
  · have := Nat.pow_le_pow_right pos (by decide : 2 ≤ 3)
    nlinarith
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))

end Xu.DGraph
