import XuGraph.Chapter03.DMPCounts

namespace Xu.DMP
open Complexity

theorem split_total {α : Type*} (test : List α → Bool) (bs : List (List α)) :
    (bs.filter test).flatten.length + (bs.filter (fun b => !test b)).flatten.length =
      bs.flatten.length := by
  induction bs with
  | nil => rfl
  | cons b t ih =>
    simp only [List.length_flatten] at ih
    cases h : test b <;> simp [h] <;> omega

theorem gathered_edges {α : Type*} (join : α → α → Bool) (es : List α) :
    (gather join es).flatten.length = es.length ∧ (gather join es).length ≤ es.length := by
  induction es with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons e t ih =>
    rw [gather]
    let hit := fun b : List α => b.any (join e)
    have k := split_total hit (gather join t)
    have j := List.length_filter_le (fun b => !hit b) (gather join t)
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    unfold hit at k j
    omega

theorem branch_size (s : Stage) : s.branches.length ≤ s.left.length ∧
    (s.branches.map Branch.edges).flatten.length = s.left.length := by
  have h := gathered_edges (shared s.faces.flatten.eraseDups) s.left
  simpa [Stage.branches,Function.comp_def] using And.intro h.2 h.1

def searchSlots (m : ℕ) := 2*m*m*(m+1)
def groupSlots (m l : ℕ) := 2*m*m*(2*l+4)
def contactSlots (m l f : ℕ) := (l+1)^2 + 2*m*(2*m+l+1) + 2*m*(l+f)
def checkSlots (m l f : ℕ) := 4*(m+1)*(m+l+f+1) + 2*(l+m+1)

def Stage.slots (s : Stage) :=
  let m := s.left.length
  let l := s.faces.flatten.length
  let f := s.faces.length
  3 * (groupSlots m l + contactSlots m l f) + searchSlots m + checkSlots m l f

def Stage.budget (s : Stage) : ℕ → ℕ
  | 0 => s.slots
  | k+1 =>
    s.slots + match s.next with
      | none => 0
      | some (p,i) => (s.insert p i).budget k

def setup (m : ℕ) := searchSlots m + 4*(m+1)^2
def work (g : List Edge) :=
  setup g.length + (((initial g).bind (start g)).map (fun s => s.budget g.length)).getD 0

theorem slot_bound {s : Stage} {d : ℕ} (h : s.volume + s.faces.length + 1 ≤ d) :
    s.slots ≤ 80*d^3 := by
  let m := s.left.length
  let f := s.faces.length
  let l := s.faces.flatten.length
  change l + 2*m + f + 1 ≤ d at h
  have m1 : m ≤ d := by omega
  have p : 1 ≤ d := by omega
  have t : 0 < d := by omega
  have u : groupSlots m l ≤ 8*d^3 := by
    calc
      _ ≤ 2*d*d*(4*d) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ m1) m1) (by omega)
      _ = _ := by ring
  have v : searchSlots m ≤ 2*d^3 := by
    calc
      _ ≤ 2*d*d*d := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ m1) m1) (by omega)
      _ = _ := by ring
  have a : contactSlots m l f ≤ 5*d^2 := by
    calc
      _ ≤ d^2 + d*d + d*d := by unfold contactSlots;gcongr <;> omega
      _ ≤ _ := by nlinarith
  have b : checkSlots m l f ≤ 6*d^2 := by
    calc
      _ ≤ 4*d*d + 2*d := by unfold checkSlots;gcongr <;> omega
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_left d p]
  have r : d^2 ≤ d^3 := Nat.pow_le_pow_right t (by decide)
  change 3*(groupSlots m l + contactSlots m l f) + searchSlots m + checkSlots m l f ≤ _
  omega

theorem budget_bound (s : Stage) (k d : ℕ) (h : s.volume + s.faces.length + k + 1 ≤ d) :
    s.budget k ≤ (k+1)*(80*d^3) := by
  induction k generalizing s with
  | zero => simpa [Stage.budget] using slot_bound (s := s) (d := d) (by omega)
  | succ k ih =>
    have w := slot_bound (s := s) (d := d) (by omega)
    rw [Stage.budget,Nat.succ_mul,add_comm ((k+1) * _)]
    apply Nat.add_le_add w
    cases e : s.next with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨p,i⟩ := v
      have j := next_permitted e
      have n := volume_le j
      have t : (s.insert p i).faces.length = s.faces.length + 1 := by
        simpa using faces_after (s := s) (t := s.insert p i) (q := [(p,i)])
          (by simp [Stage.run,j])
      exact ih _ (by omega)

theorem work_bound (g : List Edge) : work g ≤ 2166*(g.length+1)^4 := by
  let n := g.length
  have first : setup n ≤ 6*(n+1)^4 := by
    have s : searchSlots n ≤ 2*(n+1)*(n+1)*(n+1) := by unfold searchSlots;gcongr <;> omega
    unfold setup
    nlinarith
  have second : (((initial g).bind (start g)).map (fun s => s.budget n)).getD 0 ≤
      2160*(n+1)^4 := by
    cases e : (initial g).bind (start g) with
    | none => exact Nat.zero_le _
    | some s =>
      obtain ⟨r,_,a⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨m,l⟩ := initial_volume a
      refine (budget_bound s n (3*(n+1)) (by unfold n;omega)).trans ?_
      exact le_of_eq (by ring)
  unfold work
  unfold n at first second
  omega

theorem polynomial : PolynomialAlgorithm work (fun g => (support g).length) List.length := by
  refine ⟨2166,4,fun g => (work_bound g).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)

end Xu.DMP
