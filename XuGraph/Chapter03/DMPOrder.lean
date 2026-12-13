import XuGraph.Chapter03.DMPTrace
import Mathlib.Data.List.Rotate

namespace Xu.DMP
open List
variable {r s l h : Route} {a b c d x y : ℕ}

def triple (a b c : ℕ) := a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b

def around (r : Route) (a b c : ℕ) := triple (r.idxOf a) (r.idxOf b) (r.idxOf c)

def cross (r : Route) (a b c d : ℕ) :=
  (around r a c b ∧ around r b d a) ∨ (around r a d b ∧ around r b c a)

theorem around.rotate (u : r ~r s) (n : r.Nodup) (i : a ∈ r) (j : b ∈ r) (k : c ∈ r) :
    around r a b c ↔ around s a b c := by
  obtain ⟨m,t,rfl⟩ := List.isRotated_iff_mod.mp u
  let p := r.take m
  let q := r.drop m
  have e : p ++ q = r := List.take_append_drop m _
  have bnd (x : ℕ) (h : x ∈ r) :
      ((r.idxOf x < p.length ∧ (r.rotate m).idxOf x = q.length + r.idxOf x) ∨
       (p.length ≤ r.idxOf x ∧ (r.rotate m).idxOf x + p.length = r.idxOf x)) ∧
       r.idxOf x < p.length + q.length := by
    have g : r.rotate m = q ++ p := List.rotate_eq_drop_append_take t
    rw [g,← e]
    rw [← e] at h n
    refine ⟨?_,by rw [← List.length_append];exact List.idxOf_lt_length_iff.mpr h⟩
    rcases List.mem_append.mp h with f|f
    · have w := (List.nodup_append.mp n).2.2 _ f
      rw [List.idxOf_append_of_mem f,List.idxOf_append_of_notMem (show x ∉ q from fun j => w _ j rfl)]
      exact .inl ⟨List.idxOf_lt_length_iff.mpr f,rfl⟩
    have w := (List.nodup_append.mp n).2.2
    rw [List.idxOf_append_of_notMem (show x ∉ p from fun j => w _ j _ f rfl),
      List.idxOf_append_of_mem f]
    exact .inr ⟨by omega,by omega⟩
  have fa := bnd _ i
  have fb := bnd _ j
  have fc := bnd _ k
  unfold around triple
  omega

theorem reverse_index (n : r.Nodup) (m : a ∈ r) :
    r.idxOf a + r.reverse.idxOf a + 1 = r.length := by
  induction r with
  | nil => contradiction
  | cons x l ih =>
    rw [List.reverse_cons,List.length_cons]
    obtain ⟨p,q⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp m with rfl|k
    · rw [List.idxOf_cons_self,List.idxOf_append_of_notMem (mt List.mem_reverse.mp p),
        List.length_reverse,List.idxOf_cons_self];omega
    rw [List.idxOf_cons_ne l (fun e : x = a => p (e.symm ▸ k)),List.idxOf_append_of_mem (List.mem_reverse.mpr k)]
    have := ih q k
    omega

theorem around.reverse (n : r.Nodup) (i : a ∈ r) (j : b ∈ r) (k : c ∈ r) :
    around r.reverse a b c ↔ around r c b a := by
  have := reverse_index n i
  have h := reverse_index n j
  have l := reverse_index n k
  unfold around triple
  omega

theorem cross.swap : cross r a b c d ↔ cross r c d a b := by
  unfold cross around triple
  omega

theorem cross.left : cross r a b c d ↔ cross r b a c d := by
  unfold cross
  tauto

theorem cross.right : cross r a b c d ↔ cross r a b d c := or_comm

theorem cross.distinct (g : cross r a b c d) :
    a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  unfold cross around triple at g
  exact ⟨by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega,
    by rintro rfl;omega,by rintro rfl;omega,by rintro rfl;omega⟩

theorem cross.rotate (u : r ~r s) (n : r.Nodup) (i : a ∈ r) (j : b ∈ r) (k : c ∈ r) (m : d ∈ r) :
    cross r a b c d ↔ cross s a b c d := by
  unfold cross
  rw [around.rotate u n i k j,around.rotate u n j m i,around.rotate u n i m j,
    around.rotate u n j k i]

theorem cross.reverse (n : r.Nodup) (i : a ∈ r) (j : b ∈ r) (k : c ∈ r) (m : d ∈ r) :
    cross r.reverse a b c d ↔ cross r a b c d := by
  unfold cross
  rw [around.reverse n i k j,around.reverse n j m i,around.reverse n i m j,around.reverse n j k i]
  tauto

theorem cross.append (s : Route) (i : a ∈ r) (j : b ∈ r) (k : c ∈ r) (m : d ∈ r) :
    cross (r ++ s) a b c d ↔ cross r a b c d := by
  simp only [cross,around,List.idxOf_append_of_mem i,List.idxOf_append_of_mem j,
    List.idxOf_append_of_mem k,List.idxOf_append_of_mem m]

def arc (a : ℕ) (l : Route) (b : ℕ) := a :: (l ++ [b])
def round (a : ℕ) (l : Route) (b : ℕ) (h : Route) := (a :: l) ++ (b :: h)

@[simp] theorem in_arc : x ∈ arc a l b ↔ x = a ∨ x ∈ l ∨ x = b := by simp [arc]
@[simp] theorem in_round : x ∈ round a l b h ↔ (x = a ∨ x ∈ l) ∨ x = b ∨ x ∈ h := by simp [round,or_assoc]
theorem arc_append : arc a l b ++ h = round a l b h := by simp [arc,round]
theorem round.rotate : round a l b h ~r round b h a l := List.isRotated_append
theorem arc.rev : (arc a l b).reverse = arc b l.reverse a := by simp [arc]

theorem round.ab (n : (round a l b h).Nodup) : a ≠ b := by
  intro e
  exact (List.nodup_append.mp n).2.2 a List.mem_cons_self _ List.mem_cons_self e

theorem round.in_left (n : (round a l b h).Nodup) (k : x ∈ l) :
    around (round a l b h) a x b := by
  obtain ⟨u,_,d⟩ := List.nodup_append.mp n
  have p : b ∉ a :: l := fun m => d _ m _ List.mem_cons_self rfl
  have z := List.idxOf_lt_length_iff.mpr k
  have v := (List.nodup_cons.mp u).1
  unfold around triple round
  rw [List.idxOf_append_of_mem (List.mem_cons_self (a := a) (l := l)),
    List.idxOf_append_of_mem (List.mem_cons_of_mem a k),List.idxOf_append_of_notMem p,
    List.idxOf_cons_self,List.idxOf_cons_ne _ (fun e : a = x => v (e.symm ▸ k)),
    List.idxOf_cons_self,List.length_cons]
  omega

theorem round.in_right (n : (round a l b h).Nodup) (k : x ∈ h) :
    around (round a l b h) b x a := by
  have u := round.rotate (a := a) (l := l) (b := b) (h := h)
  apply (around.rotate u n (by simp) (by simp [k]) (by simp)).mpr
  exact round.in_left (u.nodup_iff.mp n) k

theorem round.alternate (n : (round a l b h).Nodup) (i : x ∈ l) (j : y ∈ h) :
    cross (round a l b h) a b x y :=
  .inl ⟨round.in_left n i,round.in_right n j⟩

theorem round.not_cross (n : (round a l b h).Nodup)
    (i : x ∈ arc a l b) (j : y ∈ arc a l b)
    (k : c ∈ arc b h a) (t : d ∈ arc b h a) :
    ¬cross (round a l b h) x y c d := by
  let f := round a l b h
  have z : f.idxOf a = 0 := by simp [f,round]
  have lo (v : ℕ) (u : v ∈ arc a l b) : f.idxOf v ≤ f.idxOf b := by
    rcases in_arc.mp u with rfl|q|rfl
    · omega
    · have w : triple (f.idxOf a) (f.idxOf v) (f.idxOf b) := round.in_left n q
      unfold triple at w;omega
    exact le_rfl
  have hi (v : ℕ) (u : v ∈ arc b h a) : f.idxOf v = 0 ∨ f.idxOf b ≤ f.idxOf v := by
    rcases in_arc.mp u with rfl|q|rfl
    · exact .inr le_rfl
    · have w : triple (f.idxOf b) (f.idxOf v) (f.idxOf a) := round.in_right n q
      unfold triple at w;omega
    exact .inl z
  have hx := lo _ i
  have hy := lo _ j
  have hc := hi _ k
  have hd := hi _ t
  change ¬cross f x y c d
  unfold cross around triple
  omega

def nodes (r : Route) : Set ℕ := {v | v ∈ r}

@[simp] theorem mem_nodes : x ∈ nodes r ↔ x ∈ r := Iff.rfl

theorem index_ne (i : a ∈ nodes r) (j : b ∈ nodes r) (e : a ≠ b) :
    r.idxOf a ≠ r.idxOf b := by
  have x := List.idxOf_lt_length_iff.mpr (show a ∈ r from i)
  have y := List.idxOf_lt_length_iff.mpr (show b ∈ r from j)
  intro h
  apply e
  rw [← List.getElem_idxOf x,← List.getElem_idxOf y]
  simp only [h]

theorem alternatives (i : a ∈ nodes r) (j : b ∈ nodes r) (k : c ∈ nodes r) (m : d ∈ nodes r)
    (h : a ≠ b) (u : c ≠ d) (p : a ≠ c) (q : a ≠ d) (v : b ≠ c) (w : b ≠ d) :
    cross r a b c d ∨ cross r a c b d ∨ cross r a d b c := by
  have h1 := index_ne i j h
  have h2 := index_ne k m u
  have h3 := index_ne i k p
  have h4 := index_ne i m q
  have h5 := index_ne j k v
  have h6 := index_ne j m w
  unfold cross around triple
  grind only

theorem cross.replace (u : cross r a b c d) (s : ¬cross r a b d x)
    (i : a ∈ nodes r) (j : b ∈ nodes r) (k : x ∈ nodes r) (p : a ≠ x) (q : b ≠ x) :
    cross r a b c x := by
  have h := index_ne i k p
  have t := index_ne j k q
  have sides : around r a x b ∨ around r b x a := by
    have o := index_ne i j u.distinct.1
    unfold around triple
    omega
  unfold cross at *
  tauto

theorem cross.sides (n : (round a l b h).Nodup) (k : x ∈ round a l b h)
    (m : y ∈ round a l b h) (g : cross (round a l b h) a b x y) :
    x ∈ l ∧ y ∈ h ∨ x ∈ h ∧ y ∈ l := by
  obtain ⟨_,_,e,f,r,t⟩ := g.distinct
  have u := in_round.mp k
  have v := in_round.mp m
  have al := round.not_cross (c := x) (d := y) (x := a) (y := b) n (by simp) (by simp)
  have bl (i : x ∈ l) (j : y ∈ l) := round.not_cross (x := x) (y := y) (c := a) (d := b)
    n (by simp [i]) (by simp [j]) (by simp) (by simp) (cross.swap.mp g)
  have br (i : x ∈ h) (j : y ∈ h) := al (by simp [i]) (by simp [j]) g
  grind

end Xu.DMP
