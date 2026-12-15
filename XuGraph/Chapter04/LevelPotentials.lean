import XuGraph.Chapter04.LevelLabels

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}
variable {t : List Arc} {z : List ℤ} {keep : Bands → Bool}
variable {q : ℕ → ℝ} {d : ℝ}

def place (z : List ℤ) (p : ℕ → ℕ) (i : ℕ) : ℝ := height z (p i)

theorem turn (l : x ≤ n) (k : y ≤ n) (u : i ≤ n) (g : Numbered A n p t)
    (z : List ℤ) :
    (balance z (p i) (edge (p x) (p y)) : ℝ) = term (place z p) i (x,y) := by
  have ix : p x = p i ↔ x = i :=
    ⟨g.inj (mem_range.mpr (Nat.lt_succ_of_le l)) (mem_range.mpr (Nat.lt_succ_of_le u)),
    congrArg p⟩
  have iy : p y = p i ↔ y = i :=
    ⟨g.inj (mem_range.mpr (Nat.lt_succ_of_le k)) (mem_range.mpr (Nat.lt_succ_of_le u)),
    congrArg p⟩
  rcases le_total (p x) (p y) with h|h
  · simp [edge,min_eq_left h,max_eq_right h,balance,difference,ix,iy,term,gap,place]
  simp only [edge,min_eq_right h,max_eq_left h,balance,difference,ix,iy,term,gap,place,
    Int.cast_sub,apply_ite (Int.cast (R := ℝ)),Int.cast_zero]
  split_ifs <;> ring

theorem transfer_sum (f : Plausible n A m) (g : Numbered A n p t) (z : List ℤ) (u : i ≤ n) :
    ((t.map (balance z (p i))).sum : ℝ) = ∑ e ∈ A, term (place z p) i e := by
  rw [← List.sum_toFinset _ g.trace.unique,renamed f g,sum_image (rename_inj f g),Int.cast_sum]
  refine sum_congr rfl ?_
  intro e h
  have a := f.ordered e h
  exact turn (a.1.le.trans a.2) a.2 u g z

theorem verified_harmonic (f : Plausible n A m) (g : Numbered A n p t)
    (v : Valid keep n t z) : Harmonic n A (place z p) := by
  intro i a h
  rw [← transfer_sum f g z h.le,v.balance _ (g.internal a h) (g.le h.le),Int.cast_zero]

def Scaled (n : ℕ) (q : ℕ → ℝ) (p : ℕ → ℕ) (z : List ℤ) (d : ℝ) :=
  0 < d ∧ ∀ x ≤ n, q x = d * place z p x

theorem recover (f : Plausible n A m) (g : Numbered A n p t) (v : Valid keep n t z)
    (h : Harmonic n A q) (l : q 0 = 0) (u : 0 < q n) :
    ∃ d, Scaled n q p z d := by
  have a : place z p 0 = 0 := by simp [place,g.first,v.low]
  have b : 0 < place z p n := by simp [place,g.last,v.high]
  let d := q n / place z p n
  have eq : q n = d * place z p n := (div_mul_cancel₀ _ b.ne').symm
  refine ⟨d,div_pos u b,fun i r => sub_eq_zero.mp ?_⟩
  exact (h.affine (verified_harmonic f g v) d).vertex f
    (by simp [l,a]) (sub_eq_zero.mpr eq) r

theorem Scaled.gap (s : Scaled n q p z d) (e : Arc) (l : e.1 < e.2) (u : e.2 ≤ n)
    (ord : StrictMonoOn q (Set.Iic n)) :
    LevelSearch.gap q e = d * lengthAt z (rename p e) ∧
      q e.1 = d * (dataAt z (rename p e)).1 := by
  have a := ord (show e.1 ≤ n by omega) u l
  rw [s.2 _ (l.le.trans u),s.2 _ u] at a
  have b : height z (p e.1) < height z (p e.2) := by
    have k := lt_of_mul_lt_mul_left a s.1.le
    unfold place at k
    exact_mod_cast k
  rw [LevelSearch.gap,s.2 _ (l.le.trans u),s.2 _ u,length_rename,top_rename,
    abs_of_pos (sub_pos.mpr b),min_eq_left b.le,Int.cast_sub,mul_sub]
  exact ⟨rfl,rfl⟩

theorem monotone_pos (s : ∀ j < n, q j < q (j+1)) : StrictMonoOn q (Set.Iic n) := by
  intro a _ b hb h
  change b ≤ n at hb
  induction b with
  | zero => omega
  | succ i ih =>
    by_cases e : a = i
    · exact e ▸ s i hb
    exact (ih (by omega) (by omega)).trans (s i hb)

theorem suitable (f : Plausible n A m) (g : Numbered A n p t) (s : Scaled n q p z d)
    (ord : StrictMonoOn q (Set.Iic n)) (dif : Set.InjOn (gap q) ↑A) : Suitable n t z := by
  constructor
  · intro x ax y by' e
    rw [mem_coe,← g.onto] at ax by'
    obtain ⟨x,a,rfl⟩ := mem_image.mp ax
    obtain ⟨y,b,rfl⟩ := mem_image.mp by'
    have l := Nat.le_of_lt_succ (mem_range.mp a)
    have u := Nat.le_of_lt_succ (mem_range.mp b)
    exact congrArg p (ord.injOn l u (by rw [s.2 _ l,s.2 _ u];simp only [place,e]))
  rw [renamed f g]
  intro e a c b k
  obtain ⟨x,h,rfl⟩ := mem_image.mp a
  obtain ⟨y,v,rfl⟩ := mem_image.mp b
  exact congrArg (rename p) (dif h v (by
    rw [(s.gap x (f.ordered _ h).1 (f.ordered _ h).2 ord).1,
      (s.gap y (f.ordered _ v).1 (f.ordered _ v).2 ord).1,k]))

end Xu.Tiling.LevelSearch.Reduced
