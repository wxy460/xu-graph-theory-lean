import XuGraph.Chapter04.TileAssembly
import XuGraph.Chapter04.Dehn

namespace Xu.Tiling
open Set
noncomputable section

def Avoids (w h : ℝ) := ∀ U : Set ℝ, U.Finite → Paved w h Uᶜ

def PerfectSize (w h : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (R : Squared I), R.width = w ∧ R.height = h ∧ R.Perfect

namespace Avoids
variable {w h a b k : ℝ}

theorem perfect (p : Avoids w h) : PerfectSize w h :=
  (p {w} (finite_singleton _)).squared (fun m => m rfl)

theorem beside (p : Avoids w h) (q : Avoids a h) : Avoids (w+a) h := by
  intro U f
  obtain ⟨S,g,d,u⟩ := (p U f).finite_support
  specialize q (U ∪ S) (f.union g)
  exact (u.beside q fun _ m v => v (Or.inr m)).mono fun x m =>
    m.elim (fun i => d i) fun i j => i (.inl j)

theorem flip (p : Avoids w h) : Avoids h w := fun U f => (p U f).flip

theorem scale (p : Avoids w h) (pos : 0 < k) : Avoids (k*w) (k*h) := by
  intro U f
  refine ((p _ (f.image (· / k))).scale pos).mono ?_
  rintro _ ⟨s,m,rfl⟩ t
  exact m ⟨_,t,mul_div_cancel_left₀ s pos.ne'⟩

theorem copies (p : Avoids w h) (m : ℕ) (t : 0 < m) : Avoids (m*w) h := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl|s
    · simpa
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih s).beside p

theorem grid (p : Avoids 1 1) (pos : 0 < k) (m n : ℕ) (u : 0 < m) (v : 0 < n) :
    Avoids (m*k) (n*k) := by
  have q : Avoids k k := by simpa using p.scale pos
  exact ((q.copies m u).flip.copies n v).flip

theorem commensurable (wp : 0 < w) (hp : 0 < h) (q : ℚ) (eq : w/h = (q : ℝ)) :
    ∃ (m n : ℕ) (k : ℝ), 0 < m ∧ 0 < n ∧ 0 < k ∧ w = m*k ∧ h = n*k := by
  have positive : (0 : ℝ) < q := eq ▸ div_pos wp hp
  have dn : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  rw [Rat.cast_def] at eq positive
  have nu := mul_pos positive dn
  rw [div_mul_cancel₀ _ dn.ne'] at nu
  have cast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    have z : 0 < q.num := by exact_mod_cast nu
    exact_mod_cast Int.toNat_of_nonneg z.le
  refine ⟨q.num.toNat,q.den,h / q.den,(Nat.cast_pos (α := ℝ)).mp (cast.symm ▸ nu),q.den_pos,
    div_pos hp dn,?_,(mul_div_cancel₀ _ dn.ne').symm⟩
  rw [cast,(div_eq_iff hp.ne').mp eq]
  ring

theorem sprague (p : Avoids 1 1) (wp : 0 < w) (hp : 0 < h) :
    PerfectSize w h ↔ ∃ q : ℚ, w/h = (q : ℝ) := by
  constructor
  · rintro ⟨_,_,R,rfl,rfl,_⟩
    exact R.dehn
  rintro ⟨q,e⟩
  obtain ⟨m,n,k,u,v,t,rfl,rfl⟩ := commensurable wp hp q e
  exact (p.grid t m n u v).perfect

end Avoids
end
end Xu.Tiling
