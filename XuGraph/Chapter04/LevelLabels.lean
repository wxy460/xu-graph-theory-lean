import XuGraph.Chapter04.LevelReduction

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

def rename (p : ℕ → ℕ) (e : Arc) := edge (p e.1) (p e.2)

variable {t : List Arc}

theorem edge_eq {x y u v : ℕ} : edge x y = edge u v ↔
    x = u ∧ y = v ∨ x = v ∧ y = u := by
  simp only [edge,Prod.mk.injEq]
  omega

theorem rename_inj (f : Plausible n A m) (g : Numbered A n p t) :
    Set.InjOn (rename p) ↑A := by
  intro e h b u eq
  have v := f.ordered e h
  have w := f.ordered b u
  have inj {x y} (e : x ≤ n) (l : y ≤ n) (s : p x = p y) : x = y :=
    g.inj (mem_range.mpr (Nat.lt_succ_of_le e)) (mem_range.mpr (Nat.lt_succ_of_le l)) s
  rcases edge_eq.mp eq with ⟨q,r⟩|⟨q,r⟩
  · exact Prod.ext (inj (by omega) (by omega) q) (inj (by omega) (by omega) r)
  have := inj (by omega) (by omega) q
  have := inj (by omega) (by omega) r
  omega

theorem renamed (f : Plausible n A m) (g : Numbered A n p t) :
    t.toFinset = A.image (rename p) := by
  ext e
  rw [List.mem_toFinset,g.trace.covers]
  constructor
  · rintro ⟨x,_,y,_,a,rfl⟩
    refine mem_image.mpr ⟨edge x y,a,?_⟩
    unfold rename
    rcases le_total x y with l|l
    · simp only [edge,min_eq_left l,max_eq_right l]
    rw [edge_symm x y]
    change edge (p (min y x)) (p (max y x)) = _
    rw [min_eq_left l,max_eq_right l,edge_symm]
  intro w
  obtain ⟨e,k,rfl⟩ := mem_image.mp w
  have l := f.ordered e k
  refine ⟨e.1,mem_range.mpr (by omega),e.2,mem_range.mpr (by omega),?_,rfl⟩
  simpa only [edge,min_eq_left l.1.le,max_eq_right l.1.le,Prod.mk.eta] using k

theorem labels_length (f : Profile A m n 2) (g : Numbered A n p t) : t.length = m := by
  rw [← List.toFinset_card_of_nodup g.trace.unique,renamed f.toPlausible g,
    card_image_of_injOn (rename_inj f.toPlausible g),f.card]

theorem labels_bounded (f : Plausible n A m) (g : Numbered A n p t)
    (e : Arc) (h : e ∈ t) : e.1 ≤ n ∧ e.2 ≤ n := by
  rw [← List.mem_toFinset,renamed f g] at h
  obtain ⟨e,k,rfl⟩ := mem_image.mp h
  have a := f.ordered e k
  have u := g.le a.2
  have v := g.le (a.1.le.trans a.2)
  simp only [rename,edge]
  omega

def lengthAt (z : List ℤ) (e : Arc) : ℤ := |difference z e|

def dataAt (z : List ℤ) (e : Arc) :=
  (min (height z e.1) (height z e.2),lengthAt z e)

def record (t : List Arc) (z : List ℤ) : Bands :=
  ⟨(t.map (balance z 0)).sum,height z 1,t.map (dataAt z)⟩

def Suitable (n : ℕ) (t : List Arc) (z : List ℤ) :=
  Set.InjOn (height z) ↑(range (n+1)) ∧ Set.InjOn (lengthAt z) ↑t.toFinset

structure Valid (keep : Bands → Bool) (n : ℕ) (t : List Arc) (z : List ℤ) : Prop where
  low : height z 0 = 0
  high : 0 < height z 1
  balance : ∀ i, 2 ≤ i → i ≤ n → (t.map (LevelSearch.balance z i)).sum = 0
  keep_if : Suitable n t z → keep (record t z)

def Enough (keep : Bands → Bool) (m n : ℕ) :=
  ∀ t ∈ graphs m n, t.length = m → (∀ e ∈ t, e.1 ≤ n ∧ e.2 ≤ n) →
    ∃ z, Valid keep n t z

theorem length_rename (z : List ℤ) (p : ℕ → ℕ) (e : Arc) :
    lengthAt z (rename p e) = |height z (p e.2) - height z (p e.1)| := by
  unfold lengthAt difference rename
  rcases le_total (p e.1) (p e.2) with l|l
  · simp only [edge,min_eq_left l,max_eq_right l]
  simp only [edge,min_eq_right l,max_eq_left l,abs_sub_comm (height z (p e.1))]

theorem top_rename (z : List ℤ) (p : ℕ → ℕ) (e : Arc) :
    (dataAt z (rename p e)).1 = min (height z (p e.1)) (height z (p e.2)) := by
  unfold dataAt rename
  rcases le_total (p e.1) (p e.2) with l|l
  · simp only [edge,min_eq_left l,max_eq_right l]
  simp only [edge,min_eq_right l,max_eq_left l,min_comm (height z (p e.2))]

end Xu.Tiling.LevelSearch.Reduced
