import XuGraph.Chapter03.Straight
import XuGraph.Chapter01.BlockSets
import Mathlib.Data.Finset.Max

namespace Xu.Tiling.LineGrid
open UGraph Set unitInterval
noncomputable section
open scoped Classical

abbrev Node (S : Finset ℝ) := ↥S × ↥S

variable {S : Finset ℝ}
def Next (a b : ↥S) := a < b ∧ ∀ i : ↥S, a < i → i < b → False

def Touch (p q : Node S) :=
  (Next p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Next p.2 q.2)

abbrev Link (S : Finset ℝ) := {e : Node S × Node S // Touch e.1 e.2}

def graph (s : S.Nonempty) : UGraph (Node S) (Link S) :=
  ⟨by obtain ⟨a,m⟩ := s; exact ⟨⟨a,m⟩,⟨a,m⟩⟩, fun e => s(e.val.1,e.val.2)⟩

def points (S : Finset ℝ) : Node S ↪ ℂ where
  toFun p := ⟨p.1.val,p.2.val⟩
  inj' := fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Complex.re e)) (Subtype.ext (congrArg Complex.im e))

def On (a b : ↥S) (x : ℝ) := (a = b ∧ a.val = x) ∨ (Next a b ∧ a.val < x ∧ x < b.val)

theorem on_linear {a b : ↥S} {t : I} (u : t ∈ Ioo (0 : I) 1) (h : Next a b ∨ a = b) :
    On a b ((1-t.val)*a.val + t.val*b.val) := by
  rcases h with h|rfl
  · right
    have k : a.val < b.val := h.1
    have lo : 0 < t.val := u.1
    have hi : t.val < 1 := u.2
    exact ⟨h,by nlinarith,by nlinarith⟩
  exact Or.inl ⟨rfl,by ring⟩

theorem on_point {a b v : ↥S} (h : On a b v.val) : a = b := by
  rcases h with m|⟨m,i,j⟩
  · exact m.1
  exact (m.2 v i j).elim

theorem on_unique {a b c d : ↥S} {x : ℝ} (h : On a b x) (k : On c d x) :
    a = c ∧ b = d := by
  rcases h with ⟨rfl,rfl⟩|⟨m,i,j⟩ <;> rcases k with ⟨rfl,e⟩|⟨l,u,v⟩
  · exact ⟨Subtype.ext e.symm,Subtype.ext e.symm⟩
  · exact (l.2 _ u v).elim
  · subst x
    exact (m.2 _ i j).elim
  constructor
  · by_contra ne
    rcases lt_or_gt_of_ne ne with a|a
    · exact m.2 c a (u.trans j)
    exact l.2 _ a (i.trans v)
  by_contra ne
  rcases lt_or_gt_of_ne ne with a|a
  · exact l.2 _ (u.trans j) a
  exact m.2 _ (i.trans v) a

theorem line {p q : Node S} (h : Touch p q) (t : I) (u : t ∈ Ioo (0 : I) 1) :
    let z := Path.segment (points S p) (points S q) t
    On p.1 q.1 z.re ∧ On p.2 q.2 z.im := by
  have rr (r : ℝ) (z : ℂ) : (r • z).re = r * z.re := Complex.reCLM.map_smul r z
  have ii (r : ℝ) (z : ℂ) : (r • z).im = r * z.im := Complex.imCLM.map_smul r z
  dsimp only
  rw [Path.segment_apply,AffineMap.lineMap_apply_module,Complex.add_re,Complex.add_im]
  erw [rr,rr,ii,ii]
  exact ⟨on_linear u (h.imp And.left And.left),on_linear u (h.symm.imp And.right And.right)⟩

theorem different {p q : Node S} (h : Touch p q) : p ≠ q := by
  rintro rfl
  exact h.elim (fun w => w.1.1.ne rfl) (fun w => w.2.1.ne rfl)

theorem planar (s : S.Nonempty) : (graph s).Planar := by
  refine ⟨segmentMap _ (points S) (fun e => e.val.1) (fun e => e.val.2)
    (fun _ => rfl) (fun e => different e.property) ?_ ?_⟩
  · intro e t u v eq
    have h := line e.property t u
    dsimp only at h
    rw [eq] at h
    exact different e.property (Prod.ext (on_point h.1) (on_point h.2))
  intro e f ne t u r a eq
  have h := line e.property t u
  have k := line f.property r a
  dsimp only at h k
  rw [eq] at h
  obtain ⟨l,m⟩ := on_unique h.1 k.1
  obtain ⟨b,c⟩ := on_unique h.2 k.2
  exact ne (Subtype.ext (Prod.ext (Prod.ext l b) (Prod.ext m c)))

theorem adjacent (s : S.Nonempty) {p q : Node S} (t : Touch p q) : (graph s).Adj p q :=
  ⟨⟨(p,q),t⟩,rfl⟩

theorem previous {a b : ↥S} (l : a < b) : ∃ c, a ≤ c ∧ Next c b := by
  let U := Finset.univ.filter fun x : ↥S => x < b
  have m : a ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩
  have p : U.Nonempty := ⟨a,m⟩
  refine ⟨U.max' p,Finset.le_max' _ _ m,(Finset.mem_filter.mp (U.max'_mem p)).2,?_⟩
  intro i h r
  exact h.not_ge (Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩))

theorem propagate {a b : ↥S} (P : ↥S → Prop) (h : a ≤ b)
    (k : ∀ i j, a ≤ i → Next i j → j ≤ b → (P i ↔ P j)) : P a ↔ P b := by
  let U := Finset.univ.filter fun i : ↥S => a ≤ i ∧ i ≤ b ∧ ¬(P a ↔ P i)
  by_contra f
  have m : U.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,le_rfl,f⟩⟩
  obtain ⟨l,r,t⟩ := (Finset.mem_filter.mp (U.min'_mem m)).2
  have n : a ≠ U.min' m := by intro e; exact t (iff_of_eq (congrArg P e))
  obtain ⟨u,q,v⟩ := previous (lt_of_le_of_ne l n)
  exact v.1.not_ge (U.min'_le u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,v.1.le.trans r,
    fun e => t (e.trans (k u _ q v r))⟩))

variable {s : S.Nonempty} {A : Set (Node S)} {P : Node S → Prop}

theorem horizontal (p : (graph s).StableOn A P) {a b y : ↥S}
    (k : ∀ i, (a ≤ i ∧ i ≤ b) ∨ (b ≤ i ∧ i ≤ a) → (i,y) ∈ A) : P (a,y) ↔ P (b,y) := by
  rcases le_total a b with l|l
  · exact propagate (fun i => P (i,y)) l fun i j u v w =>
      p _ (k _ (.inl ⟨u,v.1.le.trans w⟩)) _ (k _ (.inl ⟨u.trans v.1.le,w⟩))
        (adjacent s (.inl ⟨v,rfl⟩))
  exact (propagate (fun i => P (i,y)) l fun i j u v w =>
    p _ (k _ (.inr ⟨u,v.1.le.trans w⟩)) _ (k _ (.inr ⟨u.trans v.1.le,w⟩))
      (adjacent s (.inl ⟨v,rfl⟩))).symm

theorem vertical (p : (graph s).StableOn A P) {a b x : ↥S} (h : a ≤ b)
    (k : ∀ i, a ≤ i → i ≤ b → (x,i) ∈ A) : P (x,a) ↔ P (x,b) :=
  propagate (fun i => P (x,i)) h fun _ _ u v w =>
    p _ (k _ u (v.1.le.trans w)) _ (k _ (u.trans v.1.le) w) (adjacent s (.inr ⟨rfl,v⟩))

end
end Xu.Tiling.LineGrid
