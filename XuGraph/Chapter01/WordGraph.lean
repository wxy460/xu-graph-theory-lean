import XuGraph.Chapter01.EulerNetworks

namespace Xu
variable {V E W F : Type*}

structure Alphabet (A : Type*) where
  rule : A → A → Prop
  start : Nonempty A
  next : ∀ a, ∃ b, rule a b

namespace Alphabet
variable {A : Type*} (B : Alphabet A) {n : ℕ}

def Word (n : ℕ) := {f : Fin (n+1) → A // ∀ i : Fin n, B.rule (f i.castSucc) (f i.succ)}

def front (w : B.Word (n+1)) : B.Word n :=
  ⟨fun i => w.val i.castSucc,fun i => w.property i.castSucc⟩

def back (w : B.Word (n+1)) : B.Word n :=
  ⟨fun i => w.val i.succ,fun i => w.property i.succ⟩

def extend (w : B.Word n) (b : A) (h : B.rule (w.val (Fin.last n)) b) : B.Word (n+1) :=
  ⟨Fin.snoc (α := fun _ => A) w.val b,by
    intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last];exact h
    | cast i => rw [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_castSucc];exact w.property i⟩

def singleton : A ≃ B.Word 0 where
  toFun a := ⟨fun _ => a,fun i => i.elim0⟩
  invFun w := w.val 0
  left_inv _ := rfl
  right_inv w := Subtype.ext (funext fun i => congrArg w.val (Fin.eq_zero i).symm)

theorem word_nonempty (n : ℕ) : Nonempty (B.Word n) := by
  induction n with
  | zero => exact B.start.map B.singleton
  | succ n ih =>
    obtain ⟨w⟩ := ih
    obtain ⟨b,h⟩ := B.next (w.val (Fin.last n))
    exact ⟨B.extend w b h⟩

def graph (n : ℕ) : DGraph (B.Word n) (B.Word (n+1)) :=
  ⟨B.word_nonempty n,fun w => (B.front w,B.back w)⟩

theorem ends_injective (n : ℕ) : Function.Injective (B.graph n).ends := by
  intro a b eq
  obtain ⟨l,r⟩ := Prod.mk.inj (show (B.front a,B.back a) = (B.front b,B.back b) from eq)
  apply Subtype.ext
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [← Fin.succ_last]
    exact congrArg (fun w : B.Word n => w.val (Fin.last n)) r
  | cast i => exact congrArg (fun w : B.Word n => w.val i) l

theorem shift (x y : B.Word n) :
    (B.graph n).Arc x y ↔ (∀ i : Fin n, x.val i.succ = y.val i.castSucc) ∧
      B.rule (x.val (Fin.last n)) (y.val (Fin.last n)) := by
  constructor
  · rintro ⟨w,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (B.front w,B.back w) = (x,y) from e)
    exact ⟨fun _ => rfl,w.property (Fin.last n)⟩
  rintro ⟨ov,h⟩
  let w := B.extend x (y.val (Fin.last n)) h
  refine ⟨w,Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    funext i
    exact Fin.snoc_castSucc (α := fun _ => A) _ x.val i
  apply Subtype.ext
  funext i
  change Fin.snoc (α := fun _ => A) x.val (y.val (Fin.last n)) i.succ = y.val i
  cases i using Fin.lastCases with
  | last => rw [Fin.succ_last,Fin.snoc_last]
  | cast i => rw [Fin.succ_castSucc,Fin.snoc_castSucc,ov]

theorem overlap (a b : B.Word (n+1)) :
    (B.graph (n+1)).Arc a b ↔ B.back a = B.front b := by
  rw [B.shift]
  constructor
  · exact fun h => Subtype.ext (funext h.1)
  intro eq
  have h (i : Fin (n+1)) : a.val i.succ = b.val i.castSucc :=
    congrArg (fun w : B.Word n => w.val i) eq
  refine ⟨h,?_⟩
  rw [← Fin.succ_last,h]
  exact b.property (Fin.last n)

theorem line_step {D : DGraph V E} [Nonempty E] (iso : D.Isomorphic (B.graph n)) :
    D.line.Isomorphic (B.graph (n+1)) := by
  obtain ⟨p⟩ := iso
  refine (DGraph.iso_iff Subtype.val_injective (B.ends_injective _)).mpr ⟨p.edge,?_⟩
  intro a b
  rw [D.line_arc,B.overlap]
  change D.head a = D.tail b ↔ ((B.graph n).ends (p.edge a)).2 = ((B.graph n).ends (p.edge b)).1
  simp only [p.map_ends,Equiv.apply_eq_iff_eq]

theorem iterate_iso (X : StrongDigraph) (iso : X.graph.Isomorphic (B.graph 0)) (n : ℕ) :
    (X.iterate n).graph.Isomorphic (B.graph n) := by
  induction n with
  | zero => exact iso
  | succ n ih => exact B.line_step (D := (X.iterate n).graph) ih

end Alphabet
end Xu
