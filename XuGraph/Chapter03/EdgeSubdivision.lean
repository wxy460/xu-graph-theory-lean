import XuGraph.Chapter03.OrientedDrawing

namespace Xu.UGraph
open Set unitInterval
noncomputable section
variable {V E : Type*} (G : UGraph V E) (S : Set E)

abbrev Pieces {E : Type*} (S : Set E) := ↥(Sᶜ : Set E) ⊕ (↥S × Bool)

def startAt (e : E) : V := (G.ends e).out.1
def finishAt (e : E) : V := (G.ends e).out.2

theorem at_pair (e : E) : s(G.startAt e,G.finishAt e) = G.ends e := (G.ends e).out_eq

def partStart : Pieces S → V ⊕ ↥S
  | .inl e => .inl (G.startAt e.val)
  | .inr (e,false) => .inl (G.startAt e.val)
  | .inr (e,true) => .inr e

def partFinish : Pieces S → V ⊕ ↥S
  | .inl e => .inl (G.finishAt e.val)
  | .inr (e,false) => .inr e
  | .inr (e,true) => .inl (G.finishAt e.val)

def subdivide : UGraph (V ⊕ ↥S) (Pieces S) :=
  ⟨G.vertices.map Sum.inl,fun i => s(G.partStart S i,G.partFinish S i)⟩

def splitEdge (e : E) := G.subdivide {e}

theorem divided_loopless (h : ∀ e, G.Loop e → e ∈ S) :
    ∀ e, ¬(G.subdivide S).Loop e := by
  intro i n
  change s(G.partStart S i,G.partFinish S i).IsDiag at n
  have a := Sym2.mk_isDiag_iff.mp n
  rcases i with e|⟨e,_|_⟩
  · apply e.property
    apply h e
    rw [Loop,← G.at_pair,Sym2.mk_isDiag_iff]
    exact Sum.inl.inj a
  · exact Sum.inl_ne_inr a
  exact Sum.inr_ne_inl a

namespace Pieces
variable {S}

def original : Pieces S → E
  | .inl e => e.val
  | .inr (e,_) => e.val

def mid : I := ⟨1/2,by constructor <;> norm_num⟩

theorem mid_inside : mid ∈ Ioo (0 : I) 1 := by
  change (0 : ℝ) < 1/2 ∧ (1 : ℝ)/2 < 1
  norm_num

def left : Pieces S → I
  | .inr (_,true) => mid
  | _ => 0

def right : Pieces S → I
  | .inr (_,false) => mid
  | _ => 1

def param (i : Pieces S) := Icc.convexCombo (left i) (right i)

theorem param_whole (e : ↥(Sᶜ : Set E)) (t : I) : param (.inl e : Pieces S) t = t := by
  apply Subtype.ext
  rw [param,Icc.coe_convexCombo]
  simp [left,right]

theorem param_front (e : ↥S) (t : I) :
    (param (.inr (e,false) : Pieces S) t : ℝ) = t.val/2 := by
  rw [param,Icc.coe_convexCombo]
  simp [left,right,mid];ring

theorem param_back (e : ↥S) (t : I) :
    (param (.inr (e,true) : Pieces S) t : ℝ) = (1+t.val)/2 := by
  rw [param,Icc.coe_convexCombo]
  simp [left,right,mid];ring

theorem param_inside (i : Pieces S) {t : I} (h : t ∈ Ioo (0 : I) 1) :
    param i t ∈ Ioo (0 : I) 1 := by
  change 0 < t.val ∧ t.val < 1 at h
  change 0 < (param i t).val ∧ (param i t).val < 1
  rcases i with e|⟨e,_|_⟩
  · rwa [param_whole]
  · rw [param_front];constructor <;> linarith
  rw [param_back];constructor <;> linarith

theorem misses_mid (i : Pieces S) {t : I} (h : t ∈ Ioo (0 : I) 1) (s : original i ∈ S) :
    param i t ≠ mid := by
  intro eq
  change 0 < t.val ∧ t.val < 1 at h
  have a : (param i t).val = 1/2 := congrArg Subtype.val eq
  rcases i with e|⟨e,_|_⟩
  · exact e.property s
  · rw [param_front] at a;linarith
  rw [param_back] at a;linarith

theorem param_unique {i j : Pieces S} {t u : I} (h : t ∈ Ioo (0 : I) 1)
    (e : original i = original j) (k : param i t = param j u) : i = j ∧ t = u := by
  change 0 < t.val ∧ t.val < 1 at h
  have b := u.property
  have a := congrArg Subtype.val k
  rcases i with x|⟨x,p⟩ <;> rcases j with y|⟨y,q⟩
  · obtain rfl := Subtype.ext (show x.val = y.val from e)
    rw [param_whole,param_whole] at k
    exact ⟨rfl,k⟩
  · exact (x.property ((show x.val = y.val from e).symm ▸ y.property)).elim
  · exact (y.property ((show x.val = y.val from e) ▸ x.property)).elim
  obtain rfl := Subtype.ext (show x.val = y.val from e)
  cases p <;> cases q <;> simp only [param_front,param_back] at a
  · exact ⟨rfl,Subtype.ext (by linarith)⟩
  · linarith [b.1]
  · linarith [b.2]
  exact ⟨rfl,Subtype.ext (by linarith)⟩

end Pieces
end
end Xu.UGraph
