import XuGraph.Chapter05.BergePath
import XuGraph.Chapter05.Konig

namespace Xu.UGraph.Sides
open Set Alternation
variable {V E : Type*} {G : UGraph V E} (B : G.Sides)
    {M : Set E} {x y z : V} {a b : Bool} {e : E}

def Arrow (M : Set E) (e : E) (x y : V) :=
  (e ∉ M ∧ x = B.L e ∧ y = B.R e) ∨ (e ∈ M ∧ x = B.R e ∧ y = B.L e)

def Z (M : Set E) (x : V) :=
  {y | Relation.ReflTransGen (fun u v => ∃ e, B.Arrow M e u v) x y}

def Xfrom (M : Set E) (x : V) := B.Z M x ∩ B.X
def Yfrom (M : Set E) (x : V) := B.Z M x ∩ B.Y

def Side (x : V) (b : Bool) := if b then x ∈ B.Y else x ∈ B.X

theorem from_left (i : x ∈ B.X) (h : G.step e x y) : x = B.L e ∧ y = B.R e :=
  (Sym2.eq_iff.mp (h.symm.trans (B.ends e))).resolve_right (fun k => B.diff i (B.right e) k.1)

theorem from_right (i : x ∈ B.Y) (h : G.step e x y) : x = B.R e ∧ y = B.L e :=
  (Sym2.eq_iff.mp (h.symm.trans (B.ends e))).resolve_left (fun k => B.diff (B.left e) i k.1.symm)

theorem step_side (i : B.Side x a) (h : G.step e x y)
    (w : if a then e ∈ M else e ∈ Mᶜ) : B.Arrow M e x y ∧ B.Side y (!a) := by
  cases a
  · obtain ⟨rfl,rfl⟩ := B.from_left i h
    exact ⟨.inl ⟨w,rfl,rfl⟩,B.right e⟩
  obtain ⟨rfl,rfl⟩ := B.from_right i h
  exact ⟨.inr ⟨w,rfl,rfl⟩,B.left e⟩

theorem to_Z (i : B.Side x a) {p : G.Walk x y} (r : Run M Mᶜ a b p.edges) :
    y ∈ B.Z M x ∧ B.Side y b := by
  induction p generalizing a with
  | nil =>
    change a = b at r
    exact ⟨.refl,r ▸ i⟩
  | cons e t _ ih =>
    obtain ⟨g,j⟩ := B.step_side i t (M := M) r.1
    obtain ⟨w,k⟩ := ih j r.2
    exact ⟨.head ⟨e,g⟩ w,k⟩

theorem arrow_step (i : B.Side x a) (g : B.Arrow M e x y) :
    G.step e x y ∧ (if a then e ∈ M else e ∈ Mᶜ) ∧ B.Side y (!a) := by
  rcases g with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · cases a
    · exact ⟨B.ends e,m,B.right e⟩
    exact (B.diff (B.left e) i rfl).elim
  cases a
  · exact (B.diff i (B.right e) rfl).elim
  exact ⟨(B.ends e).trans Sym2.eq_swap,m,B.left e⟩

theorem project_path (p : Chain (B.Arrow M) x y) (i : B.Side x a) :
    ∃ q : G.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges ∧
      ∃ b, Run M Mᶜ a b q.edges ∧ B.Side y b := by
  induction p generalizing a with
  | nil => exact ⟨.nil _,rfl,rfl,_,rfl,i⟩
  | cons e h p ih =>
    obtain ⟨t,m,j⟩ := B.arrow_step i h
    obtain ⟨q,k,u,b,r,s⟩ := ih j
    exact ⟨.cons e t q,congrArg (List.cons _) k,congrArg (List.cons _) u,b,⟨m,r⟩,s⟩

theorem of_Z (i : x ∈ B.X) (r : y ∈ B.Z M x) :
    ∃ p : G.Walk x y, p.Simple ∧ ∃ b, Run M Mᶜ false b p.edges ∧ B.Side y b := by
  obtain ⟨p⟩ := Chain.of_reach (R := B.Arrow M) r
  obtain ⟨q,d,_⟩ := p.erase_repetitions
  obtain ⟨u,j,_,k⟩ := B.project_path (a := false) q i
  exact ⟨u,by rw [Chain.Simple,j];exact d,k⟩

theorem reach_iff (i : x ∈ B.X) (u : G.Unsaturated M x) :
    y ∈ B.Z M x ↔ ∃ p : G.Walk x y, G.Alternating M Mᶜ p := by
  constructor
  · intro r
    obtain ⟨p,t,b,w,_⟩ := B.of_Z i r
    exact ⟨p,p.simple_path (ends := G.ends) (fun _ _ _ k => k) t,false,b,w⟩
  rintro ⟨p,_,a,b,r⟩
  by_cases d : x = y
  · subst y;exact .refl
  cases a
  · exact (B.to_Z (a := false) i r).1
  exact (u (r.first d)).elim

theorem even_path (i : x ∈ B.X) (r : z ∈ B.Xfrom M x) :
    ∃ p : G.Walk x z, p.Simple ∧ Run M Mᶜ false false p.edges := by
  obtain ⟨p,t,b,w,k⟩ := B.of_Z i r.1
  cases b
  · exact ⟨p,t,w⟩
  exact (B.diff r.2 k rfl).elim

theorem augment_iff (i : x ∈ B.X) (u : G.Unsaturated M x) :
    (∃ p : G.Walk x y, G.Augmenting M p) ↔ y ∈ B.Yfrom M x ∧ G.Unsaturated M y := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨B.to_Z (a := false) i h.run,h.2.2.2⟩
  rintro ⟨m,j⟩
  obtain ⟨p,t⟩ := (B.reach_iff i u).mp m.1
  exact ⟨p,t,B.diff i m.2,u,j⟩

end Xu.UGraph.Sides
