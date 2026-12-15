import XuGraph.Chapter06.KocholSmall
import XuGraph.Chapter06.KocholParity

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}
variable {a b c d : V} {C : Finset V}

theorem extra (P : ModThree.Task V) (S : Finset V) (x : V) :
    ∃ M, Within M (insert x S) ∧ ∀ A : Finset V, x ∉ A → width M A = P.total (S ∩ A) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by intro u v m;simp at m,by simp [total]⟩
  | @insert y S n ih =>
    obtain ⟨M,m,h⟩ := ih
    let N := Multiset.replicate (P.plus y + P.minus y) s(x,y)
    refine ⟨N+M,?_,fun A l => ?_⟩
    · intro u v w
      rcases Multiset.mem_add.mp w with t|t
      · have k := (Multiset.mem_replicate.mp t).2
        rcases Sym2.eq_iff.mp k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
      have z := m t
      have g : insert x S ⊆ insert x (insert y S) := insert_subset_insert x (subset_insert _ _)
      exact ⟨g z.1,g z.2⟩
    rw [width_add,h A l]
    by_cases j : y ∈ A
    · have g : (insert y S) ∩ A = insert y (S ∩ A) := by ext;simp;grind
      rw [g,total,total,sum_insert (by simp [n])]
      simp [width,N,l,j]
    have g : (insert y S) ∩ A = S ∩ A := by ext;simp;grind
    rw [g]
    simp [width,N,l,j]

def remaining (x d : V) (e : Sym2 V) (L : Multiset (Sym2 V)) :=
  if d = x then L else e ::ₘ L

def spokes (x a b c d : V) (L : Multiset (Sym2 V)) :=
  s(x,a) ::ₘ s(x,b) ::ₘ s(x,c) ::ₘ remaining x d s(x,d) L

structure Star (P : ModThree.Task V) (x a b c d : V) (L : Multiset (Sym2 V)) : Prop where
  loc : x ∈ P.nodes
  first : a ∈ P.nodes.erase x
  second : b ∈ P.nodes.erase x
  third : c ∈ P.nodes.erase x
  last : d ∈ P.nodes
  outside : P.total {x} = if d = x then 1 else 0
  eqn : P.edges = spokes x a b c d L
  rest : Within L (P.nodes.erase x)

theorem Obstruction.spokes (h : Obstruction P) (m : x ∈ P.nodes)
    (g : P.degree {x} = 4) : ∃ a b c d L, Star P x a b c d L := by
  have q := h.margin m g
  rw [degree] at g
  obtain ⟨a,A,i,u,t⟩ := take_neighbor (L := P.edges) (x := x) (by omega)
  obtain ⟨b,B,j,v,r⟩ := take_neighbor (L := A) (x := x) (by omega)
  obtain ⟨c,C,k,w,l⟩ := take_neighbor (L := B) (x := x) (by omega)
  rw [v,w] at u
  have f : Within (s(x,a) ::ₘ s(x,b) ::ₘ s(x,c) ::ₘ C) P.nodes := u ▸ h.ends
  have f₁ := mem_erase.mpr ⟨i,(f (Multiset.mem_cons_self _ _)).2⟩
  have f₂ := mem_erase.mpr ⟨j,(f.rest (Multiset.mem_cons_self _ _)).2⟩
  have f₃ := mem_erase.mpr ⟨k,(f.rest.rest (Multiset.mem_cons_self _ _)).2⟩
  by_cases o : P.total {x} = 1
  · exact ⟨a,b,c,x,C,m,f₁,f₂,f₃,m,by simp [o],by simp [Kochol.spokes,remaining,u],
      h.strip f.rest.rest.rest (by intro e p; simp [u,p]) (by omega)⟩
  obtain ⟨d,L,n,e,z⟩ := take_neighbor (L := C) (x := x) (by omega)
  have b₄ : Within (s(x,d) ::ₘ L) P.nodes := e ▸ f.rest.rest.rest
  exact ⟨a,b,c,d,L,m,f₁,f₂,f₃,(b₄ (Multiset.mem_cons_self _ _)).2,by rw [if_neg n];omega,
    by simp [Kochol.spokes,remaining,n,u,e],h.strip b₄.rest (by intro y p; simp [u,e,p]) (by omega)⟩

theorem Star.flipB (h : Star P x a b c d L) : Star P x a c b d L := by
  refine ⟨h.loc,h.first,h.third,h.second,h.last,h.outside,?_,h.rest⟩
  rw [h.eqn,spokes,spokes,Multiset.cons_swap (a := s(x,b)) (b := s(x,c))]

theorem Star.flipA (h : Star P x a b c d L) : Star P x b c a d L := by
  have l : Star P x b a c d L := by
    refine ⟨h.loc,h.second,h.first,h.third,h.last,h.outside,?_,h.rest⟩
    rw [h.eqn,spokes,spokes,Multiset.cons_swap]
  exact l.flipB

end Kochol

end
end Xu
