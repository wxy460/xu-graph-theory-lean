import XuGraph.Chapter06.KocholTask

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}

theorem take_neighbor (n : 0 < width L {x}) :
    ∃ y M, y ≠ x ∧ L = s(x,y) ::ₘ M ∧ width L {x} = width M {x} + 1 := by
  obtain ⟨u,t,y,g,h⟩ := width_pos.mp n
  obtain rfl := mem_singleton.mp t
  obtain ⟨M,rfl⟩ := Multiset.exists_cons_of_mem h
  have i := ne_of_mem_of_not_mem t g
  exact ⟨y,M,i.symm,rfl,by simp [i.symm,add_comm]⟩

theorem two_edges (n : 2 ≤ width L {x}) (u : R) :
    ∃ D, forget D = L ∧ project (net D {x} + u) = 0 := by
  obtain ⟨y,M,t,e,v⟩ := take_neighbor (x := x) (L := L) (by omega)
  obtain ⟨z,N,s,d,w⟩ := take_neighbor (x := x) (L := M) (by omega)
  obtain ⟨I,f⟩ := any_darts N
  rw [e,d]
  have l : ∀ a : ZMod 3, 1 + (1+a) = 0 ∨ 1 + (-1+a) = 0 ∨ -1 + (-1+a) = 0 := by decide
  rcases l (project (net I {x} + u)) with h|h|h
  · exact ⟨(x,y) ::ₘ (x,z) ::ₘ I,by simp [f],by simpa [s,t,add_assoc] using h⟩
  · exact ⟨(x,y) ::ₘ (z,x) ::ₘ I,by rw [forget_cons,forget_cons,f,Sym2.eq_swap (a:=z) (b:=x)],
      by simpa [s,t,add_assoc] using h⟩
  exact ⟨(y,x) ::ₘ (z,x) ::ₘ I,by rw [forget_cons,forget_cons,f,Sym2.eq_swap (a:=z) (b:=x),
    Sym2.eq_swap (a:=y) (b:=x)],by simpa [s,t,add_assoc] using h⟩

theorem Obstruction.three (h : Obstruction P) : 2 < #P.nodes := by
  by_contra! u
  obtain ⟨x,b,y,c,n⟩ := one_lt_card.mp h.many
  have e : P.nodes = {x,y} := (eq_of_subset_of_card_le
    (insert_subset b (singleton_subset_iff.mpr c)) (by rw [card_pair n];exact u)).symm
  have a := h.cuts (piece_one x b h.many)
  have d := h.cuts (piece_one y c h.many)
  have t := h.top
  have q : width P.edges {y} = width P.edges {x} := by
    have z := width_compl (A := {x}) h.ends
    rw [show P.nodes \ {x} = {y} by ext;rw [e];simp;grind] at z
    exact z
  rw [degree,q] at d
  rw [degree] at a
  have w : P.total P.nodes = P.total {x} + P.total {y} := by simp [total,e,n]
  obtain ⟨I,f,g⟩ := two_edges (L := P.edges) (x := x) (by omega) (P.off {x})
  apply h.bad
  apply h.toReady.last f c
  intro z m s
  obtain rfl := (mem_insert.mp (e ▸ m : z ∈ ({x,y} : Finset V))).resolve_right (by simpa using s)
  exact g

theorem Obstruction.margin (h : Obstruction P) (m : x ∈ P.nodes) (d : P.degree {x} = 4) :
    P.total {x} ≤ 1 := by
  have v := h.large (piece_one _ m h.many).compl (by
    rw [sdiff_singleton_eq_erase,card_erase_of_mem m]
    have := h.three
    omega)
  have a : P.total (P.nodes \ {x}) + P.total {x} = P.total P.nodes :=
    sum_sdiff (singleton_subset_iff.mpr m)
  rw [degree,width_compl h.ends] at v
  rw [degree] at d
  have := h.top
  omega

theorem Obstruction.strip (h : Obstruction P) (w : Within L P.nodes)
    (l : ∀ e ∈ L, e ∈ P.edges) (z : width L {x} = 0) :
    Within L (P.nodes.erase x) := by
  have k (v : V) : s(x,v) ∉ L := by
    intro e
    by_cases j : v = x
    · exact h.no_loop _ (j ▸ l _ e)
    exact z.not_gt (width_pos.mpr ⟨x,mem_singleton_self _,v,by simpa using j,e⟩)
  intro a b r
  exact ⟨mem_erase.mpr ⟨by rintro rfl;exact k b r,(w r).1⟩,
    mem_erase.mpr ⟨by rintro rfl;exact k a (Sym2.eq_swap ▸ r),(w r).2⟩⟩

end Kochol

end
end Xu
