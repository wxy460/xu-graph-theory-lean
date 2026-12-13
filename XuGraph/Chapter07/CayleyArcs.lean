import XuGraph.Chapter07.Cayley
import XuGraph.Chapter07.OrbitDegrees
import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter04.ShortDiameter

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

def digraph (S : Finset Γ) : DGraph Γ (Γ × S) :=
  ⟨inferInstance,fun e => (e.1,e.1 * e.2.val)⟩

theorem arc (S : Finset Γ) (x y : Γ) : (digraph S).Arc x y ↔ x⁻¹ * y ∈ S := by
  constructor
  · rintro ⟨⟨a,s⟩,i⟩
    change (a,a*s.val) = (x,y) at i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj i
    rw [inv_mul_cancel_left];exact s.property
  intro i
  exact ⟨⟨x,⟨_,i⟩⟩,Prod.ext rfl (mul_inv_cancel_left _ _)⟩

theorem relation (G : Generators Γ) [Fintype Γ] (x y : Γ) :
    (digraph G.carrier.toFinset).Arc x y ↔ (cayley G).adj x y := by
  rw [arc,Set.mem_toFinset];rfl

theorem right_step (x : Γ) (s : S) : (digraph S).Arc x (x*s.val) := ⟨(x,s),rfl⟩

theorem outgoing (S : Finset Γ) (x y : Γ) : (digraph S).Arc x y ↔ ∃ s ∈ S, y = x*s := by
  rw [arc]
  exact ⟨fun i => ⟨_,i,(mul_inv_cancel_left _ _).symm⟩,by
    rintro ⟨s,i,rfl⟩;rwa [inv_mul_cancel_left]⟩

theorem incoming (S : Finset Γ) (x y : Γ) : (digraph S).Arc y x ↔ ∃ s ∈ S, y = x*s⁻¹ := by
  rw [outgoing]
  exact exists_congr fun _ => and_congr_right' (eq_comm.trans eq_mul_inv_iff_mul_eq.symm)

theorem no_parallel (S : Finset Γ) : Function.Injective (digraph S).ends := by
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  change (x,x*s.val) = (y,y*t.val) at e
  obtain ⟨rfl,f⟩ := Prod.mk.inj e
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel f))

theorem simple (h : 1 ∉ S) : (digraph S).Simple := by
  refine ⟨?_,no_parallel _⟩
  rintro ⟨x,s⟩ e
  change x = x*s.val at e
  exact h ((mul_left_cancel (e.symm.trans (mul_one x).symm) : s.val = 1) ▸ s.property)

theorem translate (S : Finset Γ) (a x y : Γ) :
    (digraph S).Arc x y ↔ (digraph S).Arc (a*x) (a*y) := by
  rw [arc,arc,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem transitive (S : Finset Γ) : (digraph S).VertexTransitive :=
  fun x y => ⟨⟨Equiv.mulLeft (y*x⁻¹),translate S (y*x⁻¹)⟩,inv_mul_cancel_right y x⟩

theorem regular [Fintype Γ] [DecidableEq Γ] (h : 1 ∉ S) : (digraph S).Regular S.card := by
  have e : (digraph S).outDegree 1 = S.card := by
    rw [DGraph.out_eq_row (simple h),countRow]
    congr 1
    ext
    simp [arc]
  rw [← e]
  exact DGraph.vertex_regular (simple h) (transitive _) _

def invSet (S : Finset Γ) : Finset Γ := S.map (Equiv.inv Γ).toEmbedding

theorem mem_invSet : x ∈ invSet S ↔ x⁻¹ ∈ S := by
  simp [invSet,Equiv.inv]

theorem reversed (S : Finset Γ) (x y : Γ) :
    (digraph S).reverse.Arc x y ↔ (digraph (invSet S)).Arc x y := by
  rw [(digraph S).reverse_arc,arc,arc,mem_invSet,mul_inv_rev,inv_inv]

theorem reverse_iso (S : Finset Γ) :
    (digraph S).reverse.Isomorphic (digraph (invSet S)) := by
  have r : Function.Injective (digraph S).reverse.ends :=
    fun _ _ e => no_parallel S (Prod.swap_injective e)
  exact (DGraph.iso_iff r (no_parallel _)).mpr ⟨Equiv.refl _,reversed S⟩

theorem symmetric_iff : (∀ x y, (digraph S).Arc x y → (digraph S).Arc y x) ↔ invSet S = S := by
  constructor
  · intro h
    have a (x) (i : x ∈ S) : x⁻¹ ∈ S := by
      have t := (arc S x 1).mp (h _ _ ((arc S 1 x).mpr (by simpa)))
      simpa using t
    ext x
    rw [mem_invSet]
    exact ⟨fun i => inv_inv x ▸ a x⁻¹ i,a x⟩
  intro e x y k
  rw [arc,← e,mem_invSet,mul_inv_rev,inv_inv]
  exact (arc _ _ _).mp k

def graph (S : Finset Γ) (h : 1 ∉ S) (e : invSet S = S) : SimpleGraph Γ where
  Adj x y := (digraph S).Arc x y
  symm := symmetric_iff.mpr e
  loopless := ⟨fun x => by simp [arc,h]⟩

def undirected (S : Finset Γ) (h : 1 ∉ S) (e : invSet S = S) :=
  UGraph.asGraph (graph S h e)

theorem adj (h : 1 ∉ S) (e : invSet S = S) (x y : Γ) :
    (undirected S h e).Adj x y ↔ x⁻¹ * y ∈ S :=
  (UGraph.asGraph_adj _ _ _).trans (arc _ _ _)

theorem graph_transitive (h : 1 ∉ S) (e : invSet S = S) : (undirected S h e).VertexTransitive := by
  have r : (undirected S h e).Adj = (digraph S).Arc :=
    funext fun _ => funext fun _ => propext (UGraph.asGraph_adj _ _ _)
  change PointTransitive (undirected S h e).Adj
  rw [r]
  exact transitive S

end Cayley

end
end Xu
