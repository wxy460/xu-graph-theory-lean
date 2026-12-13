import XuGraph.Chapter04.Whitney
import XuGraph.Chapter02.MissingEdgeTrees
import XuGraph.Chapter02.TreeDistances

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E F : Type*} {x y z : V} {k : ℕ}

theorem Chain.delete_vertex [Fintype V] [ft : Fintype {a : V // a ≠ z}] {R : E → V → V → Prop}
    {T : F → {v : V // v ≠ z} → {v : V // v ≠ z} → Prop}
    (step : ∀ a b, (∃ e, R e a.val b.val) → ∃ i, T i a b)
    (h : k ≤ connectivity R) : k - 1 ≤ connectivity T := by
  obtain ⟨l,r⟩ := after_deletion.mp h
  refine after_deletion.mpr ⟨?_,?_⟩
  · have c : Fintype.card {v : V // v ≠ z} = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl (· = z)]
      simp
    omega
  intro S b u i v j
  let A := insert z (S.map (Function.Embedding.subtype (· ≠ z)))
  have sm (w : {v : V // v ≠ z}) : w.val ∉ A ↔ w ∉ S := by
    rw [show w.val ∈ A ↔ w.val = z ∨ w ∈ S from by
      rw [mem_insert,Finset.mem_map]
      simp [Subtype.ext_iff.symm]]
    simp [w.property]
  have t : A.card < k := by
    have := card_insert_le z (S.map (Function.Embedding.subtype (· ≠ z)))
    rw [card_map] at this
    unfold A
    omega
  have p := r A t u (by exact (sm u).mpr i) v ((sm v).mpr j)
  let f : V → {a : V // a ≠ z} := fun a => if w : a ≠ z then ⟨a,w⟩ else u
  have ok (a) (m : a ∉ A) : (f a).val = a := by
    have d : a ≠ z := by rintro rfl; exact m (mem_insert_self ..)
    simp [f,d]
  suffices Avoiding T S (f u) (f v) by simpa [f,u.property,v.property] using this
  apply Relation.ReflTransGen.lift f _ p
  rintro a b ⟨m,n,s⟩
  refine ⟨(sm _).mp (by rw [ok a m];exact m),(sm _).mp (by rw [ok b n];exact n),step _ _ ?_⟩
  rw [ok a m,ok b n]
  exact s

namespace DGraph
variable (D : DGraph V E)

def deletePoint (z : V) (n : ({z}ᶜ : Set V).Nonempty) :=
  D.restrict (Subgraph.deleteVertices D.Inc {z} n)

theorem delete_point_k [Fintype V] (h : D.KConnected k)
    (z : V) (n : ({z}ᶜ : Set V).Nonempty) : (D.deletePoint z n).KConnected (k-1) := by
  unfold KConnected vertexConnectivity
  refine Chain.delete_vertex (z := z) (R := D.step) (T := (D.deletePoint z n).step)
    (ft := inferInstanceAs (Fintype ↥(Subgraph.deleteVertices D.Inc {z} n).verts)) ?_ h
  rintro u v ⟨e,r⟩
  change D.ends e = (u.val,v.val) at r
  have a : D.tail e = u := congrArg Prod.fst r
  have b : D.head e = v := congrArg Prod.snd r
  have m : ∀ w, D.Inc e w → w ∈ ({z}ᶜ : Set V) := by
    rintro w (i|i)
    · rw [← i,a]
      exact u.property
    rw [← i,b]
    exact v.property
  exact ⟨⟨e,m⟩,Prod.ext (Subtype.ext a) (Subtype.ext b)⟩

theorem delete_avoiding {S : Finset V} {e : E}
    (h : Chain.Avoiding D.step (insert z S) x y) (m : D.Inc e z) :
    Chain.Avoiding (D.deleteArc e).step S x y := by
  apply Relation.ReflTransGen.mono _ h
  rintro u v ⟨a,b,i,r⟩
  simp only [mem_insert,not_or] at a b
  have d : i ≠ e := by
    rintro rfl
    exact m.elim (fun l => a.1 ((congrArg Prod.fst r).symm.trans l))
      (fun l => b.1 ((congrArg Prod.snd r).symm.trans l))
  exact ⟨a.2,b.2,⟨i,d⟩,r⟩

theorem delete_arc_vertex [Fintype V] (h : D.KConnected k) (e : E) :
    (D.deleteArc e).KConnected (k-1) := by
  obtain ⟨l,r⟩ := D.k_connected_iff.mp h
  change k ≤ Fintype.card V - 1 at l
  refine (D.deleteArc e).k_connected_iff.mpr ⟨(Nat.sub_le _ _).trans l,?_⟩
  intro S b u i v j
  apply Relation.ReflTransGen.lift' id _ (r S (by omega) u i v j)
  rintro a c ⟨m,n,f,w⟩
  by_cases d : f = e
  · subst f
    by_cases t : a = c
    · rw [t]
    have g : (insert a (insert c S)).card < (univ : Finset V).card := by
      rw [card_univ,card_insert_of_notMem (by simp [t,m]),card_insert_of_notMem n]
      omega
    obtain ⟨z,_,s⟩ := exists_mem_notMem_of_card_lt_card g
    simp only [mem_insert,not_or] at s
    have p := r (insert c S) (by rw [card_insert_of_notMem n];omega) a (by simp [t,m])
      z (by simp [s.2.1,s.2.2])
    have q := r (insert a S) (by rw [card_insert_of_notMem m];omega)
      z (by simp [s.1,s.2.2]) c (by simp [Ne.symm t,n])
    exact (D.delete_avoiding p (e := e) (Or.inr (congrArg Prod.snd w))).trans
      (D.delete_avoiding q (Or.inl (congrArg Prod.fst w)))
  exact .single ⟨m,n,⟨f,d⟩,w⟩

theorem delete_arc_edge [Fintype E] [DecidableEq E] (h : D.KEdgeConnected k) (e : E) :
    (D.deleteArc e).KEdgeConnected (k-1) := by
  cases subsingleton_or_nontrivial V with
  | inl t =>
    rw [KEdgeConnected,D.edge_subsingleton] at h
    exact le_trans (Nat.sub_le _ _) (h.trans (Nat.zero_le _))
  | inr t =>
    apply (D.deleteArc e).k_edge_iff.mpr
    intro S a b
    have g := D.k_edge_iff.mp h S a b
    rw [outSize,Fintype.sum_eq_add_sum_subtype_ne _ e] at g
    change k - 1 ≤ ∑ f : {i // i ≠ e}, if D.Leaves S f then 1 else 0
    split at g <;> omega

end DGraph

theorem UGraph.delete_point_k [Fintype V] (G : UGraph V E) (h : G.KConnected k)
    (z : V) (n : ({z}ᶜ : Set V).Nonempty) : (G.deletePoint z n).KConnected (k-1) := by
  unfold KConnected vertexConnectivity
  refine Chain.delete_vertex (z := z) (R := G.step) (T := (G.deletePoint z n).step)
    (ft := inferInstanceAs (Fintype ↥(Subgraph.induced G.Inc {z}ᶜ n).verts)) ?_ h
  exact fun u v r => G.full_adj (Subgraph.induced G.Inc {z}ᶜ n) (fun _ b => b) u v r

end
end Xu
