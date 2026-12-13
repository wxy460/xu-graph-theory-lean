import XuGraph.Chapter04.VertexMenger
import XuGraph.Chapter04.IndexedCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {x y : V} {k : ℕ} {S : Finset V}

namespace Chain
variable {R : E → V → V → Prop}

def Disconnects (R : E → V → V → Prop) (S : Finset V) := ∃ x y, Separator R x y S

theorem Separator.distinct (s : Separator R x y S) : x ≠ y := by
  rintro rfl
  obtain ⟨z,i,j⟩ := s.2.2 (.nil x)
  exact s.1 ((List.mem_singleton.mp i) ▸ j)

theorem Separator.missing (s : Separator R x y S) : ¬ ∃ e, R e x y := by
  rintro ⟨e,h⟩
  obtain ⟨v,i,j⟩ := s.2.2 (.cons e h (.nil _))
  rcases List.mem_cons.mp i with rfl|i
  · exact s.1 j
  exact s.2.1 ((List.mem_singleton.mp i) ▸ j)

theorem disconnects_iff : Disconnects R S ↔ ∃ x ∉ S, ∃ y ∉ S, ¬Avoiding R S x y := by
  constructor
  · rintro ⟨x,y,s⟩
    exact ⟨x,s.1,y,s.2.1,(separator_iff s.1 s.2.1).mp s⟩
  rintro ⟨x,i,y,j,b⟩
  exact ⟨x,y,(separator_iff i j).mpr b⟩

variable [Fintype V]

def connectivity (R : E → V → V → Prop) :=
  sInf {j | j = Fintype.card V - 1 ∨ ∃ S, Disconnects R S ∧ S.card = j}

theorem connectivity_spec (R : E → V → V → Prop) :
    connectivity R = Fintype.card V - 1 ∨ ∃ S, Disconnects R S ∧ S.card = connectivity R :=
  Nat.sInf_mem (s := {j | j = Fintype.card V - 1 ∨ ∃ S, Disconnects R S ∧ S.card = j})
    ⟨_,Or.inl rfl⟩

theorem connectivity_bound (R : E → V → V → Prop) : connectivity R ≤ Fintype.card V - 1 :=
  Nat.sInf_le (s := {j | j = Fintype.card V - 1 ∨ ∃ S, Disconnects R S ∧ S.card = j})
    (Or.inl rfl)

theorem Disconnects.bound (s : Disconnects R S) : connectivity R ≤ S.card :=
  Nat.sInf_le (s := {j | j = Fintype.card V - 1 ∨ ∃ T, Disconnects R T ∧ T.card = j})
    (Or.inr ⟨_,s,rfl⟩)

theorem connectivity_iff : k ≤ connectivity R ↔ k ≤ Fintype.card V - 1 ∧
    ∀ S, Disconnects R S → k ≤ S.card := by
  refine ⟨fun h => ⟨h.trans (connectivity_bound R),fun _ i => h.trans i.bound⟩,?_⟩
  rintro ⟨b,a⟩
  rcases connectivity_spec R with t|⟨S,m,t⟩
  · exact b.trans t.ge
  exact (a S m).trans t.le

theorem after_deletion : k ≤ connectivity R ↔ k ≤ Fintype.card V - 1 ∧
    ∀ S : Finset V, S.card < k → ∀ x ∉ S, ∀ y ∉ S, Avoiding R S x y := by
  rw [connectivity_iff]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h S m x i y j
    by_contra u
    exact m.not_ge (h S (disconnects_iff.mpr ⟨x,i,y,j,u⟩))
  intro h S u
  obtain ⟨x,i,y,j,w⟩ := disconnects_iff.mp u
  exact le_of_not_gt (fun m => w (h S m x i y j))

omit [Fintype V] in
theorem avoid_empty : Avoiding R ∅ x y ↔ Relation.ReflTransGen (fun a b => ∃ e, R e a b) x y := by
  simp [Avoiding]

theorem connectivity_zero (miss : ∃ x y, ¬Relation.ReflTransGen (fun a b => ∃ e, R e a b) x y) :
    connectivity R = 0 := by
  obtain ⟨x,y,b⟩ := miss
  have s := disconnects_iff (S := ∅) (R := R) |>.mpr
    ⟨x,notMem_empty _,y,notMem_empty _,fun h => b (avoid_empty.mp h)⟩
  exact Nat.eq_zero_of_le_zero s.bound

theorem connectivity_complete (h : ∀ x y, x ≠ y → ∃ e, R e x y) :
    connectivity R = Fintype.card V - 1 := by
  rcases connectivity_spec R with t|⟨_,⟨x,y,s⟩,_⟩
  · exact t
  exact (s.missing (h x y s.distinct)).elim

theorem absent_separator (d : x ≠ y) (n : ¬ ∃ e, R e x y) :
    ∃ S, Separator R x y S ∧ S.card = Fintype.card V - 2 := by
  refine ⟨univ \ {x,y},?_,?_⟩
  · refine ⟨by simp,by simp,fun p => ?_⟩
    obtain ⟨v,i,a,b⟩ := p.has_inner d (fun e h => n ⟨e,h⟩)
    exact ⟨v,i,by simp [a,b]⟩
  rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair d]

theorem connectivity_noncomplete (h : ∃ x y, x ≠ y ∧ ¬ ∃ e, R e x y) :
    ∃ S, Disconnects R S ∧ S.card = connectivity R := by
  obtain ⟨x,y,d,m⟩ := h
  obtain ⟨S,a,b⟩ := absent_separator d m
  have t : 2 ≤ Fintype.card V := by simpa [d] using card_le_univ ({x,y} : Finset V)
  have l : connectivity R ≤ S.card := Disconnects.bound ⟨_,_,a⟩
  exact (connectivity_spec R).resolve_left (by omega)

theorem connectivity_min (h : ∃ x y, x ≠ y ∧ ¬ ∃ e, R e x y) :
    IsLeast {j | ∃ x y, x ≠ y ∧ ¬ (∃ e, R e x y) ∧ kappa R x y = j} (connectivity R) := by
  obtain ⟨S,⟨x,y,r⟩,t⟩ := connectivity_noncomplete h
  have le (u v : V) (a : u ≠ v) (b : ¬∃ e, R e u v) : connectivity R ≤ kappa R u v := by
    obtain ⟨T,m,z⟩ := min_separator (R := R) (separator_exists a (fun e i => b ⟨e,i⟩))
    exact (Disconnects.bound ⟨_,_,m.1⟩).trans z.le
  refine ⟨⟨x,y,r.distinct,r.missing,le_antisymm (r.lower.trans t.le)
    (le _ _ r.distinct r.missing)⟩,?_⟩
  rintro _ ⟨a,b,i,j,rfl⟩
  exact le a b i j

end Chain

namespace DGraph
variable (D : DGraph V E) [Fintype V]

def vertexConnectivity := Chain.connectivity D.step
def KConnected (k : ℕ) := k ≤ D.vertexConnectivity
def Separating (S : Finset V) := D.Strong ∧ Chain.Disconnects D.step S
def KSeparator (S : Finset V) := D.Separating S ∧ S.card = D.vertexConnectivity
def DirectedCut (_D : DGraph V E) (S : Set V) := S.Nonempty ∧ Sᶜ.Nonempty

theorem vertex_complete (h : ∀ x y, x ≠ y → D.Arc x y) :
    D.vertexConnectivity = D.order - 1 := Chain.connectivity_complete h

theorem vertex_disconnected (h : ¬D.Strong) : D.vertexConnectivity = 0 := by
  unfold Strong at h
  push Not at h
  exact Chain.connectivity_zero h

theorem k_connected_iff : D.KConnected k ↔ k ≤ D.order - 1 ∧
    ∀ S : Finset V, S.card < k → ∀ x ∉ S, ∀ y ∉ S, Chain.Avoiding D.step S x y :=
  Chain.after_deletion

theorem k_strong (h : D.KConnected k) (p : 0 < k) : D.Strong :=
  fun u v => Chain.avoid_empty.mp ((D.k_connected_iff.mp h).2 ∅ p u (notMem_empty _) v (notMem_empty _))

end DGraph
end
end Xu
