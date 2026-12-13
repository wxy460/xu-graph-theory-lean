import XuGraph.Chapter05.AlternatingReach

namespace Xu.UGraph.Sides
open Set
variable {V E : Type*} {G : UGraph V E} (B : G.Sides) {M : Set E} {x y : V}

def mates (M : Set E) (x : V) := {e ∈ M | B.R e ∈ B.Yfrom M x}

theorem seed (i : x ∈ B.X) (M : Set E) : x ∈ B.Xfrom M x := ⟨.refl,i⟩

theorem left_image (i : x ∈ B.X) : B.Xfrom M x = insert x (B.L '' B.mates M x) := by
  ext v
  constructor
  · rintro ⟨r,k⟩
    change Relation.ReflTransGen (fun a b => ∃ e, B.Arrow M e a b) x v at r
    cases r with
    | refl => exact mem_insert _ _
    | tail u g =>
      obtain ⟨e,(⟨_,_,rfl⟩|⟨j,rfl,rfl⟩)⟩ := g
      · exact (B.diff k (B.right e) rfl).elim
      exact mem_insert_of_mem _ ⟨e,⟨j,u,B.right e⟩,rfl⟩
  intro h
  rcases mem_insert_iff.mp h with rfl|⟨e,⟨j,u,_⟩,rfl⟩
  · exact B.seed i M
  exact ⟨Relation.ReflTransGen.tail u ⟨e,.inr ⟨j,rfl,rfl⟩⟩,B.left e⟩

theorem right_image (M : Set E) (x : V) :
    B.R '' B.mates M x = B.Yfrom M x ∩ G.matchedPoints M := by
  ext v
  constructor
  · rintro ⟨e,⟨j,u⟩,rfl⟩
    exact ⟨u,e,j,B.incR e⟩
  rintro ⟨a,b⟩
  obtain ⟨e,i,rfl⟩ := (B.sat_Y a.2).mp b
  exact ⟨e,⟨i,a⟩,rfl⟩

theorem neighbor_subset (i : x ∈ B.X) :
    B.Yfrom M x ⊆ G.neighbors (B.Xfrom M x) := by
  rintro v ⟨r,k⟩
  change Relation.ReflTransGen (fun a b => ∃ e, B.Arrow M e a b) x v at r
  cases r with
  | refl => exact (B.diff i k rfl).elim
  | tail u g =>
    obtain ⟨e,(⟨_,rfl,rfl⟩|⟨_,_,rfl⟩)⟩ := g
    · exact B.neighbor (fun _ a => a.2) ⟨u,B.left e⟩ ⟨e,B.ends e⟩
    exact (B.diff (B.left e) k rfl).elim

theorem neighbors_eq (i : x ∈ B.X) (u : G.Unsaturated M x) (m : G.FreeEdges M) :
    B.Yfrom M x = G.neighbors (B.Xfrom M x) := by
  refine Subset.antisymm (B.neighbor_subset i) ?_
  rintro y ⟨_,z,s,⟨e,h⟩⟩
  obtain ⟨rfl,rfl⟩ := B.from_left s.2 h
  by_cases a : e ∈ M
  · rw [B.left_image i] at s
    rcases mem_insert_iff.mp s with k|⟨f,b,w⟩
    · exact (u ⟨e,a,k ▸ B.incL e⟩).elim
    obtain rfl := (B.free_iff.mp m).1 b.1 a w
    exact b.2
  exact ⟨Relation.ReflTransGen.tail s.1 ⟨e,.inl ⟨a,rfl,rfl⟩⟩,B.right e⟩

def Blocked (M : Set E) (x : V) :=
  ¬ ∃ y, ∃ p : G.Walk x y, G.Augmenting M p

theorem blocked_right (i : x ∈ B.X) (u : G.Unsaturated M x) :
    Blocked (G := G) M x ↔ G.Saturates M (B.Yfrom M x) := by
  unfold Blocked
  simp only [B.augment_iff i u,Unsaturated,Saturates]
  exact ⟨fun h y a => of_not_not fun b => h ⟨y,a,b⟩,fun h ⟨y,a,b⟩ => b (h y a)⟩

theorem blocked_unique (i : x ∈ B.X) (u : G.Unsaturated M x) :
    Blocked (G := G) M x ↔ {v ∈ B.Z M x | G.Unsaturated M v} = {x} := by
  constructor
  · intro h
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨.refl,u⟩)
    rintro v ⟨t,q⟩
    by_contra n
    obtain ⟨p,r⟩ := (B.reach_iff i u).mp t
    exact h ⟨_,p,r,Ne.symm n,u,q⟩
  rintro w ⟨y,p,h⟩
  have a := (B.augment_iff i u).mp ⟨p,h⟩
  exact h.2.1 (Eq.symm (mem_singleton_iff.mp (w.subset ⟨a.1.1,a.2⟩)))

variable [Finite V] [Finite E]

omit [Finite V] in
theorem reached_card (i : x ∈ B.X) (u : G.Unsaturated M x) (m : G.FreeEdges M) :
    (B.Xfrom M x).ncard = (B.Yfrom M x ∩ G.matchedPoints M).ncard + 1 := by
  have k : B.mates M x ⊆ M := fun _ a => a.1
  have t : x ∉ B.L '' B.mates M x := fun a => u ((B.sat_X i).mpr (image_mono k a))
  have j := B.free_iff.mp (m.subset k)
  rw [B.left_image i,ncard_insert_of_notMem t,← B.right_image,j.1.ncard_image,j.2.ncard_image]

theorem blocked_count (i : x ∈ B.X) (u : G.Unsaturated M x) (m : G.FreeEdges M) :
    Blocked (G := G) M x ↔ B.Yfrom M x = G.neighbors (B.Xfrom M x) ∧
      (B.Yfrom M x).ncard + 1 = (B.Xfrom M x).ncard := by
  rw [B.blocked_right i u,B.reached_card i u m,B.neighbors_eq i u m]
  generalize G.neighbors (B.Xfrom M x) = T
  constructor
  · intro h
    have s : T ⊆ G.matchedPoints M := fun _ a => h _ a
    rw [inter_eq_left.mpr s]
    exact ⟨rfl,rfl⟩
  rintro ⟨_,w⟩
  have s := eq_of_subset_of_ncard_le (inter_subset_left (s := T) (t := G.matchedPoints M))
    (by omega)
  exact fun _ a => (s.symm.subset a).2

theorem alternating_sets (i : x ∈ B.X) (u : G.Unsaturated M x) (m : G.FreeEdges M) :
    B.Yfrom M x ⊆ G.neighbors (B.Xfrom M x) ∧
    (Blocked (G := G) M x ↔ {v ∈ B.Z M x | G.Unsaturated M v} = {x}) ∧
    (Blocked (G := G) M x ↔ B.Yfrom M x = G.neighbors (B.Xfrom M x) ∧
      (B.Yfrom M x).ncard + 1 = (B.Xfrom M x).ncard) :=
  ⟨B.neighbor_subset i,B.blocked_unique i u,B.blocked_count i u m⟩

theorem hall_from_paths (h : B.Hall) : ∃ M, G.Matching M ∧ G.Saturates M B.X := by
  obtain ⟨x,i⟩ := B.xne
  have e : 0 < (G.neighbors {x}).ncard := by
    simpa using h {x} (singleton_subset_iff.mpr i)
  obtain ⟨_,_,_,_,a,_⟩ := (ncard_pos (Set.toFinite _)).mp e
  letI : Nonempty E := ⟨a⟩
  obtain ⟨M,m⟩ := maximum_exists B.no_loops
  refine ⟨_,m.1,fun v j => ?_⟩
  by_contra u
  have k : Blocked (G := G) M v := fun ⟨_,p,t⟩ => m.no_augmentation ⟨_,_,p,t⟩
  obtain ⟨g,d⟩ := (B.blocked_count j u m.1.free).mp k
  rw [g] at d
  have w := h (B.Xfrom M v) (fun _ q => q.2)
  omega

end Xu.UGraph.Sides
