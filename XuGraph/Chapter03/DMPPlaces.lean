import XuGraph.Chapter03.DMPAllocate

namespace Xu.DMP
open Set
variable {s : Stage} {p r : Route} {x y i : ℕ} {e f : Edge} {b : Branch} {L : List Edge}

def eds (L : List Edge) : Set Edge := {e | e ∈ L}
def routes (fs : List Route) : Set Route := {r | r ∈ fs}
def Stage.used (s : Stage) := nodes s.faces.flatten
def Stage.rest (s : Stage) := eds s.left
def Stage.pool (s : Stage) := routes s.faces
abbrev Stage.Pieces (s : Stage) := Part s.used s.rest

theorem shared_iff : shared p e f ↔ Meets (nodes p) e f := by
  simp only [shared,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
    Meets,Inc,mem_nodes]
  simp
  grind

theorem in_support : x ∈ support L ↔ touches (eds L) x := by
  simp [support,touches,Inc,eds]

def locations (fs : List Route) (p : Route) (n : ℕ) :=
  (fs.zipIdx n).filterMap fun (f,i) => if p.all f.contains then some i else none

theorem location_mem {fs : List Route} {n : ℕ} (a : i ∈ locations fs p n) :
    ∃ r, (r,i) ∈ fs.zipIdx n ∧ nodes p ⊆ nodes r := by
  obtain ⟨⟨r,k⟩,m,v⟩ := List.mem_filterMap.mp a
  dsimp only at v
  split at v
  · rename_i h;cases v
    exact ⟨r,m,fun x i => List.contains_iff_mem.mp (List.all_eq_true.mp h x i)⟩
  contradiction

theorem locations_nodup (fs : List Route) (p : Route) (n : ℕ) : (locations fs p n).Nodup := by
  induction fs generalizing n with
  | nil => simp [locations]
  | cons a fs ih =>
    have t : n ∉ locations fs p (n+1) := by
      intro k
      obtain ⟨_,m,_⟩ := location_mem k
      have := (List.mem_zipIdx m).1
      omega
    rw [locations,List.zipIdx_cons,List.filterMap_cons]
    dsimp only
    by_cases u : p.all a.contains
    · simp only [u,if_true];exact List.nodup_cons.mpr ⟨t,ih _⟩
    simp only [u];exact ih _

theorem location_iff {fs : List Route} :
    i ∈ locations fs p 0 ↔ ∃ r, fs[i]? = some r ∧ nodes p ⊆ nodes r := by
  constructor
  · intro k
    obtain ⟨r,m,d⟩ := location_mem k
    exact ⟨r,List.mk_mem_zipIdx_iff_getElem?.mp m,d⟩
  rintro ⟨r,m,d⟩
  have u : p.all r.contains := List.all_eq_true.mpr (fun _ i => List.contains_iff_mem.mpr (d i))
  exact List.mem_filterMap.mpr ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr m,by simp [u]⟩

theorem gather_cluster (u : L ∈ gather (shared s.faces.flatten.eraseDups) s.left) :
    Cluster s.used s.rest (eds L) := by
  let w := s.faces.flatten.eraseDups
  have eq : nodes w = s.used := Set.ext fun _ => List.mem_eraseDups
  let J (e f : Edge) := decide (e ∈ s.left) && decide (f ∈ s.left) && shared w e f
  have ok (e f : Edge) : J e f ↔ Neigh s.used s.rest e f := by
    simp only [J,Bool.and_eq_true,decide_eq_true_eq,shared_iff,eq,Neigh,Stage.rest,eds,
      Set.mem_setOf_eq,and_assoc]
  have same (l : List Edge) (k : l ⊆ s.left) : gather J l = gather (shared w) l := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have kl : l ⊆ s.left := fun _ m => k (List.mem_cons_of_mem _ m)
      have z := ih kl
      have t (B) (m : B ∈ gather (shared w) l) :
          B.any (J e) = B.any (shared w e) := by
        rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
        apply exists_congr
        intro f
        apply and_congr_right
        intro a
        have f1 := kl ((cover _ _ _).mp ⟨B,m,a⟩)
        simp [J,k List.mem_cons_self,f1]
      rw [gather,gather,z]
      have c := List.filter_congr t
      have d := List.filter_congr (fun B m => congrArg Bool.not (t B m))
      simp only [c,d]
  obtain ⟨e,h⟩ := nonempty _ _ _ u
  have m : L ∈ gather J s.left := by rw [same _ (List.Subset.refl _)];exact u
  exact Cluster.of_class ((cover _ _ _).mp ⟨L,u,h⟩)
    (exact_class ok (fun _ _ k => k.swap) _ (fun _ _ k => k.2.1) _ m _ h)

theorem branch_facts (j : b ∈ s.branches) :
    Cluster s.used s.rest (eds b.edges) ∧ nodes b.pins = tips s.used (eds b.edges) ∧
    b.places = locations s.faces b.pins 0 := by
  obtain ⟨L,u,rfl⟩ := List.mem_map.mp j
  refine ⟨gather_cluster u,?_,rfl⟩
  ext v
  change v ∈ (support L).filter s.faces.flatten.eraseDups.contains ↔ _
  simp only [List.mem_filter,in_support,List.contains_iff_mem,List.mem_eraseDups]
  exact and_comm

def piece (j : b ∈ s.branches) : s.Pieces := ⟨eds b.edges,(branch_facts j).1⟩

theorem pins_eq (j : b ∈ s.branches) : nodes b.pins = pins (piece j) := (branch_facts j).2.1

theorem place_iff (j : b ∈ s.branches) :
    i ∈ b.places ↔ ∃ r, s.faces[i]? = some r ∧ pins (piece j) ⊆ nodes r := by
  rw [(branch_facts j).2.2,location_iff,pins_eq j]

theorem places_nodup (j : b ∈ s.branches) : b.places.Nodup := by
  rw [(branch_facts j).2.2];exact locations_nodup _ _ _

theorem some_branch (m : e ∈ s.rest) :
    ∃ b ∈ s.branches, e ∈ b.edges := by
  obtain ⟨v,u,h⟩ := (cover (shared s.faces.flatten.eraseDups) s.left e).mpr m
  unfold Stage.branches
  exact ⟨_,List.mem_map_of_mem u,h⟩

theorem all_parts (q : s.Pieces) : ∃ b, ∃ j : b ∈ s.branches, q = piece j := by
  obtain ⟨e,m⟩ := q.property.exists_edge
  obtain ⟨b,j,k⟩ := some_branch (s := s) (q.property.sub m)
  exact ⟨b,j,Subtype.ext (q.property.eq (piece j).property m k)⟩

end Xu.DMP
