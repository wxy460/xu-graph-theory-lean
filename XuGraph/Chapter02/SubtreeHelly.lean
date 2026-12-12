import XuGraph.Chapter02.Embedding

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y : V} {S : Set V}

theorem joined_walk (j : G.Joined S) (a : x ∈ S) (b : y ∈ S) :
    ∃ p : G.Walk x y, p.Simple ∧ ∀ z ∈ p.vertices, z ∈ S := by
  let H := Subgraph.induced G.Inc S ⟨x,a⟩
  have c := G.connected_of_joined H (fun _ h => h) j
  obtain ⟨p⟩ := Chain.of_reach (R := (G.restrict H).step) (c ⟨x,a⟩ ⟨y,b⟩)
  obtain ⟨q,v,_⟩ := p.map_vertices (T := G.step) (fun u : H.verts => u.val)
    (fun e i k r => G.restrict_adj H i k ⟨e,r⟩)
  obtain ⟨t,nd,s,_⟩ := q.erase_repetitions
  refine ⟨t,nd,fun z m => ?_⟩
  have r := s.subset m
  rw [v,List.mem_map] at r
  obtain ⟨i,_,rfl⟩ := r
  exact i.property

theorem walk_stable (p : G.Walk x y) {P : V → Prop} (s : G.StableOn S P)
    (sub : ∀ v ∈ p.vertices, v ∈ S) : P x ↔ P y := by
  induction p with
  | nil => rfl
  | cons e a p ih =>
    have k := fun v h => sub v (List.mem_cons_of_mem _ (show v ∈ p.vertices from h))
    exact (s _ (sub _ List.mem_cons_self) _ (k _ p.start_mem) ⟨e,a⟩).trans (ih k)

theorem walk_joined (p : G.Walk x y) : G.Joined {v | v ∈ p.vertices} := by
  intro P s u a v b pu
  obtain ⟨l,_,sl,_,_⟩ := p.split_at (show u ∈ p.vertices from a)
  obtain ⟨r,_,sr,_,_⟩ := p.split_at (show v ∈ p.vertices from b)
  exact (G.walk_stable r s (fun _ m => sr.subset m)).mp
    ((G.walk_stable l s (fun _ m => sl.subset m)).mpr pu)

theorem forest_convex (h : G.Forest) (j : G.Joined S)
    (p : G.Walk x y) (t : p.Trail) (a : x ∈ S) (b : y ∈ S) :
    ∀ v ∈ p.vertices, v ∈ S := by
  obtain ⟨q,nd,sub⟩ := G.joined_walk j a b
  have e := G.forest_unique h p q t (q.simple_path (ends := G.ends) (fun _ _ _ r => r) nd).1
  rw [e]
  exact sub

theorem joined_neighbor (j : G.Joined S) (a : x ∈ S) (b : y ∈ S) (ne : y ≠ x) :
    ∃ z ∈ S, G.Adj x z := by
  obtain ⟨p,_,sub⟩ := G.joined_walk j a b
  cases p with
  | nil => exact (ne rfl).elim
  | cons e r p => exact ⟨_,sub _ (List.mem_cons_of_mem _ p.start_mem),e,r⟩

variable {ι : Sort*}

theorem joined_intersection (h : G.Tree) (A : ι → Set V) (j : ∀ i, G.Joined (A i)) :
    G.Joined (⋂ i, A i) := by
  intro P s u a v b pu
  obtain ⟨p,t⟩ := (G.path_iff_reach u v).mpr (h.1 u v)
  exact (G.walk_stable p s fun z m => Set.mem_iInter.mpr fun i =>
    G.forest_convex h.2 (j i) p t.1 (Set.mem_iInter.mp a i) (Set.mem_iInter.mp b i) _ m).mp pu

theorem intersection_tree (h : G.Tree) (A : ι → Subgraph G.Inc)
    (trees : ∀ i, (G.restrict (A i)).Tree) (ne : (⋂ i, (A i).verts).Nonempty) :
    (G.restrict (Subgraph.induced G.Inc (⋂ i, (A i).verts) ne)).Tree := by
  refine ⟨(G.joined_restrict _ ne).mp (G.joined_intersection h _ ?_),G.forest_restrict h.2 _⟩
  intro i
  exact G.joined_of_reach (fun u : (A i).verts => u.val) (G.restrict (A i)).Adj
    Subtype.property (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (G.restrict_adj (A i)) (trees i).1

variable [Fintype V] [Nonempty ι]

theorem helly_on (h : G.Forest) (M : Finset V) (A : ι → Set V)
    (within : ∀ i, A i ⊆ ↑M) (j : ∀ i, G.Joined (A i))
    (pair : ∀ i k, (A i ∩ A k).Nonempty) : (⋂ i, A i).Nonempty := by
  classical
  induction M using Finset.strongInductionOn generalizing A with
  | _ M ih =>
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨v,n,_⟩ := pair i i
    obtain ⟨x,m,thin⟩ := G.thin_vertex h (↑M) ⟨v,within _ n⟩
    by_cases all : ∀ i, x ∈ A i
    · exact ⟨x,Set.mem_iInter.mpr all⟩
    push Not at all
    obtain ⟨k,miss⟩ := all
    let B := fun l => A l \ {x}
    have sub (l) : B l ⊆ (↑(M.erase x) : Set V) :=
      fun w t => mem_erase.mpr ⟨t.2,within _ t.1⟩
    have link (l) (a : x ∈ A l) : ∃ u ∈ B l, G.Adj x u := by
      obtain ⟨w,t,u⟩ := pair l k
      have ne : w ≠ x := fun e => miss (e ▸ u)
      obtain ⟨z,b,c⟩ := G.joined_neighbor (j l) a t ne
      refine ⟨z,⟨b,?_⟩,c⟩
      rintro (rfl : z = x)
      obtain ⟨e,r⟩ := c
      exact (G.forest_simple h).1 e (by rw [Loop,r];rfl)
    have conn (l) : G.Joined (B l) := by
      by_cases a : x ∈ A l
      swap
      · have same : B l = A l := by
          ext u
          by_cases e : u = x <;> simp [B,e,a]
        rw [same]
        exact j l
      obtain ⟨u,b,c⟩ := link l a
      apply G.joined_side (j l) (x := u) Set.diff_subset
      intro w t z q d e
      have eq : z = x := by_contra fun n => d ⟨q,n⟩
      subst z
      exact thin w (within _ t.1) u (within _ b.1) (G.adj_symm e) c
    have both (l t) : (B l ∩ B t).Nonempty := by
      obtain ⟨w,a,b⟩ := pair l t
      by_cases e : w = x
      · subst w
        obtain ⟨u,c,g⟩ := link _ a
        obtain ⟨z,d,f⟩ := link _ b
        obtain rfl := thin u (within _ c.1) z (within _ d.1) g f
        exact ⟨u,c,d⟩
      exact ⟨w,⟨a,e⟩,b,e⟩
    obtain ⟨u,t⟩ := ih _ (erase_ssubset m) B sub conn both
    exact ⟨u,Set.mem_iInter.mpr fun l => (Set.mem_iInter.mp t l).1⟩

theorem subtree_helly (h : G.Tree) (A : ι → Subgraph G.Inc)
    (trees : ∀ i, (G.restrict (A i)).Tree)
    (pair : ∀ i k, (A i).verts ∩ (A k).verts ≠ ∅) : (⋂ i, (A i).verts).Nonempty := by
  apply G.helly_on h.2 univ _ (fun _ _ _ => mem_univ _) _ (fun i k => Set.nonempty_iff_ne_empty.mpr (pair i k))
  intro i
  exact G.joined_of_reach (fun u : (A i).verts => u.val) (G.restrict (A i)).Adj
    Subtype.property (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (G.restrict_adj (A i)) (trees i).1

omit [Nonempty ι] in
theorem common_longest (h : G.Tree) :
    ∃ v, ∀ x y, ∀ p : G.Walk x y, p.Longest → v ∈ p.vertices := by
  let A := {q : Σ x y, G.Walk x y // q.2.2.Longest}
  let support := fun q : A => {v | v ∈ q.val.2.2.vertices}
  obtain ⟨x,y,p,m⟩ := Chain.maximum G.vertices G.step
  have l : p.Longest := ⟨p.simple_path (ends := G.ends) (fun _ _ _ r => r) m.1,
    fun _ _ q t => m.2 q (G.forest_trail h.2 q t.1)⟩
  haveI : Nonempty A := ⟨⟨⟨_,_,p⟩,l⟩⟩
  obtain ⟨v,b⟩ := G.helly_on h.2 univ support (fun _ _ _ => mem_univ _)
    (fun i => G.walk_joined i.val.2.2)
    (fun i k => G.longest_intersect h.1 _ _ i.property k.property)
  exact ⟨v,fun a c q t => Set.mem_iInter.mp b ⟨⟨a,c,q⟩,t⟩⟩

end Xu.UGraph
