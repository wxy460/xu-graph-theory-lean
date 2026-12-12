import XuGraph.Chapter02.LeafPaths
import XuGraph.Chapter01.EulerEndpoints

namespace Xu.UGraph
open Finset
variable {V E : Type*} {x y : V} (G : UGraph V E) [Fintype V] [DecidableEq V]

theorem forest_endpoint [Fintype E] (h : G.Forest) (p : G.Walk x y)
    (hm : p.MaximalLength) (pos : 0 < p.length) : G.degree x = 1 := by
  classical
  rw [← G.lastSet_card (G.forest_simple h),card_eq_one]
  cases p with
  | nil => exact (Nat.lt_irrefl _ pos).elim
  | @cons x z y e a q =>
    refine ⟨z,Finset.ext fun v => ?_⟩
    rw [mem_singleton]
    constructor
    · intro m
      obtain ⟨i,s⟩ := (mem_filter.mp m).2
      obtain rfl : e = i := Option.some.inj (G.first_neighbor h _ hm s)
      rcases Sym2.eq_iff.mp (s.symm.trans a) with ⟨_,eq⟩|⟨l,g⟩
      · exact eq
      exact g.trans l
    rintro rfl
    exact mem_filter.mpr ⟨mem_univ _,e,a⟩

theorem forest_leaf_path [Fintype E] [Nonempty E] (h : G.Forest) :
    ∃ x y, ∃ p : G.Walk x y, p.Simple ∧ x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨⟨a,b⟩,m⟩ := Sym2.mk_surjective (G.ends e)
  change s(a,b) = G.ends e at m
  let w : G.Walk a b := .cons e m.symm (.nil _)
  have simple := G.forest_trail h w (List.nodup_singleton e)
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices G.step
  have pos : 0 < p.length := hm.2 _ simple
  have sym : ∀ ⦃i u v⦄, G.step i u v → G.step i v u := fun _ _ _ r => r.trans (Sym2.eq_swap ..)
  refine ⟨x,y,p,hm.1,p.simple_endpoints hm.1 pos,G.forest_endpoint h p hm pos,
    G.forest_endpoint h _ (p.reverse_max sym hm) ?_⟩
  rw [Chain.length,Chain.reverse_edges,List.length_reverse]
  exact pos

def oddOn (F : Finset E) := univ.filter fun v => Odd (G.degreeOn F v)

omit [Fintype V] in
theorem degree_restrict_edges (F : Finset E) (v : V) :
    G.degreeOn F v = (G.onEdges F).degree v :=
  sum_subtype F (p := fun a => a ∈ F) (fun _ => Iff.rfl) (fun e => multiplicity v (G.ends e))

variable [DecidableEq E] {F : Finset E}

theorem remove_leaf_path (p : G.Walk x y) (tr : p.Trail) (sub : p.edges.toFinset ⊆ F)
    (n : x ≠ y) (a : G.degreeOn F x = 1) (b : G.degreeOn F y = 1) :
    (G.oddOn (F \ p.edges.toFinset)).card + 2 = (G.oddOn F).card := by
  have eq : G.oddOn (F \ p.edges.toFinset) = G.oddOn F \ {x,y} := by
    ext v
    have sum : G.degreeOn (F \ p.edges.toFinset) v +
        p.edgeSum (fun e => multiplicity v (G.ends e)) = G.degreeOn F v := by
      have eq := sum_sdiff (f := fun e => multiplicity v (G.ends e)) sub
      rw [List.sum_toFinset _ tr] at eq
      exact eq
    have count := G.walk_incidence_count p v
    simp only [oddOn,mem_filter,mem_univ,true_and,mem_sdiff,mem_insert,mem_singleton,Nat.odd_iff]
    by_cases u : v = x
    · subst v
      simp [n.symm] at count
      simp
      omega
    by_cases w : v = y
    · subst v
      simp [n] at count
      simp
      omega
    simp [Ne.symm u,Ne.symm w] at count
    simp [u,w]
    omega
  have sub' : ({x,y} : Finset V) ⊆ G.oddOn F := by
    intro v m
    rcases mem_insert.mp m with rfl|m
    · simp [oddOn,a]
    obtain rfl := mem_singleton.mp m
    simp [oddOn,b]
  rw [eq,← card_pair n,card_sdiff_add_card_eq_card sub']

theorem partition_forest (h : (G.onEdges F).Forest) :
    ∃ paths : List (List E), 2 * paths.length = (G.oddOn F).card ∧ paths.flatten.Nodup ∧
      (∀ e, e ∈ paths.flatten ↔ e ∈ F) ∧
      ∀ l ∈ paths, ∃ u v, ∃ w : G.Walk u v, w.Simple ∧ u ≠ v ∧ w.edges = l := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases ne : F.Nonempty
    · haveI : Nonempty ↥F := ne.to_subtype
      obtain ⟨a,b,q,nd,n,one,two⟩ := (G.onEdges F).forest_leaf_path h
      obtain ⟨p,vs,es⟩ := G.restore_edges q
      have simple : p.Simple := by rw [Chain.Simple,vs];exact nd
      have tr := (p.simple_path (ends := G.ends) (fun _ _ _ r => r) simple).1
      let S := p.edges.toFinset
      have sub : S ⊆ F := by
        intro e m
        rw [show S = p.edges.toFinset from rfl,List.mem_toFinset,es,List.mem_map] at m
        obtain ⟨i,_,rfl⟩ := m
        exact i.property
      have lt : F \ S ⊂ F := by
        have pos : 0 < p.length := Nat.pos_of_ne_zero fun e => n (p.zero_endpoints e)
        obtain ⟨i,m⟩ := card_pos.mp
          (show 0 < S.card by rw [List.toFinset_card_of_nodup tr];exact pos)
        exact ⟨sdiff_subset,fun k => (mem_sdiff.mp (k (sub m))).2 m⟩
      obtain ⟨L,num,t,m,all⟩ := ih _ lt (G.forest_mono h sdiff_subset)
      have eq := G.remove_leaf_path p tr sub n ((G.degree_restrict_edges F _).trans one)
        ((G.degree_restrict_edges F _).trans two)
      refine ⟨p.edges :: L,?_,?_,?_,?_⟩
      · rw [List.length_cons,Nat.mul_succ,num]
        exact eq
      · rw [List.flatten_cons,List.nodup_append']
        exact ⟨tr,t,List.disjoint_left.mpr fun i u v =>
          (mem_sdiff.mp ((m i).mp v)).2 (List.mem_toFinset.mpr u)⟩
      · intro i
        rw [List.flatten_cons,List.mem_append,m,mem_sdiff]
        change i ∈ p.edges ∨ i ∈ F ∧ i ∉ p.edges.toFinset ↔ _
        rw [List.mem_toFinset]
        exact ⟨fun z => z.elim (fun u => sub (List.mem_toFinset.mpr u)) And.left,
          fun z => or_iff_not_imp_left.mpr fun u => ⟨z,u⟩⟩
      intro l u
      rcases List.mem_cons.mp u with rfl|u
      · exact ⟨a,b,p,simple,n,rfl⟩
      exact all _ u
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨[],by simp [oddOn,degreeOn]⟩

omit [DecidableEq E] in
theorem forest_paths [Fintype E] {k : ℕ} (h : G.Forest) (n : G.oddVertices.card = 2*k) :
    ∃ paths : List (List E), paths.length = k ∧ paths.flatten.Nodup ∧
      (∀ e, e ∈ paths.flatten) ∧
      ∀ l ∈ paths, ∃ u v, ∃ w : G.Walk u v, w.Simple ∧ u ≠ v ∧ w.edges = l := by
  classical
  have hu : (G.onEdges univ).Forest := by
    rw [G.forest_on_iff]
    intro e _
    obtain ⟨S,eq⟩ := G.forest_iff_essential.mp h e
    exact ⟨S,fun i _ => by rw [eq,Set.mem_singleton_iff]⟩
  obtain ⟨L,count,t,m,a⟩ := G.partition_forest hu
  change 2 * L.length = G.oddVertices.card at count
  exact ⟨L,by omega,t,fun e => (m e).mpr (mem_univ _),a⟩

end Xu.UGraph
