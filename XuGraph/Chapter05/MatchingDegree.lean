import XuGraph.Chapter05.Konig

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S T : Set V} {x : V} {k n : ℕ}

theorem empty_numbers [Finite E] [Finite V] [IsEmpty E] (G : UGraph V E) :
    G.matchNumber = 0 ∧ G.coverNumber = 0 := by
  have no (M : Set E) : ¬ G.Matching M := by
    rintro ⟨_,⟨e,_⟩,_⟩
    exact isEmptyElim e
  have nc (T) : ¬ G.VertexCover T := by
    rintro ⟨_,⟨e⟩,_⟩
    exact isEmptyElim e
  simp [matchNumber,coverNumber,no,nc]

theorem Bipartite.konig [Finite V] [Finite E] (a : G.Bipartite) :
    G.matchNumber = G.coverNumber := by
  cases isEmpty_or_nonempty E with
  | inl h => exact (G.empty_numbers.1.trans G.empty_numbers.2.symm)
  | inr h =>
    obtain ⟨p,b⟩ := a
    exact (Sides.ofPart b).konig

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem adjacent_count (h : G.Simple) (x : V) : {y | G.Adj x y}.ncard = G.degree x := by
  classical
  rw [G.simple_degree h,← SimpleGraph.card_neighborFinset_eq_degree,← ncard_coe_finset]
  apply congrArg Set.ncard
  ext y
  rw [Finset.mem_coe,SimpleGraph.mem_neighborFinset]
  rfl

open scoped Classical in
theorem Hits.count (c : G.Hits T) :
    G.size ≤ ∑ x ∈ T.toFinset, G.degree x := by
  classical
  choose f m g using c
  have sub : Finset.univ ⊆ T.toFinset.biUnion G.incidentEdges := by
    intro e _
    exact Finset.mem_biUnion.mpr ⟨_,mem_toFinset.mpr (m e),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,g e⟩⟩
  have b := (Finset.card_le_card sub).trans (Finset.card_biUnion_le)
  rw [Finset.card_univ] at b
  refine b.trans (Finset.sum_le_sum fun x _ => ?_)
  rw [incidentEdges,Finset.card_filter,degree]
  refine Finset.sum_le_sum fun e _ => ?_
  split
  · rename_i h
    obtain ⟨y,m⟩ := Sym2.mem_iff_exists.mp h
    simp [m,multiplicity]
  exact Nat.zero_le _

theorem Hits.estimate (c : G.Hits T) (h : ∀ x ∈ T, G.degree x ≤ k) :
    G.size ≤ T.ncard * k := by
  classical
  have d := c.count.trans (Finset.sum_le_card_nsmul _ _ k
    (fun x m => h x (mem_toFinset.mp m)))
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simpa only [Set.toFinset_card,nsmul_eq_mul] using d

namespace Sides
variable (B : G.Sides)

include B in
theorem regular_perfect (a : 0 < k) (r : G.Regular k) : ∃ M, G.PerfectMatching M := by
  obtain ⟨M,T,m,c,e,_⟩ := B.from_menger
  have b := c.estimate (k := k) fun x _ => (r x).le
  have u := G.regular_count r
  have t : Nat.card V ≤ 2*M.ncard := by
    rw [Nat.card_eq_fintype_card,e]
    apply Nat.le_of_mul_le_mul_right _ a
    rw [← show G.order = Fintype.card V from rfl,u,mul_assoc]
    exact Nat.mul_le_mul_left _ b
  haveI := G.vertices
  have l := Nat.card_pos (α := V)
  have o : 0 < M.ncard := by omega
  have h := m.matching B.no_loops ((ncard_pos (Set.toFinite _)).mp o)
  exact ⟨_,h.perfect_iff.mpr (le_antisymm h.bound t)⟩

theorem degrees_into (g : G.Simple) (s : S ⊆ B.X) (v : x ∈ S) :
    G.degree x ≤ (G.neighbors S).ncard := by
  rw [← adjacent_count g]
  exact ncard_le_ncard (fun _ d => B.neighbor s v d)

theorem degrees_outside (g : G.Simple) (s : S ⊆ B.X) (m : x ∈ B.Y) (w : x ∉ G.neighbors S) :
    G.degree x ≤ (B.X \ S).ncard := by
  rw [← adjacent_count g]
  refine ncard_le_ncard fun v a => ⟨B.flip.opposite m a,fun e => ?_⟩
  exact w (B.neighbor s e (G.adj_symm a))

omit [Fintype E] [DecidableEq V] in
theorem deficit (s : S ⊆ B.X) (b : B.X.ncard = B.Y.ncard)
    (n : (G.neighbors S).ncard < S.ncard) :
    S.Nonempty ∧ ∃ y ∈ B.Y, y ∉ G.neighbors S := by
  refine ⟨(ncard_pos (Set.toFinite _)).mp (by omega),?_⟩
  by_contra! f
  have l := ncard_le_ncard (show B.Y ⊆ G.neighbors S from fun y a => f y a)
  have k := ncard_le_ncard s
  omega

theorem dense_perfect (g : G.Simple) (a : B.X.ncard = n) (b : B.Y.ncard = n)
    (h : n ≤ 2*G.minDegree) : ∃ M, G.PerfectMatching M := by
  refine B.marriage.mpr ⟨a.trans b.symm,fun S s => ?_⟩
  by_contra! c
  obtain ⟨⟨x,i⟩,y,m,v⟩ := B.deficit s (a.trans b.symm) c
  have u (x : V) : G.minDegree ≤ G.degree x := Finset.inf'_le G.degree (Finset.mem_univ x)
  have j := B.degrees_into g s i
  have r := B.degrees_outside g s m v
  have e := ncard_diff_add_ncard_of_subset s
  have := u x
  have := u y
  omega

theorem degree_bound (g : G.Simple) (a : B.X.ncard = n) (b : B.Y.ncard = n) (x : V) :
    G.degree x ≤ n := by
  rw [← adjacent_count g]
  rcases B.total x with m|m
  · exact (ncard_le_ncard (show {y | G.Adj x y} ⊆ B.Y from fun _ h => B.opposite m h)).trans_eq b
  exact (ncard_le_ncard (show {y | G.Adj x y} ⊆ B.X from fun _ h => B.flip.opposite m h)).trans_eq a

theorem edge_bound (g : G.Simple) (a : B.X.ncard = n) (b : B.Y.ncard = n)
    (s : 0 < k) (l : (k-1)*n < G.size) : k ≤ G.matchNumber := by
  haveI : Nonempty E := Fintype.card_pos_iff.mp (by exact (Nat.zero_le _).trans_lt l)
  obtain ⟨T,m⟩ := minimum_cover_exists B.no_loops
  have h : G.Hits T := m.1.2.2.2
  have u := h.estimate fun x _ => B.degree_bound g a b x
  rw [B.konig,m.number]
  by_contra! y
  exact l.not_ge (u.trans (Nat.mul_le_mul_right _ (by omega)))

omit [DecidableEq V] in
theorem divided_edges (g : G.Simple) (s : S ⊆ B.X) :
    G.size ≤ S.ncard * (G.neighbors S).ncard + (B.X \ S).ncard * B.Y.ncard := by
  let f := fun e => (B.L e,B.R e)
  have i : Function.Injective f := by
    intro e a h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    exact g.2 (by rw [B.ends e,B.ends a,l,r])
  let U := S ×ˢ G.neighbors S
  let W := (B.X \ S) ×ˢ B.Y
  have sub : range f ⊆ U ∪ W := by
    rintro _ ⟨e,rfl⟩
    by_cases h : B.L e ∈ S
    · exact .inl ⟨h,B.neighbor s h ⟨e,B.ends e⟩⟩
    exact .inr ⟨⟨B.left e,h⟩,B.right e⟩
  have d := (ncard_le_ncard sub).trans (ncard_union_le U W)
  rwa [ncard_range_of_injective i,Nat.card_eq_fintype_card,ncard_prod,ncard_prod] at d

theorem edge_perfect (g : G.Simple) (a : B.X.ncard = n) (b : B.Y.ncard = n)
    (h : 1 ≤ G.minDegree) (m : n^2 - n ≤ G.size) : ∃ M, G.PerfectMatching M := by
  refine B.marriage.mpr ⟨a.trans b.symm,fun S s => ?_⟩
  by_contra! c
  obtain ⟨⟨x,i⟩,y,p,v⟩ := B.deficit s (a.trans b.symm) c
  have u (x : V) : G.minDegree ≤ G.degree x := Finset.inf'_le G.degree (Finset.mem_univ x)
  have j := (h.trans (u x)).trans (B.degrees_into g s i)
  have r := (h.trans (u y)).trans (B.degrees_outside g s p v)
  have z := B.divided_edges g s
  rw [b] at z
  have e := ncard_diff_add_ncard_of_subset s
  have w : 1 < S.ncard := by omega
  have f : S.ncard < n := by omega
  have d : n^2 ≤ G.size+n := by omega
  have l := Nat.mul_le_mul_left S.ncard (show (G.neighbors S).ncard+1 ≤ S.ncard from c)
  nlinarith [congrArg (· * n) (e.trans a),
    show n + S.ncard * S.ncard < n * S.ncard + S.ncard by
      have o := Nat.mul_lt_mul_of_pos_right f (show 0 < S.ncard-1 by omega)
      rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at o
      have z := Nat.le_mul_of_pos_right S.ncard (show 0 < S.ncard by omega)
      have y := Nat.le_mul_of_pos_right n (show 0 < S.ncard by omega)
      omega]

omit [DecidableEq V] in
theorem ore_deficit {M : Set E} (m : G.MaximumMatching M) :
    IsGreatest {r | ∃ S ⊆ B.X, S.ncard - (G.neighbors S).ncard = r} (B.X.ncard-M.ncard) := by
  have bound (S : Set V) (s : S ⊆ B.X) :
      S.ncard - (G.neighbors S).ncard ≤ B.X.ncard - M.ncard := by
    have r := (m.1.free.weak (B.mixed S s)).trans (ncard_union_le _ _)
    have k := ncard_diff_add_ncard_of_subset s
    omega
  obtain ⟨N,T,f,t,e,_⟩ := B.from_menger
  have a := m.1.free.weak t
  have b := B.missing t
  have j := ncard_le_ncard b
  have l := ncard_inter_add_ncard_diff_eq_ncard B.X T
  rw [inter_comm] at l
  have u := ncard_inter_add_ncard_diff_eq_ncard T B.X
  have eq : N.ncard = M.ncard := by
    refine le_antisymm (m.2 _ (f.matching B.no_loops ?_)) (by omega)
    have z := (ncard_pos (Set.toFinite _)).mpr m.1.2.1
    exact (ncard_pos (Set.toFinite _)).mp (by omega)
  exact ⟨⟨B.X \ T,diff_subset,le_antisymm (bound _ diff_subset) (by omega)⟩,
    by rintro _ ⟨S,s,rfl⟩;exact bound S s⟩

end Sides
end
end Xu.UGraph
