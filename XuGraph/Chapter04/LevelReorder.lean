import XuGraph.Chapter04.LevelTrace

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

theorem near_cut (A : Finset Arc) {W T : Finset ℕ} (s : W ⊆ T) (x : ℕ) :
    W ∩ near A T x = near A W x := by
  ext y
  simp only [near,mem_inter,mem_filter]
  exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,s a.1,a.2⟩⟩

theorem pool_erase (d : ℕ) (s : Finset ℕ) (x) (gs : List Cell) (p : x ∉ pool gs) :
    pool (block d (s.erase x) ++ gs) = (s ∪ pool gs).erase x := by
  rw [pool_append,pool_block]
  ext v
  simp only [mem_union,mem_erase]
  grind

theorem fill_complete (f : ∀ x, edge x x ∉ A) (s : separate gs) (l : #(pool gs) = n)
    (w : degrees A (pool gs) gs) (i : ℕ) :
    ∃ t ∈ fill n i (shape gs), ∃ p, arranged p i gs ∧ Trace A (pool gs) p t := by
  induction n generalizing gs i with
  | zero =>
    have h := card_eq_zero.mp l
    cases gs with
    | nil =>
      refine ⟨[],List.mem_singleton_self _,id,trivial,by constructor <;> simp [captures,pool]⟩
    | cons g gs =>
      rw [pool] at h
      rw [separate] at s
      obtain ⟨x,k⟩ := s.1
      exact (notMem_empty x (h ▸ (mem_union_left (pool gs) k))).elim
  | succ n ih =>
    cases gs with
    | nil => simp [pool] at l
    | cons g gs =>
      obtain ⟨d,b⟩ := g
      rw [separate] at s
      obtain ⟨x,k⟩ := s.1
      let W := b ∪ pool gs
      let tail := block d (b.erase x) ++ gs
      let c := near A (W.erase x) x
      let next := refineBy c tail
      have a := disjoint_left.mp s.2.1 k
      have mem : x ∈ W := mem_union_left _ k
      have eq : pool tail = W.erase x := pool_erase _ _ _ _ a
      have e : pool next = W.erase x := (pool_refine _ _).trans eq
      have card : #W = n+1 := l
      have count : #(pool next) = n := by rw [e,card_erase_of_mem mem,card,Nat.add_sub_cancel]
      have sep : separate tail := add_block.mpr ⟨s.2.1.mono_left (erase_subset _ _),s.2.2⟩
      have good := separate_refine sep c
      rw [pool,degrees_cons] at w
      have prev : degrees A W tail :=
        degrees_block.mpr ⟨fun y m => w.1 y (mem_erase.mp m).2,w.2⟩
      have sub := Subset.refl (W.erase x)
      have rem : pool tail ⊆ W.erase x := eq.le
      have cur := prev.step mem rem
      have feas := prev.feasible mem card rem sep f
      have eqn : pool tail ∩ c = c := by rw [eq];exact near_cut _ sub _
      have dc : #c = d := by
        unfold c near
        rw [filter_erase,erase_eq_of_notMem (show x ∉ W.filter (fun y => edge x y ∈ A) from fun v => f x (mem_filter.mp v).2)]
        exact w.1 x k
      obtain ⟨ns,r,nd,_,keys⟩ := divide_exists sep feas (i+1)
      change (ns,shape next) ∈ divide n (i+1) #(pool tail ∩ c) (shape tail) at r
      rw [eqn,dc] at r
      have z : degrees A (pool next) next := by rw [e];exact cur
      obtain ⟨t,m,p,q,tr⟩ := ih good count z (i+1)
      obtain ⟨key,nsset⟩ := keys p q
      change ns.toFinset = (pool tail ∩ c).image p at nsset
      rw [eqn] at nsset
      refine ⟨ns.map (i,·) ++ t,?_,Function.update p x i,reinstate k s.2.1 key,?_⟩
      · change _ ∈ fill (n+1) i ((d,#b)::shape gs)
        rw [fill]
        have u : shape tail = seg d (#b-1) ++ shape gs := by
          simp only [tail,shape_append,shape_block,card_erase_of_mem k]
        rw [← u]
        exact List.mem_flatMap.mpr ⟨_,r,List.mem_map.mpr ⟨_,m,rfl⟩⟩
      have lo := lowerLabel good q
      rw [e] at lo tr
      have rt := tr.add (notMem_erase _ _) (f x) lo nd nsset
      rw [insert_erase mem] at rt
      exact rt


end Xu.Tiling.LevelSearch.Reduced
