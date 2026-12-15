import XuGraph.Chapter04.LevelDegree

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

def captures (A : Finset Arc) (W : Finset ℕ) (p : ℕ → ℕ) (e : Arc) :=
  ∃ x ∈ W, ∃ y ∈ W, edge x y ∈ A ∧ e = edge (p x) (p y)

structure Trace (A : Finset Arc) (W : Finset ℕ) (p : ℕ → ℕ) (t : List Arc) : Prop where
  unique : t.Nodup
  covers : ∀ e, e ∈ t ↔ captures A W p e

variable {ns : List ℕ} {t : List Arc}

theorem capture_insert (h : x ∉ W) (loop : edge x x ∉ A)
    (l : ∀ y ∈ W, i < p y) (e : Arc) :
    captures A (insert x W) (Function.update p x i) e ↔
      (∃ z ∈ (near A W x).image p, e = (i,z)) ∨ captures A W p e := by
  have q (y) (a : y ∈ W) : Function.update p x i y = p y :=
    Function.update_of_ne (fun r : y = x => h (r ▸ a)) _ _
  have r (y) (a : y ∈ W) : edge (Function.update p x i x) (Function.update p x i y) = (i,p y) := by
    simp only [edge,q y a,Function.update_self,min_eq_left (l y a).le,max_eq_right (l y a).le]
  constructor
  · rintro ⟨u,bu,v,cv,f,g⟩
    rcases mem_insert.mp bu with rfl|b <;> rcases mem_insert.mp cv with rfl|c
    · exact (loop f).elim
    · exact .inl ⟨p v,mem_image.mpr ⟨v,mem_filter.mpr ⟨c,f⟩,rfl⟩,g.trans (r v c)⟩
    · rw [edge_symm] at f
      rw [edge_symm] at g
      exact .inl ⟨p u,mem_image.mpr ⟨u,mem_filter.mpr ⟨b,f⟩,rfl⟩,g.trans (r u b)⟩
    rw [q u b,q v c] at g
    exact .inr ⟨u,b,v,c,f,g⟩
  rintro (⟨z,a,g⟩|⟨u,b,v,c,f,g⟩)
  · obtain ⟨v,b,rfl⟩ := mem_image.mp a
    obtain ⟨c,f⟩ := mem_filter.mp b
    exact ⟨x,mem_insert_self _ _,v,mem_insert_of_mem c,f,g.trans (r v c).symm⟩
  exact ⟨u,mem_insert_of_mem b,v,mem_insert_of_mem c,f,by rw [q u b,q v c,g]⟩

theorem Trace.add (z : Trace A W p t) (h : x ∉ W) (loop : edge x x ∉ A)
    (l : ∀ y ∈ W, i < p y)
    (nd : ns.Nodup) (a : ns.toFinset = (near A W x).image p) :
    Trace A (insert x W) (Function.update p x i) (ns.map (i,·) ++ t) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨nd.map (by intro u v e; exact congrArg Prod.snd e),z.unique,?_⟩
    intro u b v c
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp b
    obtain ⟨y,f,k,g,_,rfl⟩ := (z.covers _).mp c
    have w1 := l y f
    have w2 := l k g
    simp only [edge,ne_eq,Prod.mk.injEq]
    omega
  intro e
  rw [List.mem_append,z.covers,capture_insert h loop l,← a]
  simp only [List.mem_map,List.mem_toFinset]
  grind

theorem lowerLabel (s : separate gs) (o : arranged p (i+1) gs) :
    ∀ y ∈ pool gs, i < p y := by
  intro y u
  have v := mem_image_of_mem p u
  rw [completeImage o s,mem_Ico] at v
  exact v.1

theorem reinstate (hx : x ∈ s) (dis : Disjoint s (pool gs))
    (e : arranged p (i+1) (block d (s.erase x) ++ gs)) :
    arranged (Function.update p x i) i ((d,s)::gs) := by
  have a : x ∉ pool (block d (s.erase x) ++ gs) := by
    simp only [pool_append,pool_block,mem_union,mem_erase,ne_eq,not_true_eq_false,
      false_and,false_or]
    exact disjoint_left.mp dis hx
  have u := e.eqOn (q := Function.update p x i) (fun y m =>
    (Function.update_of_ne (fun q : y = x => a (q ▸ m)) _ _).symm)
  rw [arrange_block] at u
  have k : i+1+#(s.erase x) = i+#s := by have := card_erase_add_one hx; omega
  rw [k] at u
  refine ⟨?_,u.2⟩
  conv => lhs; arg 2; rw [← insert_erase hx]
  rw [image_insert,Function.update_self,u.1]
  have t := card_pos.mpr (show s.Nonempty from ⟨x,hx⟩)
  ext j
  simp only [mem_insert,mem_Ico]
  omega

end Xu.Tiling.LevelSearch.Reduced
