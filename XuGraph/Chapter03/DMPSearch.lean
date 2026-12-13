import XuGraph.Chapter03.DMPFrontier

namespace Xu.DMP
variable {L : List Edge} {W : List Route} {p q T : Route} {x y z k : ℕ}

structure Search (L : List Edge) (x : ℕ) (T : Route) (W : List Route) : Prop where
  base : Known W x
  avoids : ∀ t ∈ T, ¬Known W t
  list : ∀ q ∈ W, (∃ l, q = l ++ [x]) ∧ q.Nodup ∧ links q ⊆ graphSet L ∧ ∀ y ∈ q, Known W y

theorem Search.next (a : Search L x T W) (f : Front L x T) :
    ∃ y l, grow L W = some (arc y l x) ∧ (arc y l x).Nodup ∧
      links (arc y l x) ⊆ graphSet L ∧ (∀ v ∈ l, v ∉ T) ∧
      (pending (arc y l x :: W) L).length < (pending W L).length ∧
      (y ∉ T → Search L x T (arc y l x :: W)) := by
  obtain ⟨u,v,i,j,m⟩ := f (Known W) a.base a.avoids
  obtain ⟨b,y,q,g,t,h,n,k⟩ := grown (one_succeeds m i j)
  obtain ⟨⟨l,e⟩,d,r,z⟩ := a.list q t
  have s : (y :: q).Nodup := List.nodup_cons.mpr ⟨fun m => n (z _ m),d⟩
  have k1 : links (y :: q) ⊆ graphSet L := by
    obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp h
    intro e u
    rcases List.mem_cons.mp (show e ∈ edge y b :: chain (b :: w) from u) with rfl|m
    · exact k
    exact r m
  have h1 := spent ⟨q,t,h⟩ n k q
  subst q
  refine ⟨y,l,g,s,k1,fun v i j => a.avoids v j (z _ (List.mem_append_left _ i)),h1,?_⟩
  intro o
  refine ⟨known_cons.mpr (.inr a.base),fun t v r => ?_,?_⟩
  · exact (known_cons.mp r).elim (fun e => o (e ▸ v)) (a.avoids _ v)
  intro q t1
  rcases List.mem_cons.mp t1 with rfl|t1
  · exact ⟨⟨y :: l,rfl⟩,s,k1,fun v m => known_cons.mpr ((List.mem_cons.mp m).imp_right (z v))⟩
  obtain ⟨b1,b2,b3,b4⟩ := a.list q t1
  exact ⟨b1,b2,b3,fun v u => known_cons.mpr (.inr (b4 _ u))⟩

theorem Search.success (a : Search L x T W) (f : Front L x T) (b : (pending W L).length ≤ k) :
    ∃ l y, explore L T W k = some (arc x l y) ∧ y ∈ T ∧ (arc x l y).Nodup ∧
      links (arc x l y) ⊆ graphSet L ∧ ∀ v ∈ l, v ∉ T := by
  induction k generalizing W with
  | zero =>
    obtain ⟨_,_,_,_,_,_,h,_⟩ := a.next f
    omega
  | succ k ih =>
    obtain ⟨y,l,g,d,u,o,v,m⟩ := a.next f
    have s : explore L T W (k+1) = if y ∈ T then some (arc y l x).reverse
        else explore L T (arc y l x :: W) k := by
      simp [explore,g,arc]
    rw [s];split
    · rw [arc.rev]
      refine ⟨l.reverse,y,rfl,by assumption,?_,?_,?_⟩
      · rw [← arc.rev];exact List.nodup_reverse.mpr d
      · rw [links_rev];exact u
      exact fun _ i => o _ (List.mem_reverse.mp i)
    exact ih (m (by assumption)) (by omega)

theorem explore_ok (f : Front L x T) (d : x ∉ T) (a : L.length ≤ k) :
    ∃ l y, explore L T [[x]] k = some (arc x l y) ∧ y ∈ T ∧ (arc x l y).Nodup ∧
      links (arc x l y) ⊆ graphSet L ∧ ∀ v ∈ l, v ∉ T := by
  have h : Search L x T [[x]] := by
    refine ⟨⟨[x],by simp,rfl⟩,?_,?_⟩
    · intro v u m
      have k : v = x := by simpa [Known,eq_comm] using m
      exact d (k ▸ u)
    intro q l
    rw [List.mem_singleton.mp l]
    exact ⟨⟨[],rfl⟩,by simp,by simp [links,chain],by simp [Known]⟩
  exact h.success f ((List.length_filter_le _ _).trans a)

end Xu.DMP
