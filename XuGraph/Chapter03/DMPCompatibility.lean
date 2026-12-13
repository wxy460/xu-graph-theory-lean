import XuGraph.Chapter03.DMPOrder

namespace Xu.DMP
open Set List
variable {r s t : Route} {X Y Z A B P : Set ℕ} {a b c d x y : ℕ}

def Few (X Y : Set ℕ) :=
  ∀ a b c, a ∈ X → b ∈ X → c ∈ X → a ∈ Y → b ∈ Y → c ∈ Y → a ≠ b → a ≠ c → b ≠ c → False

structure Compatible (r : Route) (X Y : Set ℕ) : Prop where
  apart : ∀ a b c d, a ∈ X → b ∈ X → c ∈ Y → d ∈ Y → ¬ cross r a b c d
  few : Few X Y

theorem Compatible.symm (k : Compatible r X Y) : Compatible r Y X :=
  ⟨fun a b c d i j p q e => k.apart c d a b p q i j (cross.swap.mp e),
    fun a b c i j m p q t => k.few a b c p q t i j m⟩

theorem Compatible.mono (k : Compatible r X Y) (i : A ⊆ X) (j : B ⊆ Y) : Compatible r A B :=
  ⟨fun a b c d h l m n => k.apart a b c d (i h) (i l) (j m) (j n),
    fun a b c h l m n p q => k.few a b c (i h) (i l) (i m) (j n) (j p) (j q)⟩

def Agreement (r s : Route) :=
  ∀ ⦃a b c d⦄, a ∈ nodes r → b ∈ nodes r → c ∈ nodes r → d ∈ nodes r →
    a ∈ nodes s → b ∈ nodes s → c ∈ nodes s → d ∈ nodes s →
    (cross r a b c d ↔ cross s a b c d)

theorem Agreement.symm (g : Agreement r s) : Agreement s r :=
  fun _ _ _ _ i j p q v w l h => (g v w l h i j p q).symm

theorem Agreement.trans (g : Agreement r s) (k : Agreement s t)
    (m : nodes r ∩ nodes t ⊆ nodes s) : Agreement r t :=
  fun _ _ _ _ i j p q v w l h =>
    (g i j p q (m ⟨i,v⟩) (m ⟨j,w⟩) (m ⟨p,l⟩) (m ⟨q,h⟩)).trans
      (k (m ⟨i,v⟩) (m ⟨j,w⟩) (m ⟨p,l⟩) (m ⟨q,h⟩) v w l h)

theorem Agreement.rot (u : r ~r s) (n : r.Nodup) : Agreement r s :=
  fun _ _ _ _ i j p q _ _ _ _ => cross.rotate u n i j p q

theorem Agreement.rev (n : r.Nodup) : Agreement r r.reverse :=
  fun _ _ _ _ i j p q _ _ _ _ => (cross.reverse n i j p q).symm

theorem Agreement.same (m : nodes r ∩ nodes s ⊆ nodes t)
    (q : ∃ l h, r = t ++ l ∧ s = t ++ h) : Agreement r s := by
  obtain ⟨l,h,rfl,rfl⟩ := q
  intro a b c d i j p q v w u z
  exact (cross.append l (m ⟨i,v⟩) (m ⟨j,w⟩) (m ⟨p,u⟩) (m ⟨q,z⟩)).trans
    (cross.append h (m ⟨i,v⟩) (m ⟨j,w⟩) (m ⟨p,u⟩) (m ⟨q,z⟩)).symm

theorem Compatible.change (k : Compatible r X Y) (g : Agreement r s)
    (i : X ⊆ nodes r) (j : Y ⊆ nodes r) (p : X ⊆ nodes s) (q : Y ⊆ nodes s) :
    Compatible s X Y :=
  ⟨fun a b c d u v w z e => k.apart a b c d u v w z
    ((g (i u) (i v) (j w) (j z) (p u) (p v) (q w) (q z)).mpr e),k.few⟩

structure Divide (r : Route) (x y : ℕ) (A B : Set ℕ) : Prop where
  cover : nodes r = A ∪ B
  common : A ∩ B = {x,y}
  ne : x ≠ y
  good : Compatible r A B
  separates : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → cross r x y a b

theorem Divide.swap (h : Divide r x y A B) : Divide r x y B A :=
  ⟨h.cover.trans (union_comm _ _),(inter_comm _ _).trans h.common,h.ne,h.good.symm,
    fun a i u b j v => cross.right.mp (h.separates b j v a i u)⟩

theorem Divide.poles (h : Divide r x y A B) : (x ∈ A ∧ x ∈ B) ∧ y ∈ A ∧ y ∈ B := by
  change x ∈ A ∩ B ∧ y ∈ A ∩ B
  simp [h.common]

theorem Divide.fit (h : Divide r x y A B) (k : Compatible r X Y)
    (p : x ∈ X) (q : y ∈ X) (v : Y ⊆ nodes r) : Y ⊆ A ∨ Y ⊆ B := by
  rw [h.cover] at v
  by_contra! w
  obtain ⟨a,u,i⟩ := Set.not_subset.mp w.1
  obtain ⟨b,t,j⟩ := Set.not_subset.mp w.2
  exact k.apart _ _ _ _ p q t u (h.separates _ ((v t).resolve_right j) j _ ((v u).resolve_left i) i)

theorem Divide.meet (h : Divide r x y A B) (k : Compatible r X Y)
    (p : x ∈ X) (q : y ∈ X) (u : x ∈ Y) (v : y ∈ Y)
    (i : a ∈ X) (j : a ∈ A) (w : a ∉ B)
    (l : b ∈ Y) (m : b ∈ A) (z : b ∉ B) : False := by
  obtain ⟨⟨_,o⟩,_,t⟩ := h.poles
  have xa : x ≠ a := fun e => w (e ▸ o)
  have xb : x ≠ b := fun e => z (e ▸ o)
  have ya : y ≠ a := fun e => w (e ▸ t)
  have yb : y ≠ b := fun e => z (e ▸ t)
  have ab : a ≠ b := fun e => k.few x y a p q i u v (e.symm ▸ l) h.ne xa ya
  have s : A ⊆ nodes r := by rw [h.cover];exact subset_union_left
  rcases alternatives (s h.poles.1.1) (s h.poles.2.1) (s j) (s m) h.ne ab xa xb ya yb with e|e|e
  · exact h.good.apart a b x y j m o t (cross.swap.mp e)
  · exact k.apart _ _ _ _ p i v l e
  exact k.apart _ _ _ _ q i u l (cross.swap.mp e)

def Kept (x y : ℕ) (A X Y : Set ℕ) :=
  Y ⊆ A ∧ (x ∈ Y → y ∈ Y → X ∩ A ⊆ {x,y})

theorem Divide.allocate (h : Divide r x y A B) (k : Compatible r X Y)
    (p : x ∈ X) (q : y ∈ X) (v : Y ⊆ nodes r) (s : X ⊆ nodes r) :
    Kept x y A X Y ∨ Kept x y B X Y := by
  have f := h.fit k p q v
  by_cases z : x ∈ Y ∧ y ∈ Y
  · have w {A B : Set ℕ} (d : Divide r x y A B) (m : ¬ Y ⊆ B) : Kept x y A X Y := by
      refine ⟨(d.fit k p q v).resolve_right m,fun _ _ a i => ?_⟩
      rw [← d.common]
      refine ⟨i.2,by_contra fun j => ?_⟩
      obtain ⟨b,t,u⟩ := Set.not_subset.mp m
      exact d.meet k p q z.1 z.2 i.1 i.2 j t ((d.fit k p q v).resolve_right m t) u
    by_cases m : Y ⊆ B
    · by_cases n : Y ⊆ A
      · rcases h.fit k.symm z.1 z.2 s with g|g
        · exact .inr ⟨m,fun _ _ => by rw [← h.common];exact fun a i => ⟨g i.1,i.2⟩⟩
        exact .inl ⟨n,fun _ _ => by rw [← h.common];exact fun a i => ⟨i.2,g i.1⟩⟩
      exact .inr (w h.swap n)
    exact .inl (w h m)
  exact f.imp (fun u => ⟨u,fun a b => (z ⟨a,b⟩).elim⟩) (fun u => ⟨u,fun a b => (z ⟨a,b⟩).elim⟩)

theorem Divide.retain (d : Divide s x y A P) (g : Agreement r s)
    (old : A ⊆ nodes r) (p : x ∈ X) (q : y ∈ X)
    (k : Compatible r X Y) (h : Kept x y A X Y)
    (u : Z ⊆ X ∩ A ∪ P) : Compatible s Z Y := by
  have sub : A ⊆ nodes s := by rw [d.cover];exact subset_union_left
  have prev : Compatible s (X ∩ A) Y :=
    (k.mono inter_subset_left (Set.Subset.refl _)).change g
      (inter_subset_right.trans old) (h.1.trans old) (inter_subset_right.trans sub) (h.1.trans sub)
  have pins : ({x,y} : Set ℕ) ⊆ X := by rintro a (rfl|rfl);exact p;exact q
  have leave {a b c e : ℕ} (i : a ∈ X ∩ A) (j : b ∈ P) (v : c ∈ Y) (w : e ∈ Y)
      (alt : cross s a b c e) : False := by
    have r1 (l : ℕ) (f : l ∈ X) (t : l ∈ A ∩ P) : c = l ∨ e = l := by
      by_contra! n
      have f1 := cross.replace (cross.swap.mp alt)
        (d.good.apart _ _ _ _ (h.1 v) (h.1 w) j t.2) (sub (h.1 v)) (sub (h.1 w))
        (sub t.1) n.1 n.2
      exact prev.apart _ _ _ _ i ⟨f,t.1⟩ v w (cross.swap.mp f1)
    have cy := r1 _ p d.poles.1
    have ey := r1 _ q d.poles.2
    have jx : x ∈ Y := cy.elim (fun l => l ▸ v) (fun l => l ▸ w)
    have jy : y ∈ Y := ey.elim (fun l => l ▸ v) (fun l => l ▸ w)
    have j1 := h.2 jx jy i
    have j2 := alt.distinct
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at j1
    grind
  have other (a : ℕ) (m : a ∈ Z) (b : a ∈ Y) : a ∈ X := by
    rcases u m with t|t
    · exact t.1
    exact pins (d.common ▸ (show a ∈ A ∩ P from ⟨h.1 b,t⟩))
  constructor
  · intro a b c e i j v w l
    rcases u i with o|o <;> rcases u j with t|t
    · exact prev.apart _ _ _ _ o t v w l
    · exact leave o t v w l
    · exact leave t o v w (cross.left.mp l)
    exact d.good.apart _ _ _ _ (h.1 v) (h.1 w) o t (cross.swap.mp l)
  exact fun a b c i j l v w f => k.few _ _ _ (other a i v) (other b j w) (other c l f) v w f

theorem divide_round (n : (round x r y s).Nodup) :
    Divide (round x r y s) x y (nodes (arc x r y)) (nodes (arc y s x)) := by
  have u : ∀ v ∈ r, v ∉ s := fun v i j =>
    (List.nodup_append.mp n).2.2 _ (List.mem_cons_of_mem x i) _ (List.mem_cons_of_mem y j) rfl
  have e : nodes (arc x r y) ∩ nodes (arc y s x) = {x,y} := by
    ext v
    simp only [mem_inter_iff,mem_nodes,in_arc,Set.mem_insert_iff,Set.mem_singleton_iff]
    specialize u v
    tauto
  refine ⟨?_,e,round.ab n,⟨fun _ _ _ _ => round.not_cross n,?_⟩,?_⟩
  · ext
    simp only [mem_union,mem_nodes,in_round,in_arc]
    tauto
  · intro a b c i j l t v w ab ac bc
    have p := e ▸ (show a ∈ nodes (arc x r y) ∩ nodes (arc y s x) from ⟨i,t⟩)
    have q := e ▸ (show b ∈ nodes (arc x r y) ∩ nodes (arc y s x) from ⟨j,v⟩)
    have m := e ▸ (show c ∈ nodes (arc x r y) ∩ nodes (arc y s x) from ⟨l,w⟩)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at p q m
    grind
  intro a i j b l t
  simp only [mem_nodes,in_arc,not_or] at i j l t
  exact round.alternate n ((i.resolve_left j.2.2).resolve_right j.1)
    ((l.resolve_left t.2.2).resolve_right t.1)

end Xu.DMP
