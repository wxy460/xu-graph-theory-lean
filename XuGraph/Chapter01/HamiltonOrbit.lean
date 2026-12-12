import XuGraph.Chapter01.HamiltonLeaves

namespace Xu.Decision

variable {V : Type*} {R : V → V → Prop} {x y z : V} {f : V → V}

abbrev Follow (f : V → V) := Relation.ReflTransGen (fun a b => f a = b)

def Orbit (f : V → V) := ∀ a b, Follow f a b

def Runs (R : V → V → Prop) (f : V → V) := Orbit f ∧ ∀ a, R a (f a)

theorem Orbit.bijective [Finite V] (h : Orbit f) : Function.Bijective f := by
  have sur : Function.Surjective f := by
    intro v
    rcases (h (f v) v).cases_tail with e|⟨w,_,a⟩
    · exact ⟨v,e.symm⟩
    exact ⟨w,a⟩
  exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

theorem Orbit.symm {σ : Equiv.Perm V} (h : Orbit σ) : Orbit σ.symm := by
  intro a b
  suffices ∀ u v, Follow σ u v → Follow σ.symm v u from this b a (h b a)
  intro u v p
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .head (σ.symm_apply_eq.mpr e.symm) ih

theorem assign (p : Walk R x y) (nd : p.Simple) (last : R y z) :
    ∃ f : V → V, f y = z ∧ (∀ a ∈ p.vertices, R a (f a)) ∧
      ∀ g : V → V, (∀ a ∈ p.vertices, g a = f a) →
        ∀ a ∈ p.vertices, Follow g x a ∧ Follow g a y := by
  classical
  induction p with
  | nil v =>
    refine ⟨fun _ => z,rfl,fun a m => ?_,fun g _ a m => ?_⟩
    · cases List.mem_singleton.mp m
      exact last
    cases List.mem_singleton.mp m
    exact ⟨.refl,.refl⟩
  | @cons a b c e s p ih =>
    obtain ⟨abs,nq⟩ := List.nodup_cons.mp nd
    obtain ⟨u,hu,adj,visit⟩ := ih nq last
    let v (w : V) := if w = a then b else u w
    have keep (w) (m : w ∈ p.vertices) : v w = u w :=
      if_neg (fun eq : w = a => abs (eq ▸ m))
    refine ⟨v,(keep c p.end_mem).trans hu,?_,?_⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|m
      · simpa [v] using s
      rw [keep w m]
      exact adj w m
    intro g h w m
    have first : g a = b := (h a List.mem_cons_self).trans (if_pos rfl)
    have step := visit g (fun d md => (h d (List.mem_cons_of_mem _ md)).trans (keep d md))
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨.refl,.head first (step b p.start_mem).2⟩
    exact ⟨.head first (step w m).1,(step w m).2⟩

theorem Tour.runs (h : Tour R) : ∃ f, Runs R f := by
  obtain ⟨a,b,⟨p,nd,all⟩,last⟩ := h
  obtain ⟨f,close,adj,visit⟩ := assign p nd last
  have reach (v) := visit f (fun _ _ => rfl) v (all v)
  exact ⟨f,fun u v => (reach u).2.trans (.head close (reach v).1),fun v => adj v (all v)⟩

abbrev Segment (f : V → V) := Walk (fun a b => f a = b)

theorem follow_step (p : Segment f x y) (m : z ∈ p.vertices) :
    z = y ∨ f z ∈ p.vertices := by
  induction p with
  | nil => exact .inl (List.mem_singleton.mp m)
  | cons e s p ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact .inr (List.mem_cons_of_mem _ (s.symm ▸ p.start_mem))
    exact (ih m).imp_right (List.mem_cons_of_mem _)

theorem end_not_tail (inj : Function.Injective f) (p : Segment f x y) (nd : p.Simple) :
    f y ∉ p.vertices.tail := by
  induction p with
  | nil => exact List.not_mem_nil
  | @cons a b c e s p ih =>
    obtain ⟨abs,nq⟩ := List.nodup_cons.mp nd
    change f c ∉ p.vertices
    rw [p.first_tail]
    intro h
    rcases List.mem_cons.mp h with eq|m
    · exact abs (inj (eq.trans s.symm) ▸ p.end_mem)
    exact ih nq m

theorem Runs.tour [Nonempty V] [Fintype V] (h : Runs R f) : Tour R := by
  obtain ⟨x,y,p,hm⟩ := Chain.maximum (inferInstance : Nonempty V)
    (fun _ : Unit => fun a b => f a = b)
  have m : f y ∈ p.vertices := p.next_mem hm (e := ()) rfl
  have eq : f y = x := by
    rw [p.first_tail] at m
    exact (List.mem_cons.mp m).resolve_right (end_not_tail h.1.bijective.1 p hm.1)
  have all (v) : v ∈ p.vertices := by
    induction h.1 x v with
    | refl => exact p.start_mem
    | @tail u v _ s ih =>
      change f u = v at s
      subst v
      rcases follow_step p ih with rfl|a
      · exact m
      exact a
  obtain ⟨q,r⟩ := p.copy_vertices (S := fun _ : Unit => R) (by
    rintro a b ⟨_,s⟩
    exact ⟨(),s ▸ h.2 a⟩)
  exact ⟨x,y,⟨q,by rw [Chain.Simple,r];exact hm.1,fun v => by rw [r];exact all v⟩,eq ▸ h.2 y⟩

theorem permutation_iff [Nonempty V] [Fintype V] :
    Tour R ↔ ∃ σ : Equiv.Perm V, Runs R σ := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h.runs
    exact ⟨Equiv.ofBijective f hf.1.bijective,hf⟩
  exact fun ⟨_,p⟩ => p.tour

theorem Orbit.distinct [Fintype V] {σ : Equiv.Perm V} (h : Orbit σ)
    (n : 3 ≤ Fintype.card V) (x : V) : σ x ≠ σ.symm x := by
  classical
  intro eq
  have sq : σ (σ x) = x := (congrArg σ eq).trans (σ.apply_symm_apply x)
  have pair (v) : v = x ∨ v = σ x := by
    induction h x v with
    | refl => exact .inl rfl
    | tail _ a ih =>
      rcases ih with rfl|rfl
      · exact .inr a.symm
      exact .inl (a.symm.trans sq)
  have sub : Finset.univ ⊆ ({x,σ x} : Finset V) := fun v _ => by simpa using pair v
  have le := Finset.card_le_card sub
  rw [Finset.card_univ] at le
  have b := Finset.card_insert_le x ({σ x} : Finset V)
  rw [Finset.card_singleton] at b
  omega

end Xu.Decision
