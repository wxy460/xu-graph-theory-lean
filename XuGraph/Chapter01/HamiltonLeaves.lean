import XuGraph.Chapter01.HamiltonDecision

namespace Xu.Decision

variable {V : Type*} {R : V → V → Prop} {x y : V} {L T : V → Prop} {a b : Option V}

def extend (R : V → V → Prop) (L T : V → Prop) : Option V → Option V → Prop
  | none, none => False
  | none, some v => L v
  | some v, none => T v
  | some u, some v => R u v

theorem extend_symm (h : Std.Symm R) (L : V → Prop) : Std.Symm (extend R L L) := by
  constructor
  intro a b
  cases a <;> cases b <;> simp only [extend] <;> try exact id
  exact h.symm _ _

theorem Span.transpose (h : Span R x y) : Span (flip R) y x := by
  obtain ⟨p,nd,all⟩ := h
  have rev {x y : V} (p : Walk R x y) :
      ∃ q : Walk (flip R) y x, q.vertices = p.vertices.reverse := by
    induction p with
    | nil => exact ⟨.nil _,rfl⟩
    | cons e h p ih =>
      obtain ⟨q,m⟩ := ih
      exact ⟨q.snoc () h,by rw [Chain.snoc_vertices,m,Chain.vertices,List.reverse_cons]⟩
  obtain ⟨q,m⟩ := rev p
  exact ⟨q,by rw [Chain.Simple,m,List.nodup_reverse];exact nd,fun v => by
    rw [m,List.mem_reverse]; exact all v⟩

theorem Span.turn (h : Span (extend R L T) a b) : Span (extend (flip R) T L) b a := by
  have eq : flip (extend R L T) = extend (flip R) T L := by
    funext v w
    cases v <;> cases w <;> rfl
  rw [← eq]
  exact h.transpose

theorem Span.add_start (h : Span R x y) (s : L x) : Span (extend R L T) none (some y) := by
  obtain ⟨p,nd,all⟩ := h
  obtain ⟨q,m,_⟩ := p.map_vertices (T := fun _ : Unit => extend R L T)
    some (fun _ _ _ a => ⟨(),a⟩)
  refine ⟨.cons () (show extend R L T none (some x) from s) q,?_,?_⟩
  · rw [Chain.Simple,Chain.vertices,m,List.nodup_cons]
    exact ⟨by simp,List.Nodup.map (fun _ _ h => Option.some.inj h) nd⟩
  intro v
  rw [Chain.vertices,m]
  cases v with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all v))

theorem Span.add_end (h : Span R x y) (s : T y) : Span (extend R L T) (some x) none :=
  (h.transpose.add_start (T := L) s).turn

theorem remove_none (p : Walk (extend R L T) a b) (avoid : none ∉ p.vertices) :
    ∃ u v, ∃ q : Walk R u v, a = some u ∧ b = some v ∧ p.vertices = q.vertices.map some := by
  induction p with
  | nil w =>
    cases w with
    | none => exact (avoid List.mem_cons_self).elim
    | some w => exact ⟨w,w,.nil _,rfl,rfl,rfl⟩
  | @cons a b c e s p ih =>
    obtain ⟨u,v,q,rfl,rfl,m⟩ := ih (fun h => avoid (List.mem_cons_of_mem _ h))
    cases a with
    | none => exact (avoid List.mem_cons_self).elim
    | some a => exact ⟨a,v,.cons () s q,rfl,rfl,congrArg (List.cons _) m⟩

theorem Span.start [Nonempty V] (h : Span (extend R L T) none b) :
    ∃ u v, L u ∧ Span R u v ∧ b = some v := by
  obtain ⟨p,nd,all⟩ := h
  cases p with
  | nil =>
    obtain ⟨w⟩ := ‹Nonempty V›
    have h : some w = (none : Option V) := List.mem_singleton.mp (all (some w))
    cases h
  | cons e s q =>
    obtain ⟨avoid,nq⟩ := List.nodup_cons.mp nd
    obtain ⟨u,v,p,rfl,rfl,m⟩ := remove_none q avoid
    refine ⟨u,v,s,⟨p,?_,?_⟩,rfl⟩
    · rw [m] at nq
      exact List.Nodup.of_map _ nq
    intro w
    have mem : some w ∈ q.vertices := (List.mem_cons.mp (all (some w))).resolve_left (by simp)
    simpa [m] using mem

theorem Span.finish [Nonempty V] (h : Span (extend R L T) a none) :
    ∃ u v, T v ∧ Span R u v ∧ a = some u := by
  obtain ⟨v,u,s,p,m⟩ := h.turn.start
  exact ⟨u,v,s,p.transpose,m⟩

theorem Span.forced (h : Span (extend R L T) a b) (leaf : ∀ u v, L u → T v → u = v) :
    a = none ∨ b = none := by
  obtain ⟨p,nd,all⟩ := h
  have mem := all none
  clear all
  induction p with
  | nil => exact .inl (List.mem_singleton.mp mem).symm
  | @cons a c b e s q ih =>
    rcases List.mem_cons.mp mem with h|m
    · exact .inl h.symm
    obtain ⟨abs,nq⟩ := List.nodup_cons.mp nd
    rcases ih nq m with rfl|h
    · cases a with
      | none => exact .inl rfl
      | some a =>
        cases q with
        | nil => exact .inr rfl
        | @cons _ d _ f t r =>
          cases d with
          | none => exact (t : False).elim
          | some d =>
            have eq := leaf d a t s
            subst d
            exact (abs (List.mem_cons_of_mem _ r.start_mem)).elim
    exact .inr h

theorem tour_at [Fintype V] (h : Tour R) (v : V) : ∃ u, Span R u v ∧ R v u := by
  letI : Nonempty V := ⟨v⟩
  have ham : (asDigraph R).Hamiltonian := by rwa [directed,asDigraph_arc]
  obtain ⟨p,hp⟩ := ham.at_vertex v
  rw [← asDigraph_arc (R := R)]
  cases p with
  | nil => exact (Nat.lt_irrefl 0 hp.1.1).elim
  | @cons _ u _ e s q =>
    have nd : q.Simple := hp.1.2.1
    have ok := (asDigraph R).compatible
    exact ⟨u,(span_iff ok).mpr ⟨q,⟨q.simple_path ok nd,fun w =>
      hp.1.mem_tail (hp.2 w)⟩,nd⟩,e,s⟩

def cone (R : V → V → Prop) := extend R (fun _ => True) (fun _ => True)

theorem cone_iff [Nonempty V] [Fintype V] : Tour (cone R) ↔ Traceable R := by
  constructor
  · intro h
    obtain ⟨_,p,_⟩ := tour_at h none
    obtain ⟨x,y,_,q,_⟩ := Span.finish p
    exact ⟨x,y,q⟩
  rintro ⟨x,y,h⟩
  exact ⟨none,some y,h.add_start trivial,trivial⟩

def pin (R : V → V → Prop) (x y : V) (rev : Bool) :=
  extend (extend R (· = x) (fun v => rev = true ∧ v = x))
    (fun v => rev = true ∧ v = some y) (· = some y)

theorem pin_symm (h : Std.Symm R) (x y : V) : Std.Symm (pin R x y true) := by
  simp only [pin, true_and]
  exact extend_symm (extend_symm h _) _

theorem Span.mirror (h : Span R x y) (s : Std.Symm R) : Span R y x := by
  have eq : flip R = R := by
    funext u v
    exact propext ⟨s.symm _ _,s.symm _ _⟩
  rw [← eq]
  exact h.transpose

theorem pin_iff {rev : Bool} (s : rev = true → Std.Symm R) :
    Traceable (pin R x y rev) ↔ Span R x y := by
  letI : Nonempty V := ⟨x⟩
  constructor
  · rintro ⟨a,b,p⟩
    have endpt : ∃ u, Span (pin R x y rev) u none := by
      rcases Span.forced p (fun _ _ h k => h.2.trans k.symm) with rfl|rfl
      · obtain ⟨u,v,h,_,_⟩ := Span.start p
        cases rev with
        | false => cases h.1
        | true => exact ⟨b,p.mirror (pin_symm (s rfl) x y)⟩
      exact ⟨a,p⟩
    obtain ⟨u,q⟩ := endpt
    obtain ⟨v,w,t,r,_⟩ := Span.finish q
    change w = some y at t
    subst w
    have e := (Span.forced r (fun _ _ h k => h.trans k.2.symm)).resolve_right (by simp)
    subst v
    obtain ⟨a,b,h,p,m⟩ := r.start
    cases Option.some.inj m
    subst a
    exact p
  intro h
  exact ⟨some none,none,(h.add_start (L := (· = x)) (T := fun v => rev = true ∧ v = x) rfl).add_end
    (L := fun v => rev = true ∧ v = some y) (T := (· = some y)) rfl⟩

theorem tour_via_paths (R : V → V → Prop) (rev : Bool) (s : rev = true → Std.Symm R) :
    Tour R ↔ ∃ x y, R y x ∧ Traceable (pin R x y rev) := by
  simp only [pin_iff s,Tour,and_comm]

end Xu.Decision
