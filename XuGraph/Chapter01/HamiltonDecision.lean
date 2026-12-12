import XuGraph.Chapter01.HamiltonEdge
import XuGraph.Chapter01.MinimumCycles

namespace Xu.Decision

variable {V E : Type*} {R : V → V → Prop} {x y : V}

abbrev Walk (R : V → V → Prop) := Chain (fun _ : Unit => R)

def Span (R : V → V → Prop) (x y : V) :=
  ∃ p : Walk R x y, p.Simple ∧ ∀ v, v ∈ p.vertices

def Traceable (R : V → V → Prop) := ∃ x y, Span R x y

def Tour (R : V → V → Prop) := ∃ x y, Span R x y ∧ R y x

theorem span_iff {S : E → V → V → Prop} {ends : E → Sym2 V}
    (ok : Chain.Compatible S ends) :
    Span (fun a b => ∃ e, S e a b) x y ↔ Chain.HamiltonPath S x y := by
  constructor
  · rintro ⟨p,nd,all⟩
    obtain ⟨q,m⟩ := p.copy_vertices (S := S) (fun _ _ h => h.choose_spec)
    have nq : q.Simple := by rwa [Chain.Simple,m]
    exact ⟨q,⟨q.simple_path ok nq,fun v => by rw [m];exact all v⟩,nq⟩
  rintro ⟨p,⟨_,all⟩,nd⟩
  obtain ⟨q,m⟩ := p.copy_vertices (S := fun _ : Unit => fun a b => ∃ e, S e a b)
    (fun _ _ h => ⟨(),h⟩)
  exact ⟨q,by rwa [Chain.Simple,m],fun v => by rw [m];exact all v⟩

theorem tour_of_hamilton {S : E → V → V → Prop} {ends : E → Sym2 V}
    (ok : Chain.Compatible S ends) (h : Chain.Hamiltonian S) :
    Tour (fun a b => ∃ e, S e a b) := by
  obtain ⟨x,p,hp⟩ := h
  cases p with
  | nil => exact (Nat.lt_irrefl 0 hp.1.1).elim
  | @cons a b _ e s q =>
    have nd : q.Simple := hp.1.2.1
    exact ⟨b,x,(span_iff ok).mpr ⟨q,⟨q.simple_path ok nd,fun v =>
      hp.1.mem_tail (hp.2 v)⟩,nd⟩,e,s⟩

theorem directed (D : DGraph V E) : D.Hamiltonian ↔ Tour D.Arc := by
  refine ⟨tour_of_hamilton D.compatible,?_⟩
  rintro ⟨x,y,h,e,s⟩
  obtain ⟨p,⟨_,all⟩,nd⟩ := (span_iff D.compatible).mp h
  exact ⟨y,.cons e s p,D.directed_cycle _ (Nat.succ_pos _) nd,
    fun v => List.mem_cons_of_mem _ (all v)⟩

theorem undirected [Fintype V] (G : UGraph V E) (n : G.order ≠ 2) :
    G.Hamiltonian ↔ Tour G.Adj := by
  have ok : Chain.Compatible G.step G.ends := fun _ _ _ h => h
  refine ⟨tour_of_hamilton ok,?_⟩
  rintro ⟨x,y,h,e,s⟩
  obtain ⟨p,⟨_,all⟩,nd⟩ := (span_iff ok).mp h
  have len := p.span_length nd all
  unfold UGraph.order at n
  exact ⟨y,.cons e s p,Chain.cycle_cons ok s p nd (by omega),
    fun v => List.mem_cons_of_mem _ (all v)⟩

theorem order_two [Fintype V] (G : UGraph V E) (n : G.order = 2) :
    G.Hamiltonian ↔ ∃ a b e f, a ≠ b ∧ e ≠ f ∧ G.step e a b ∧ G.step f b a := by
  unfold UGraph.order at n
  rw [UGraph.Hamiltonian,Chain.hamiltonian_iff,n]
  constructor
  · rintro ⟨a,p,hp,l⟩
    cases p with
    | nil => contradiction
    | @cons a b _ e s p =>
      cases p with
      | nil => exact (by decide : (1:ℕ) ≠ 2) l |>.elim
      | @cons b c _ f t q =>
        have eq := q.zero_endpoints (Nat.succ.inj (Nat.succ.inj l))
        subst c
        exact ⟨a,b,e,f,fun he => (List.nodup_cons.mp hp.2.1).1
          (he ▸ q.start_mem),fun he => (List.nodup_cons.mp hp.2.2).1
          (List.mem_cons.mpr (.inl he)),s,t⟩
  rintro ⟨a,b,e,f,h,k,s,t⟩
  exact ⟨a,.cons e s (.cons f t (.nil _)),⟨Nat.succ_pos _,by
    change [b,a].Nodup
    simp [Ne.symm h],by change [e,f].Nodup; simp [k]⟩,rfl⟩

def asDigraph (R : V → V → Prop) [Nonempty V] :
    DGraph V {a : V × V // R a.1 a.2} :=
  ⟨inferInstance,Subtype.val⟩

theorem asDigraph_arc [Nonempty V] : (asDigraph R).Arc = R := by
  funext a b
  apply propext
  constructor
  · rintro ⟨⟨⟨x,y⟩,h⟩,m⟩
    change (x,y) = (a,b) at m
    cases m
    exact h
  exact fun h => ⟨⟨(a,b),h⟩,rfl⟩

def asGraph (R : V → V → Prop) [Nonempty V] :
    UGraph V {e : Sym2 V // ∃ a b, e = s(a,b) ∧ R a b} :=
  ⟨inferInstance,Subtype.val⟩

theorem asGraph_adj [Nonempty V] (sym : Std.Symm R) : (asGraph R).Adj = R := by
  funext a b
  apply propext
  constructor
  · rintro ⟨⟨e,x,y,rfl,h⟩,m⟩
    rcases Sym2.eq_iff.mp (show s(x,y) = s(a,b) from m) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    exact sym.symm _ _ h
  exact fun h => ⟨⟨s(a,b),a,b,rfl,h⟩,rfl⟩

end Xu.Decision
