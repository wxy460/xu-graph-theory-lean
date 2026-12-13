import XuGraph.Chapter03.DMPCertificate
import XuGraph.Chapter03.DMPDual
import XuGraph.Chapter03.ThinCriterion

namespace Xu.DMP
open Set UGraph
variable {m n : ℕ} {E : Fin m → Fin n × Fin n} {s t : Stage} {r : Route}

def table (E : Fin m → Fin n × Fin n) (s : Stage) (r : s.pool) := row E r.val

theorem table_thin (a : Certificate (net E) s) (v : s.rest = ∅)
    (I : Finset s.pool) : Thin (table E s) I := by
  intro i
  obtain ⟨r,t,_,k⟩ := a.twice _ (tag_mem E i) (by simp [v])
  let u : s.pool := ⟨r,((k r).mpr (.inl rfl)).1⟩
  let w : s.pool := ⟨t,((k t).mpr (.inr rfl)).1⟩
  refine le_trans (Finset.card_le_card (t := {u,w}) ?_) Finset.card_le_two
  intro q m
  have b := (k q.val).mp ⟨q.property,in_row.mp (Finset.mem_filter.mp m).2⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  exact b.imp Subtype.ext Subtype.ext

theorem table_independent (a : Certificate (net E) s) (v : s.rest = ∅) (b : s.pool)
    {S : Finset s.pool} (l : b ∉ S) (u : binarySum (table E s) S = ∅) : S = ∅ := by
  let P (z : Route) := ∀ hz : z ∈ s.pool, (⟨z,hz⟩ : s.pool) ∈ S
  have step (e : Edge) (r t : Route) (x : On s e r) (y : On s e t) (o : P r) : P t := by
    by_cases h : r = t
    · exact h ▸ o
    intro m
    by_contra w
    have q := (a.valid.rings _ x.1).valid x.2
    obtain ⟨i,rfl⟩ := mem_net.mp q
    obtain ⟨z₁,z₂,_,k⟩ := a.twice _ q (by simp [v])
    have R := (k _).mp x
    have T := (k _).mp y
    have one : S.filter (fun j => i ∈ table E s j) = {⟨r,x.1⟩} := by
      ext j
      rw [Finset.mem_singleton,Finset.mem_filter]
      constructor
      · rintro ⟨js,j1⟩
        have g1 := (k j.val).mp ⟨j.property,in_row.mp j1⟩
        have g2 : j.val ≠ t := fun g => w ((show j = ⟨t,m⟩ from Subtype.ext g) ▸ js)
        exact Subtype.ext (by change j.val = r;grind)
      rintro rfl
      exact ⟨o _,in_row.mpr x.2⟩
    have g : i ∈ binarySum (table E s) S := by
      rw [mem_binarySum,occurrences,one,Finset.card_singleton]
    rw [u] at g
    contradiction
  have k : ConstantOnEdges s P := fun e r t m n => ⟨step e r t m n,step e t r n m⟩
  apply Finset.eq_empty_of_forall_notMem
  intro q i
  exact l (((a.linked P k q.val q.property b.val b.property).mp (fun _ => i)) b.property)

theorem Ring.vertex {g} (a : Ring g r) {v} (j : v ∈ nodes r) :
    ∃ e ∈ rim r, Inc e v := by
  obtain ⟨x,l,y,rfl⟩ := arc_form (le_trans (by decide) a.long)
  obtain ⟨e,b,c⟩ := links_at j
  exact ⟨e,by
    rw [show arc x l y = round x l y [] by simp [round,arc],rim_round]; exact .inl b,c⟩

variable [Nonempty (Fin n)]

theorem net_size (w : (Grid.graph E).Simple) : (net E).ncard = m := by
  rw [show net E = range (tag E) from Set.ext fun _ => mem_net,
    ncard_range_of_injective (tag_inj w)]
  simp

theorem all_vertices (a : Certificate (net E) s) (v : s.rest = ∅)
    (k : (Grid.graph E).Robust univ) (hn : 3 ≤ n) : s.used = range (@Fin.val n) := by
  ext x
  constructor
  · intro t
    obtain ⟨r,m,w⟩ := List.mem_flatten.mp t
    obtain ⟨e,b,c⟩ := (a.valid.rings _ m).vertex w
    exact ⟨⟨x,tag_bound ((a.valid.rings _ m).valid b) c⟩,rfl⟩
  rintro ⟨y,rfl⟩
  obtain ⟨_,_,i,b⟩ := k.neighbor (by simpa [order] using hn) y
  obtain ⟨r,t,_,q⟩ := a.twice _ (tag_mem E i) (by simp [v])
  obtain ⟨m,u⟩ := (q r).mpr (.inl rfl)
  exact Stage.in_used m (rim_in u (tag_inc.mpr (by simp [UGraph.Inc,b])))

theorem Certificate.planar (a : Certificate (net E) s) (v : s.rest = ∅)
    (w : (Grid.graph E).Simple) (k : (Grid.graph E).Robust univ) (hn : 3 ≤ n) :
    (Grid.graph E).Planar := by
  letI := (show s.pool.Finite from finite_list _).fintype
  let b : s.pool := ⟨a.nonempty.choose,a.nonempty.choose_spec⟩
  let I := Finset.univ.erase b
  apply planar_by_rows (table_thin a v I) (fun i _ => row_even w (a.valid.rings _ i.property))
  · intro S l h
    exact table_independent a v b (fun i => Finset.notMem_erase b _ (l i)) h
  have z := a.balance
  have g : s.used.ncard = n := by
    rw [all_vertices a v k hn,ncard_range_of_injective Fin.val_injective];simp
  have t : Fintype.card s.pool = s.faces.length := by
    have q : s.pool.ncard = s.faces.length := card_list a.valid.distinct
    simpa [Set.ncard_eq_toFinset_card'] using q
  have l : I.card = s.faces.length - 1 := by
    unfold I;rw [Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,t]
  rw [g,net_size w,v,Set.ncard_empty] at z
  have el : 0 < s.faces.length := List.length_pos_of_mem a.nonempty.choose_spec
  rw [l,((Grid.graph E).connected_iff_one).mp (joined_graph k),order,size,Fintype.card_fin,
    Fintype.card_fin]
  omega

theorem completion_planar (w : (Grid.graph E).Simple) (hn : 3 ≤ n)
    (k : (Grid.graph E).Robust univ) {q : List Move} (a : start (edgeList E) r = some s)
    (b : s.run q = some t) (v : t.left = []) : (Grid.graph E).Planar :=
  (run_certificate a b).planar (by ext;simp [Stage.rest,eds,v]) w k hn

end Xu.DMP
