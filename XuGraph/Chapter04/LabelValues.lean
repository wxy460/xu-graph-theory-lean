import XuGraph.Chapter04.LabellingMethod

namespace Xu.Marking
variable {V E R : Type*}

theorem real_arithmetic : Arithmetic (id : ℝ → ℝ) where
  order := strictMono_id
  zero := rfl
  plus := fun _ _ => rfl
  minus := fun _ _ _ => rfl

theorem real_result [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : CapacityNetwork V E) {out : V → List (E × Bool)} {f : E → ℝ}
    (o : LabelQueue.Covers N.graph.paired out) (h : N.Flow f) :
    Correct N id f (solve N.graph N.source N.sink out N.weight f) :=
  (solve_correct N _ real_arithmetic (fun _ => rfl) o h).1

inductive Stamp (V E R : Type*) where
  | blank
  | source
  | fromArc (v : V) (e : E) (back : Bool) (room : R)
deriving DecidableEq, Repr

variable [LinearOrder R] [Zero R] [Sub R]

def stamp [DecidableEq V] (D : DGraph V E) (c f : E → R) (Q : LabelQueue V (E × Bool))
    (v : V) : Stamp V E R :=
  if v ∈ Q.entries then
    match Q.trace v with
    | [] => .source
    | e :: L => .fromArc (D.paired.tail e) e.1 e.2 (amount c f (e :: L))
  else .blank

variable {N : CapacityNetwork V E} {φ : R → ℝ} {c f : E → R}
  {Q : LabelQueue V (E × Bool)} {v : V}

theorem source_stamp [DecidableEq V] (D : DGraph V E) {s : V}
    (h : Q.Valid D.paired (positive c f) s) : stamp D c f Q s = .source := by
  simp [stamp,h.start,h.empty]

theorem amount_min [Add R] (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e)
    (h : N.Bounded (φ ∘ f)) (L : List (E × Bool)) (i : L ≠ []) (x : ℝ) :
    x ≤ φ (amount c f L) ↔ ∀ e ∈ L, x ≤ N.residual (φ ∘ f) e := by
  cases L with
  | nil => contradiction
  | cons e L =>
    rw [amount,fold_bound a u h,slack_cast a u h]
    simp

theorem stamp_spec [Add R] [DecidableEq V] (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e)
    (h : N.Bounded (φ ∘ f)) (valid : Q.Valid N.graph.paired (positive c f) N.source)
    (i : v ∈ Q.entries) (n : v ≠ N.source) :
    ∃ e : E × Bool, ∃ r : R, stamp N.graph c f Q v = .fromArc (N.graph.paired.tail e) e.1 e.2 r ∧
      N.graph.paired.head e = v ∧ Q.trace v = e :: Q.trace (N.graph.paired.tail e) ∧
      N.graph.paired.tail e ∈ Q.entries ∧ 0 < φ r ∧
      ∀ x : ℝ, x ≤ φ r ↔ ∀ b ∈ Q.trace v, x ≤ N.residual (φ ∘ f) b := by
  obtain ⟨p,_,step,d,_⟩ := valid.path v i
  have nonempty : Q.trace v ≠ [] := by
    intro b
    have q : p.length = 0 := by rw [Chain.length,← List.length_reverse,d,b];rfl
    exact n (p.zero_endpoints q).symm
  obtain ⟨e,L,w⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨j,m,k⟩ := valid.parent _ i e L w
  refine ⟨e,amount c f (Q.trace v),by simp [stamp,i,w],j,by rw [k,w],m,?_,
    amount_min a u h _ nonempty⟩
  have l : ∀ b ∈ Q.trace v, 0 < N.residual (φ ∘ f) b := by
    intro b t
    rw [← d,List.mem_reverse] at t
    exact (agrees a u h b).mp (step b t)
  classical
  let S := (Q.trace v).toFinset
  have ne : S.Nonempty := ⟨e,List.mem_toFinset.mpr (by simp [w])⟩
  let r := (S.image (N.residual (φ ∘ f))).min' (ne.image _)
  have pos : 0 < r := by
    obtain ⟨b,t,q⟩ := Finset.mem_image.mp (Finset.min'_mem _ (ne.image (N.residual (φ ∘ f))))
    exact lt_of_lt_of_eq (l _ (List.mem_toFinset.mp t)) q
  exact pos.trans_le ((amount_min a u h _ nonempty _).mpr fun b t =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr t)))

end Xu.Marking
