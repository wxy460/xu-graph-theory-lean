import XuGraph.Chapter06.Figure612

namespace Xu.Figure612
open UGraph Tait

set_option maxHeartbeats 4800000
set_option maxRecDepth 6000

def candidates : List (F → Fin 4) :=
  (List.finRange 4).flatMap fun a =>
  (List.finRange 4).flatMap fun b =>
  (List.finRange 4).flatMap fun c =>
  (List.finRange 4).flatMap fun d =>
  (List.finRange 4).map fun z => ![0,a,b,c,d,z]

theorem candidates_iff (c : F → Fin 4) : c ∈ candidates ↔ c 0 = 0 := by
  simp only [candidates,List.mem_flatMap,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨a,b,c,d,z,rfl⟩
    rfl
  intro h
  refine ⟨c 1,c 2,c 3,c 4,c 5,?_⟩
  funext i
  fin_cases i <;> simp [h]

def table := candidates.filter fun c => decide (∀ e, c (pairs e).1 ≠ c (pairs e).2)

theorem mem_table (c : F → Fin 4) : c ∈ table ↔ H.Proper 4 c ∧ c 0 = 0 := by
  rw [table,List.mem_filter,candidates_iff,decide_eq_true_eq,and_comm]
  refine and_congr_left fun _ => ⟨?_,fun h e => h _ _ ⟨e,rfl⟩⟩
  rintro h u v ⟨e,m⟩
  change s((pairs e).1,(pairs e).2) = s(u,v) at m
  rcases Sym2.eq_iff.mp m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h e
  exact (h e).symm

theorem table_complete (d : E → Fin 3) :
    G.EdgeColoring 3 d ↔ ∃ c ∈ table, induced c = d := by
  constructor
  · intro h
    obtain ⟨c,⟨m,n,t⟩,_⟩ := edge_bijection h
    exact ⟨c,(mem_table c).mpr ⟨m,n⟩,t⟩
  rintro ⟨c,h,rfl⟩
  obtain ⟨f,t⟩ := geometry plane
  have q : plane.dual.Proper 4 (c ∘ f.symm) := by
    rintro u v ⟨e,j⟩
    apply ((mem_table _).mp h).1
    refine ⟨e,?_⟩
    have z := congrArg (Sym2.map f.symm) ((t e).symm.trans j)
    rw [show H.ends e = s((pairs e).1,(pairs e).2) from rfl]
    rw [show H.ends e = s((pairs e).1,(pairs e).2) from rfl] at z
    simpa using z
  have p : ink plane.dual (c ∘ f.symm) = induced c := by
    funext e
    rw [ink_at (show plane.dual.ends e = s(f (pairs e).1,f (pairs e).2) from t e)]
    simp [induced]
  rw [← p]
  exact edge_from_faces plane (Grid.simple valid).1 regular q

theorem checked : table.length = 24 ∧ (table.map fun c => List.ofFn (induced c)).Nodup := by
  decide +kernel

end Xu.Figure612
