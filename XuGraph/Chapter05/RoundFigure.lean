import XuGraph.Chapter04.FanFigures

namespace Xu.Figure512
set_option maxRecDepth 8000
set_option maxHeartbeats 2200000

def endpoints (d : Fin 6) : Fin 13 → Fin 11 × Fin 11 :=
  ![(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,0),(0,9),(9,10),(10,d.castLE (by decide : 6 ≤ 11)+2),(1,d.castLE (by decide : 6 ≤ 11)+3)]

def G (d : Fin 6) : UGraph (Fin 11) (Fin 13) :=
  ⟨inferInstance,fun e => s((endpoints d e).1,(endpoints d e).2)⟩

def rim : List (Fin 13 × Fin 11) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(8,0)]
def around (d : Fin 6) : List (Fin 13 × Fin 11) :=
  [(9,9),(10,10),(11,d.castLE (by decide : 6 ≤ 11)+2)] ++
    (([(1,1),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (Fin 13 × Fin 11)).take (d.val+1)).reverse

def longer (d : Fin 6) := around d ++ [(12,d.castLE (by decide : 6 ≤ 11)+3)] ++ rim.drop (d.val+3)

theorem original (d : Fin 6) : ∃ p : (G d).Walk 0 0,
    p.IsCycle ∧ p.vertices = 0 :: rim.map Prod.snd ∧ p.length = 9 :=
  FanData.ring _ _ _ ((by decide +kernel : ∀ i, Rim.walk (G i) 0 0 rim = true) d)
    (by decide) (by decide)

theorem changed (d : Fin 6) : ∃ q : (G d).Walk 0 0,
    q.HamiltonCycle ∧ q.vertices = 0 :: (longer d).map Prod.snd ∧ q.length = 11 := by
  have m : ∀ i, Rim.walk (G i) 0 0 (longer i) = true ∧ (longer i).length = 11 ∧
      ((longer i).map Prod.snd).Nodup := by decide +kernel
  obtain ⟨a,b,c⟩ := m d
  obtain ⟨q,t,r,l⟩ := FanData.ring _ _ _ a (by omega) c
  exact ⟨q,Chain.HamiltonCycle.of_length t (by rw [l,b];decide),r,l.trans b⟩

end Xu.Figure512
