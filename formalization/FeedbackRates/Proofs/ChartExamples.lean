module

public import FeedbackRates.Proofs.ExampleCharts

/-!
# Example 7.8 and its exact strict endpoints

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open ChartFamily

theorem prove_chartExamples :
  (∀ z : ℝ,
    let A := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,z; 0,1/4,0; 0,0,2]
    let P : Mat 3 := !![1,0,0; 0,1,-2; 0,0,1]
    let y₀ (y : ℝ) := ((A 0).mulVec ![0,y,1]) 1 / A 0 2 2
    let U := chart 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8)
    let D (M : ℝ) := U 1 0 2 + U 1 0 1 * U 1 1 2 * M
    (∀ y, y₀ y = y/2 + 1) ∧ y₀ 2 = 2 ∧
    (∀ t y : ℝ, P.mulVec ![t,y,1] = ![t,y-2,1]) ∧ P.det ≠ 0 ∧
    (∀ i, P * A i = A i 2 2 • (U i * P)) ∧
    inChart A 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8) ∧
    star 4 (1/4) (1/2) (1/8) = 8/15 ∧ otherEnd 4 (1/2) (1/8) = ↑(8/7 : ℝ) ∧
    (∀ M, D M = z/2 - 8 + 7*M) ∧
    (F A < L A ↔ bothSigns (D '' interval 4 (1/4) (1/2) (1/8))) ∧
    (F A < L A ↔ z ∈ Ioo 0 (128/15))) ∧
  let x := star 4 (1/3) (1/3) (1/12) / 3
  Irrational x ∧ x < 4/11 ∧ ∀ z : ℝ,
    let A := duo !![4,0,0; 0,1/3,0; 0,0,1] !![1,-1,z; 0,1/4,1; 0,0,3]
    let U := chart 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3)
    let D (M : ℝ) := U 1 0 2 + U 1 0 1 * U 1 1 2 * M
    (∀ i, A i = A i 2 2 • U i) ∧
    inChart A 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3) ∧
    nu 4 (1/3) = Real.log 3 / Real.log 4 ∧ (∀ M, D M = z/3 - M/9) ∧
    otherEnd 4 (1/3) (1/12) = ↑(12/11 : ℝ) ∧
    atKnot 4 (1/3) (1/3) (1/12) 1 < 1 ∧ star 4 (1/3) (1/3) (1/12) < 12/11 ∧
    (F A < L A ↔ bothSigns (D '' interval 4 (1/3) (1/3) (1/12))) ∧
    (F A < L A ↔ z ∈ Ioo x (4/11)) := by
  refine ⟨?_,SpecialEnd.irrational,by linarith [SpecialEnd.max_value],?_⟩
  · intro z
    dsimp only
    refine ⟨?_,?_,?_,det,translate z,inA z,even_end,far₀,?_,signsA z,intervalA z⟩
    · intro y; norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,duo]; ring
    · norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,duo]
    · intro t y; ext i
      fin_cases i <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
      ring
    intro M
    norm_num [chart,duo]
  intro z
  refine ⟨rescale z,inB z,SpecialEnd.logs,?_,far₁,SpecialEnd.first,
    SpecialEnd.max_value,signsB z,intervalB z⟩
  intro M
  norm_num [chart,duo]
  ring

end FeedbackProof
end
