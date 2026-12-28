module

public import FeedbackRates.Proofs.ThreeChart
public import FeedbackRates.Proofs.ThirdIrrational

/-!
# Two chart families, including a direct separation argument for the irrational threshold

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace ChartFamily
open Three
def A (z : ℝ) := duo !![2,0,0; 0,1/4,1/2; 0,0,1/2] !![1/2,-8,z; 0,1/4,0; 0,0,2]
def B (z : ℝ) := duo !![4,0,0; 0,1/3,0; 0,0,1] !![1,-1,z; 0,1/4,1; 0,0,3]

def P : Mat 3 := !![1,0,0; 0,1,-2; 0,0,1]
def S (z : ℝ) := chart 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8)
def T (z : ℝ) := chart 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3)

theorem freq : nu 4 (1/4) = 1 := by
  norm_num [nu]

theorem valid : seriesData 4 (1/4) (1/2) (1/8) := by
  norm_num [seriesData,freq]

theorem even_end : star 4 (1/4) (1/2) (1/8) = 8/15 := by
  have l : ((1:ℕ):ℝ) * nu 4 (1/4) = (1:ℕ) := by rw [freq]; norm_num
  rw [Mech.formula valid l (by decide)]
  norm_num [summand,atKnot,knot,freq]

theorem far₀ : otherEnd 4 (1/2) (1/8) = ↑(8/7 : ℝ) := by norm_num [otherEnd]

theorem far₁ : otherEnd 4 (1/3) (1/12) = ↑(12/11 : ℝ) := by norm_num [otherEnd]

theorem det : P.det ≠ 0 := by norm_num [P,Matrix.det_fin_three]

variable (z : ℝ)

theorem translate (i : Fin 2) : P * A z i = A z i 2 2 • (S z i * P) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [P,A,S,chart,duo,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem rescale (i : Fin 2) : B z i = B z i 2 2 • T z i := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [B,T,chart,duo]
  ring

theorem inA : inChart (A z) 4 (1/4) (1/2) (1/8) 0 (-7/4) (-4) (z/2 - 8) := by
  refine ⟨valid,by norm_num,P,det,?_,translate z⟩
  intro i j t
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at t

theorem inB : inChart (B z) 4 (1/3) (1/3) (1/12) 0 (1/3) (-1/3) (z/3) := by
  refine ⟨SpecialEnd.valid,by norm_num,1,by simp,?_,?_⟩
  · intro i j h; rw [Matrix.one_apply_ne h.ne']
  intro i
  rw [Matrix.one_mul,Matrix.mul_one]
  exact rescale z i

theorem rA : Ready (A z) := by
  have h : upper (A z) := by
    intro i j k e; fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num at e
  have p (i j) : 0 < A z i j j := by fin_cases i <;> fin_cases j <;> norm_num [A,duo]
  have o : Ordered (A z) :=
    ⟨⟨h,Tri.regular_diag h (fun i j => (p i j).ne'),p⟩,by
      norm_num [crossing,exterior,A,duo,max_lt_iff]⟩
  refine ⟨o,o.criterion.mp ?_⟩
  norm_num [low,mid₁,mid₀,Three.top,Three.bot,A,duo,freq]

theorem rB : Ready (B z) := by
  have h : upper (B z) := by
    intro i j k e; fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num at e
  have p (i j) : 0 < B z i j j := by fin_cases i <;> fin_cases j <;> norm_num [B,duo]
  have o : Ordered (B z) :=
    ⟨⟨h,Tri.regular_diag h (fun i j => (p i j).ne'),p⟩,by
      norm_num [crossing,exterior,B,duo,max_lt_iff]⟩
  refine ⟨o,o.criterion.mp ?_⟩
  norm_num [low,mid₁,mid₀,Three.top,Three.bot,B,duo]
  exact SpecialEnd.valid.decay

theorem signsA :
    F (A z) < L (A z) ↔
      bothSigns ((fun M => S z 1 0 2 + S z 1 0 1 * S z 1 1 2 * M) '' interval 4 (1/4) (1/2) (1/8)) := by
  rw [gain_iff (rA z).pos (rA z).ce (inA z),chartGain,ite_eq_right (by norm_num : (1:ℝ)/2 ≠ 1)]
  rfl

theorem signsB :
    F (B z) < L (B z) ↔
      bothSigns ((fun M => T z 1 0 2 + T z 1 0 1 * T z 1 1 2 * M) '' interval 4 (1/3) (1/3) (1/12)) := by
  rw [gain_iff (rB z).pos (rB z).ce (inB z),chartGain,ite_eq_right (by norm_num : (1:ℝ)/3 ≠ 1)]
  rfl


theorem intervalA : F (A z) < L (A z) ↔ z ∈ Ioo 0 (128/15) := by
  rw [gain_iff (rA z).pos (rA z).ce (inA z),Mech.chart_iff valid,even_end,
    mul_neg_iff,Set.mem_Ioo]
  norm_num [Mech.far,Mech.finite,Mech.amp,knot]
  constructor
  · rintro (⟨x,y⟩|⟨x,y⟩) <;> constructor <;> linarith
  rintro ⟨x,y⟩
  right
  constructor <;> linarith

theorem intervalB : F (B z) < L (B z) ↔ z ∈ Ioo (star 4 (1/3) (1/3) (1/12) / 3) (4/11) := by
  rw [gain_iff (rB z).pos (rB z).ce (inB z),Mech.chart_iff SpecialEnd.valid,mul_neg_iff,Set.mem_Ioo]
  have w := SpecialEnd.max_value
  norm_num [Mech.far,Mech.finite,Mech.amp,knot]
  constructor
  · rintro (⟨x,y⟩|⟨x,y⟩) <;> constructor <;> linarith
  rintro ⟨x,y⟩
  left
  constructor <;> linarith

end ChartFamily
end FeedbackProof
end
