module

public import FeedbackRates.Proofs.FacingSimultaneous

/-!
# The height allowed per repetition on a fixed two-prime tower

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Facing
open Matrix Estimate Clock Transfer
variable {B K Y δ ε : ℝ} {z w : A} {r : ι → A} {t : ι → ℝ}
variable {Z : Sq A m} {τ g : G}

variable {p q i j : ℕ} {σ W : ℝ}

def fee (Y R : ℝ) (n : ℕ) := Y*R*(1 + log n)

theorem fee_nonneg {R : ℝ} (y : 0 ≤ Y) (r : 1 ≤ R) (n : ℕ) : 0 ≤ fee Y R n :=
  mul_nonneg (mul_nonneg y (by linarith)) (add_nonneg zero_le_one (Real.log_natCast_nonneg n))

theorem log_bound (a : 0 < m) (u : log m ≤ B) :
    tariff B m ≤ 3*B + 5 := by
  have m₀ : (1:ℝ) ≤ m := by exact_mod_cast a
  have h : log (2*((m:ℝ)+1)) ≤ log (4*(m:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (x:=4) (y:=(m:ℝ)) (by norm_num) (by positivity)] at h
  unfold tariff
  linarith only [h,u,Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]

theorem slope (p q : ℕ) (y : 0 ≤ Y) (s : 0 < σ) :
    ∀ᶠ k : ℕ in atTop, 0 < k ∧
      ∀ (n : ℕ), n = level p q k → 0 < n →
      ∀ R : ℝ, 1 ≤ R → ∀ m : ℕ, 0 < m → log m ≤ fee Y R n →
        24*n*tariff (fee Y R n) m < (k:ℝ)*k*(σ*R*n) := by
  let C : ℝ := 3*Y*(1+2*log ↑(p*q))+5
  have w : Tendsto (fun k : ℕ => (k:ℝ)*σ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const s
  filter_upwards [eventually_gt_atTop 0,w.eventually (eventually_gt_atTop (24*C))]
    with k e h
  refine ⟨e,?_⟩
  intro n v f R r m a j
  have t : (1:ℝ) ≤ k := by exact_mod_cast e
  have z : (0:ℝ) < n := by exact_mod_cast f
  have f₀ : fee Y R n ≤ R*k*(Y*(1+2*log ↑(p*q))) := by
    rw [fee,v,level,Nat.cast_pow,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left t (mul_nonneg y (show 0 ≤ R by linarith))]
  have l : tariff (fee Y R n) m ≤ R*k*C := by
    unfold C
    linarith only [log_bound a j,f₀,one_le_mul_of_one_le_of_one_le r t]
  have x := mul_lt_mul_of_pos_left h (show 0 < (n:ℝ)*R*k by positivity)
  linarith only [x,mul_le_mul_of_nonneg_left l z.le]

end Facing
end Kummer
end FeedbackProof
end
