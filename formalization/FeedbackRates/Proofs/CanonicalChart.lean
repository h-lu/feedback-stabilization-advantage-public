module

public import FeedbackRates.Proofs.RationalControl
public import FeedbackRates.Proofs.BlockWitness

/-!
# Balanced scaling of an arbitrary real chart to a unit open-loop rate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

open Couple Pivot
variable {T : Family 2 3} {X Y w R : Word 2} {L' V : Vec 3}

def canonical (a b r s c d' u v : ℝ) : Family 2 3 :=
  fun i => exp (-(log (chart a b r s c d' u v i 0 0))/2) • chart a b r s c d' u v i

theorem normalized (T : Family 2 3) (i : Fin 2) (j k : Fin 3) :
    normalizedBlock T 0 2 i j k = T i j k / T i 2 2 := by
  rw [normalizedBlock,Matrix.of_apply,ite_eq_left (by omega)]

theorem norm_canonical : normalizedBlock (canonical a b r s c d' u v) 0 2 =
    chart a b r s c d' u v := by
  ext i j k
  have e : chart a b r s c d' u v i 2 2 = 1 := by fin_cases i <;> rfl
  rw [normalized,canonical,Matrix.smul_apply,Matrix.smul_apply,e,smul_eq_mul,smul_eq_mul,
    mul_one,mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

theorem weight_zero (ha : 1 < a) (_hb : 0 < b) : nu a b * log a + log b = 0 := by
  rw [nu,div_mul_cancel₀ _ (Real.log_pos ha).ne',one_div,Real.log_inv,neg_add_cancel]

theorem middle_lt (pr : 0 < r) (ps : 0 < s) (t : ℝ) :
    s * r^t < 1 ↔ t*log r+log s < 0 := by
  have e := Real.rpow_pos_of_pos pr t
  rw [← Real.log_lt_log_iff (mul_pos ps e) zero_lt_one,Real.log_mul ps.ne' e.ne',
    Real.log_rpow pr,Real.log_one,add_comm]

theorem canonical_rate (h : seriesData a b r s) (c d' u v : ℝ) :
    critical (canonical a b r s c d' u v) 0 2 ∧ L (canonical a b r s c d' u v) = 1 := by
  let C := canonical a b r s c d' u v
  let T := chart a b r s c d' u v
  have t : positiveTri T := chart_pos h _ _ _ _
  have p (i j) : 0 < C i j j := mul_pos (Real.exp_pos _) (t.2.2 i j)
  have g : upper C := fun i => scalar_upper _ (t.1 i)
  have l := Tri.regular_diag g (fun i j => (p i j).ne')
  have e (i j) : log |C i j j| = -(log (T i 0 0))/2 + log (T i j j) := by
    rw [abs_of_pos (p i j)]
    exact (Real.log_mul (Real.exp_pos _).ne' (t.2.2 i j).ne').trans
      (congrArg (· + log (T i j j)) (Real.log_exp _))
  let f := 1/(nu a b+1)
  have n := h.freq
  have z : f ∈ Ioo (0:ℝ) 1 := ⟨by unfold f; positivity,
    (div_lt_one (by positivity)).mpr (by linarith)⟩
  have w (j) : line C j f = f*(nu a b * log (T 0 j j)+log (T 1 j j)) := by
    rw [line,e,e]
    change (1-f)*(-(log a)/2+_) + f*(-(log b)/2+_) = _
    have a' : 1-f=f*nu a b := by unfold f; field_simp; ring
    rw [a']
    linarith only [congrArg (f * ·) (weight_zero h.a1 h.pb)]
  have zero : line C 0 f = 0 := (w 0).trans
    (by change f*(nu a b*log a+log b) = _; rw [weight_zero h.a1 h.pb,mul_zero])
  have high : line C 2 f = 0 := by rw [w]; simp [T,chart,duo]
  have slopes : line C 0 1 < line C 0 0 ∧ line C 2 0 < line C 2 1 := by
    simp only [Tri.line_zero,Tri.line_one,e]
    simp [T,chart,duo]
    constructor <;> linarith [Real.log_pos h.a1,Real.log_neg h.pb h.b1]
  have low : line C 1 f < 0 := by
    rw [w]
    exact mul_neg_of_pos_of_neg z.1 ((middle_lt h.pr h.ps _).mp h.decay)
  obtain ⟨k,_,b⟩ := Tri.recognize l g (a := 0) (b := 2) (by decide) z
    (zero.trans high.symm) (Or.inl slopes) (by
      intro j j₁ j₂; rw [show j = 1 by omega,zero]; exact low)
  refine ⟨k,?_⟩
  change L C = 1
  rw [← Real.exp_log (Plane.regular_L l),← b,zero,Real.exp_zero]

end Mech
end FeedbackProof
end
