module

public import FeedbackRates.Proofs.VaryLift

/-!
# Rational slopes with prescribed rational roots

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Lift
variable {K N n : ℕ} {p r u t z : ℝ} {f : Vec m}

def Perfect (f : Vec m) (n : ℕ) :=
  ∀ i, (∃ b : ℚ, f i = b) ∧ ∃ a : ℚ, 0 < (a:ℝ) ∧ |f i| = (a:ℝ)^n

theorem dense_perfect (pn : 0 < n) (h : ∀ i, f i ≠ 0)
    (P : Vec m → Prop) (ev : ∀ᶠ g in 𝓝 f, P g) :
    ∃ g, Perfect g n ∧ P g := by
  let s (i : Fin m) : ℝ := if f i < 0 then -1 else 1
  let x (i : Fin m) := |f i|^((n:ℝ)⁻¹)
  let Q (z : Vec m) (i : Fin m) := s i * (z i)^n
  have e : Q x = f := by
    ext i
    unfold Q x
    rw [← Real.rpow_natCast,Real.rpow_inv_rpow (abs_nonneg _) (by positivity)]
    unfold s
    split_ifs with b
    · rw [abs_of_neg b]; ring
    rw [abs_of_nonneg (not_lt.mp b),one_mul]
  have pos : ∀ᶠ z in 𝓝 x, ∀ i, 0 < z i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_const_lt
      (Real.rpow_pos_of_pos (abs_pos.mpr (h i)) _)
  have l : Tendsto Q (𝓝 x) (𝓝 f) := e ▸ (show Continuous Q by unfold Q; fun_prop).tendsto x
  have dense : DenseRange (fun a : Fin m → ℚ => fun i => (a i:ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin m => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨z,hz,b⟩ := dense.mem_nhds (pos.and (l.eventually ev))
  refine ⟨_,fun i => ⟨?_,z i,hz i,?_⟩,b⟩
  · change ∃ q : ℚ, s i * (z i:ℝ)^n = q
    unfold s
    split
    · exact ⟨-(z i)^n,by push_cast; ring⟩
    exact ⟨z i^n,by push_cast; ring⟩
  change |s i * (z i:ℝ)^n| = _
  rw [abs_mul,abs_of_pos (pow_pos (hz i) n)]
  unfold s
  split <;> simp

theorem factor_rat (pn : 0 < n) (j : ℕ) {x : ℝ} (px : 0 < x) :
    (x^n)^((j:ℝ)/n-1) = x^j/x^n := by
  rw [Real.rpow_sub_one (pow_pos px _).ne',← Real.rpow_natCast_mul px.le,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.rpow_natCast]

theorem rational_at (pn : 0 < n) (h : Perfect f n) (j : ℕ) :
    rational (lift f ((j:ℝ)/n)) := by
  intro i u v
  obtain ⟨⟨b,hb⟩,a,pa,ha⟩ := h i
  unfold lift
  rw [ha,factor_rat pn _ pa,hb]
  have e (q : ℚ) : (a:ℝ)^j / (a:ℝ)^n * q = ((a^j/a^n*q : ℚ):ℝ) := by push_cast; rfl
  fin_cases u <;> fin_cases v
  · exact ⟨_,e b⟩
  · exact ⟨a^j/a^n*i.val,by simp⟩
  · exact ⟨0,by simp⟩
  exact ⟨a^j/a^n,by simp⟩

end Lift
end FeedbackProof
end
