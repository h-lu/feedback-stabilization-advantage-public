module

public import FeedbackRates.Proofs.CasoratianBinomial
public import FeedbackRates.Proofs.HilbertDenominator

/-!
# Divisibility for the Hasse derivatives of the binomial polynomials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {D A l i j : ℕ} {R S : ℝ} {f g : ℂ[X]}

abbrev integral := (Int.castRingHom ℂ).range

def clears (D : ℕ) (f : ℂ[X]) :=
  ∀ k : ℕ, (D:ℂ)^k * f.coeff k ∈ integral

theorem bin_step (j : ℕ) :
    C ((j+1 : ℕ):ℂ) * bin (j+1) = X * bin j - C (j:ℂ) * bin j := by
  have u : (j+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [bin,Nat.cast_succ,← mul_assoc,← map_mul,mul_inv_cancel₀ u,map_one,one_mul,sub_mul]

theorem constantCoeff_bin (j : ℕ) : (bin (j+1)).constantCoeff = 0 := by
  induction j with
  | zero => simp [bin]
  | succ j h => rw [bin,map_mul,map_mul,h,mul_zero,mul_zero]

theorem bin_multiple (a : j ≤ A) :
    clears A.lcmUpto (bin j) ∧
    ∀ k : ℕ, (A.lcmUpto:ℂ)^(k-1) * ((j:ℂ) * (bin j).coeff k) ∈ integral := by
  induction j with
  | zero =>
    constructor
    · intro k
      by_cases u : k = 0
      · simp [u,bin]
      simp [bin,coeff_one,u]
    · simp
  | succ j ih =>
    obtain ⟨ih,ht⟩ := ih (by omega)
    have h (k : ℕ) : (A.lcmUpto:ℂ)^(k-1) *
        (((j+1:ℕ):ℂ) * (bin (j+1)).coeff k) ∈ integral := by
      rw [← coeff_C_mul,bin_step,coeff_sub,coeff_C_mul,mul_sub]
      apply integral.sub_mem _ (ht k)
      cases k with
      | zero => simp
      | succ k =>
        rw [coeff_X_mul,Nat.succ_sub_one]
        exact ih _
    refine ⟨?_,h⟩
    intro k
    cases k with
    | zero => rw [show (bin (j+1)).coeff 0 = 0 from constantCoeff_bin j,mul_zero]
              exact integral.zero_mem
    | succ k =>
      have w : j + 1 ∣ A.lcmUpto :=
        Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _,a⟩)
      obtain ⟨r,hr⟩ := w
      have z : (r:ℂ) ∈ integral := ⟨r,by simp⟩
      convert integral.mul_mem z (h (k+1)) using 1
      rw [pow_succ,Nat.succ_sub_one,hr,Nat.cast_mul]
      ring

theorem bin_clear (a : j ≤ A) (m : ℕ) :
    clears A.lcmUpto (taylor (m:ℂ) (bin j)) := by
  induction m generalizing j with
  | zero =>
    rw [Nat.cast_zero,taylor_zero]
    exact (bin_multiple a).1
  | succ m ih =>
    cases j with
    | zero =>
      simpa only [bin,taylor_one,map_one] using (bin_multiple (Nat.zero_le A)).1
    | succ j =>
      intro k
      rw [Nat.cast_succ,← taylor_taylor,pascal,map_add,coeff_add,mul_add]
      exact integral.add_mem (ih a k) (ih (by omega : j ≤ A) k)


theorem clears.mul (u : clears D f) (v : clears D g) : clears D (f * g) := by
  intro k
  rw [coeff_mul,Finset.mul_sum]
  apply integral.sum_mem
  intro ⟨i,j⟩ h
  obtain rfl : i+j = k := Finset.mem_antidiagonal.mp h
  dsimp
  rw [pow_add,mul_mul_mul_comm]
  exact integral.mul_mem (u i) (v j)

theorem clears.pow (u : clears D f) (b : ℕ) : clears D (f ^ b) := by
  induction b with
  | zero =>
    intro k
    by_cases h : k = 0
    · simp [h]
    simp [coeff_one,h]
  | succ b h =>
    rw [pow_succ]
    exact h.mul u

theorem balanced_clear (a : l < A * J) (m : ℕ) :
    clears A.lcmUpto (taylor (m:ℂ) (balanced J l)) := by
  have p : 0 < J := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a)
  have q := (Nat.div_lt_iff_lt_mul p).mpr a
  rw [balanced,taylor_mul,taylor_pow,taylor_pow]
  exact ((bin_clear q.le _).pow _).mul ((bin_clear (Nat.succ_le_of_lt q) _).pow _)

end LogMatrix.Casoratian
end FeedbackProof
end
