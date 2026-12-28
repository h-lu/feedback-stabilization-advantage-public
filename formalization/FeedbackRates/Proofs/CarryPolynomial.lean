module

public import FeedbackRates.Proofs.CarryPowers

/-!
# Truncating integer powers on a centered interval at a fixed denominator cost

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Window
variable {X : Type}

variable (F : Frame X) {a b : X → ℕ} {s t : X → ℤ}

def partialSum (q : A) (d : ℕ) (s : ℤ) :=
  ∑ k ∈ Finset.range (d+1), (↑(Ring.choose s k : ℤ) : A) * (q-1)^k

def interpolate (q : A) (D : ℕ) (s : ℤ) := (q⁻¹)^D * partialSum q (2*D) (s+D)

theorem partial_eq (q : A) (l : m ≤ d) : partialSum q d m = q^m := by
  have e : partialSum q d m = partialSum q m m := by
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ l))
    intro k _ v
    rw [Ring.choose_natCast,Nat.choose_eq_zero_of_lt
      (show m < k from Nat.le_of_not_gt (fun a => v (Finset.mem_range.mpr a)))]
    simp
  rw [e,partialSum]
  have h := add_pow (q-1) 1 m
  simpa [Ring.choose_natCast,mul_comm] using h.symm

theorem centered {s : ℤ} (p : z ≠ 0) (h : s.natAbs ≤ D) :
    interpolate z D s = z^s := by
  have b : 0 ≤ s+D := by omega
  have l : (s+D).toNat ≤ 2*D := by omega
  rw [interpolate,← Int.toNat_of_nonneg b,partial_eq _ l,← zpow_natCast z,
    Int.toNat_of_nonneg b,zpow_add₀ p,zpow_natCast,inv_pow]
  rw [mul_left_comm,inv_mul_cancel₀ (pow_ne_zero D p),mul_one]

theorem clear_partial (e : binomials F n s) {b : ℕ} (h : IsIntegral ℤ ((b:A)*(z-1)))
    (d : ℕ) :
    (fun x => ((n:A)^2*b)^d * partialSum z d (s x)) ∈ F.ring := by
  let N := (n:A)^2*b
  let J := fun k x => ((n:A)^2)^k * (↑(Ring.choose (s x) k : ℤ):A)
  have v : (fun x => N^d * partialSum z d (s x)) =
      ∑ k ∈ Finset.range (d+1), (fun _ : X => N^(d-k) * ((b:A)*(z-1))^k) * J k := by
    funext x
    rw [partialSum,Finset.mul_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun k v => ?_
    have k' := Nat.le_of_lt_succ (Finset.mem_range.mp v)
    rw [show N^d = N^(d-k)*N^k by rw [← pow_add,Nat.sub_add_cancel k']]
    simp only [Pi.mul_apply,N,J,mul_pow]
    ring
  rw [v]
  apply F.ring.sum_mem
  intro k _
  have t : IsIntegral ℤ N := ((isIntegral_natCast _).pow _).mul (isIntegral_natCast _)
  exact F.ring.mul_mem (F.const _ ((t.pow _).mul (h.pow _))) (e k)

def denom (n b c D : ℕ) := c^D * (n^2*b)^(2*D)

theorem clear_interpolation (e : binomials F n s) {b c : ℕ}
    (h : IsIntegral ℤ ((b:A)*(z-1))) (v : IsIntegral ℤ ((c:A)*z⁻¹)) :
    (fun x => (denom n b c D : A) * interpolate z D (s x)) ∈ F.ring := by
  have l := binomials_add F e (binomials_const F n D)
  have g := F.ring.mul_mem (F.const _ (v.pow D)) (clear_partial F l h (2*D))
  convert g using 1
  funext x
  simp only [Pi.mul_apply,denom,Nat.cast_mul,Nat.cast_pow,interpolate,mul_pow]
  ring

end Window

end Kummer
end FeedbackProof
end
