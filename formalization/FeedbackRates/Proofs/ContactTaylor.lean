module

public import FeedbackRates.Proofs.ContactCosts

/-!
# From transverse depth to a uniform bound in the direction variable

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


theorem frame.small (h : depth w c L R) (u0 : t 0 ≠ 0) (g : cone t)
    (b : frame w (t 1/t 0) u j U) (l : r ≤ j)
    (m : r < R) (v : K+j ≤ L)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (x : ∀ i, |c i| ≤ exp H)
    (y : ∀ i, |coordinate t (w i)| ≤ M)
    (z : paid w c t a M) (s : 0 ≤ σ) :
    |mixed w a u j r (t 1/t 0)| ≤ exp (2*H+2*U+(1+exp σ)*M-σ*K) := by
  let f (i : ι) := c i * along (w i) u ^ r * linear (w i) (t 1/t 0) u ^ (j-r)
  have d : moments w (fun i => c i * along (w i) u ^ r) (K+(j-r)) := by
    simpa [weight] using coeff_moments (e:=0) (r:=r) (K:=K+(j-r)) h (by omega) (by omega) u
  have o (k : ℕ) (b' : k < K) : ∑ i, f i * coordinate t (w i)^k = 0 :=
    d.jet g u0 u b'
  have c' (i : ι) : |f i| ≤ exp H * exp (2*U) := by
    unfold f
    rw [abs_mul,abs_mul,mul_assoc]
    exact mul_le_mul (x i) (b.product l i) (by positivity) (by positivity)
  obtain ⟨δ,δp,δb,a'⟩ := z
  have e : mixed w a u j r (t 1/t 0) = δ * atExp w f t := by
    rw [mixed,atExp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [a']
    unfold f
    ring
  rw [e,abs_mul,abs_of_pos δp]
  refine (mul_le_mul δb (short_sum o num c' y s) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

open Spectrum

theorem disk (h : depth w c L R) (u0 : t 0 ≠ 0) (g : cone t)
    (b : frame w (t 1/t 0) u j U) (v : K+j ≤ L)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (x : ∀ i, |c i| ≤ exp H)
    (y : ∀ i, |coordinate t (w i)| ≤ M) (mp : 0 ≤ M)
    (z : paid w c t a M) (s : 0 ≤ σ)
    (r : 0 ≤ ρ) (q : E ≤ R*ρ) (p : E ≤ σ*K)
    {w' : ℂ} (n : ‖w' - ((t 1/t 0 : ℝ):ℂ)‖ ≤ exp (-ρ)) :
    ‖(overC (polynomial w a u j)).eval w'‖ ≤
      exp (2*H+2*U+(1+exp σ)*M+2*j-E) := by
  apply disk_bound (R:=R) _ _ r q n
  · intro d i
    apply (b.basic i num (z.bound x y)).trans
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr s) mp]
  intro d i e
  exact (frame.small h u0 g b i e v num x y z s).trans
    (Real.exp_le_exp.mpr (by linarith only [p]))

end Contact
end LogMatrix.Patch
end FeedbackProof
end
