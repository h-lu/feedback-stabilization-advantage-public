module

public import FeedbackRates.Proofs.ConePeriodic

/-!
# Exact finite expression for the strip remainder when the endpoint is rational

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

theorem two_ratios {f g t : ℕ → ℝ} {z d : ℝ} {q : ℕ} (u : x < 1) (v : y < 1)
    (m : ∀ n, f (n+q) = x*f n + g n + t n) (w : ∀ n, g (n+q) = y*g n)
    (hf : HasSum f z) (ht : HasSum t d) :
    z = ((∑ n ∈ Finset.range q, f n) + d + (∑ n ∈ Finset.range q, g n)/(1-y))/(1-x) := by
  let a := ∑ n ∈ Finset.range q, f n
  let b := ∑ n ∈ Finset.range q, g n
  let T := z-a-x*z-d
  have k : HasSum g T := by
    apply ((((hasSum_nat_add_iff' q).mpr hf).sub (hf.mul_left x)).sub ht).congr_fun
    intro n
    simp only [m]
    ring
  have e : T-b = y*T :=
    ((hasSum_nat_add_iff' q).mpr k).unique ((k.mul_left y).congr_fun fun n => w n)
  have j : b/(1-y) = T := by
    rw [div_eq_iff (sub_pos.mpr v).ne']
    linarith only [e]
  change z = (a+d+b/(1-y))/(1-x)
  rw [j,eq_div_iff (sub_pos.mpr u).ne']
  unfold T
  ring

def slice (A : Beam) (f : ℕ → ℝ) := ∑ j ∈ Finset.range A.q, f (j+1)

def approx (a b r s σ : ℝ) (A : Beam) :=
  (slice A (anchored a b r s σ A) + totalDrift r s A +
    slice A (adjust a b r s σ A) / (1-A.full a b r s)) / (1-A.base r s)

theorem Beam.Decays.lt (t : A.Decays a b r s c) (p : 0 < c) :
    A.base r s < 1 ∧ A.full a b r s < 1 := by
  have k := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos A.positive p))
  exact ⟨t.1.trans_lt k,t.2.trans_lt k⟩

theorem remainder_formula (h : seriesData a b r s) (u : Irrational (nu a b))
    (f : Frame (nu a b) σ A B) (p : 0 < c) (e : A.Decays a b r s (2*c))
    (g : B.Decays a b r s (2*c)) :
    W a b r s σ A B = (s * star a b r s - approx a b r s σ A) / jump a r s := by
  have v := anchor_sum h u f (layer_sum h f p e g)
  obtain ⟨r₁,r₂⟩ := e.lt (by positivity)
  have t : s * star a b r s - jump a r s * W a b r s σ A B = approx a b r s σ A := by
    exact two_ratios (g := fun j => adjust a b r s σ A (j+1)) (q := A.q) r₁ r₂
      (fun n => by rw [show n+A.q+1=n+1+A.q by omega,anchor_shift h f (Nat.succ_pos _)])
      (fun n => by rw [show n+A.q+1=n+1+A.q by omega,adjust_shift h f (Nat.succ_pos _)])
      v (sum_drift h A)
  rw [eq_div_iff (jump_ne h),← t,sub_sub_cancel,mul_comm]

end Cone
end FeedbackProof
end
