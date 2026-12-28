module

public import FeedbackRates.Proofs.PatchPower

/-!
# Multiplying relations along a ruling of the cone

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

def slice (K : ℕ) (c a b : ι → ℝ) : Prop :=
  ∀ k < K, ∀ x : ℝ, ∑ i, c i * (a i + b i*x)^k = 0

variable {a b : ι → ℝ}

theorem slice.step (h : slice (K+1) c a b) (u : ℝ) :
    slice K (fun i => c i * (a i + b i*u)) a b := by
  intro k hk x
  have v := h (k+1) (by omega) x
  have g := differentiate_many (j:=1) (k:=k) (h (1+k) (by omega)) x
  simp only [pow_one] at g
  refine (show _ = _ + (u-x)*_ from ?_).trans (show
    (∑ i, c i * (a i + b i*x)^(k+1)) + (u-x)*(∑ i, c i * b i * (a i+b i*x)^k) = 0
      by rw [v,g,mul_zero,zero_add])
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem slice.iterate {j : ℕ} (h : slice (K+j) c a b) (u : ℝ) :
    slice K (fun i => c i * (a i+b i*u)^j) a b := by
  induction j generalizing K with
  | zero => simpa using h
  | succ j ih =>
    have v := (ih (K:=K+1) (by rwa [show K+1+j=K+(j+1) by omega])).step u
    simpa only [pow_succ,mul_assoc] using v

def first (w : ι → Cell) (x : ℝ) (i : ι) : ℝ := w i 0 + w i 1*x
def second (w : ι → Cell) (x : ℝ) (i : ι) : ℝ := w i 2 + w i 3*x

theorem moments.slice (h : moments w c K) (α : ℝ) :
    slice K c (first w α) (second w α) :=
  fun _ k x => h.real k α x

theorem moments.jet {j : ℕ} (h : moments w c (K+j)) (y : cone t) (v : t 0 ≠ 0)
    (u : ℝ) {k : ℕ} (hk : k < K) :
    ∑ i, c i * linear (w i) (t 1/t 0) u ^ j * coordinate t (w i)^k = 0 := by
  have r := (h.slice (t 1/t 0)).iterate u k hk (t 2/t 0)
  change ∑ i, c i * linear (w i) (t 1/t 0) u ^ j *
    linear (w i) (t 1/t 0) (t 2/t 0)^k = 0 at r
  simp_rw [y.normal v,mul_pow]
  refine Eq.trans ?_ (congrArg (fun z => z * (t 0)^k) r |>.trans (zero_mul _))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end LogMatrix.Patch
end FeedbackProof
end
