module

public import FeedbackRates.Proofs.BandTaylor
public import FeedbackRates.Proofs.ProductEnergy

/-!
# Exceptional coordinates in sums of signed integer symbols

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

variable {Δ : Type} [Fintype X] [Fintype Δ] [DecidableEq Δ] {N P : ℕ} {b : X → ι → ℤ}

def balanced (n P : ℕ) (b : X → ι → ℤ) :=
  (∀ x, short n P (b x)) ∧ ∃ e : X ≃ X, ∀ x i, b (e x) i = -b x i

def total (b : X → ι → ℤ) (x : Δ → X) (i : ι) := ∑ j, b (x j) i

omit [Fintype ι] in
theorem moment (p : 0 < n) (u : 0 < P) (h : balanced n P b) (i : ι) :
    ∑ x : Δ → X, (↑(total b x i):ℝ)^2 ≤
      Fintype.card (Δ → X) * (Fintype.card Δ * ((P:ℝ)*n)^2) := by
  obtain ⟨w,e,v⟩ := h
  let t := (P:ℝ)*n
  have y : 0 < t := by unfold t; positivity
  let f (x : X) := (b x i:ℝ)/t
  have k (x) : |f x| ≤ 1 := by
    have s : |b x i| ≤ (P:ℤ)*n := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast w x i
    unfold f
    rw [abs_div,abs_of_pos y,div_le_one y]
    unfold t
    exact_mod_cast s
  have a (x : Δ → X) : (∑ j, f (x j))^2 = (total b x i:ℝ)^2/t^2 := by
    simp only [f,total,Int.cast_sum,← Finset.sum_div,div_pow]
  have s := Window.variance (ι:=Δ) f e (fun x => by simp [f,v,neg_div]) k
  simp only [a,← Finset.sum_div] at s
  rw [div_le_iff₀ (by positivity : 0 < t^2),mul_assoc] at s
  exact s

def tail (b : X → ι → ℤ) (D n : ℕ) (i : ι) :=
  Finset.univ.filter (fun x : Δ → X => D*n < (total b x i).natAbs)

omit [Fintype ι] in
theorem tail_size (p : 0 < n) (u : 0 < P) (h : balanced n P b) (i : ι) :
    (tail (Δ:=Δ) b (N*P) n i).card * N^2 ≤ Fintype.card (Δ → X) * Fintype.card Δ := by
  have l (x : Δ → X) (r : x ∈ tail b (N*P) n i) :
      (N:ℝ)*(P*n:ℝ) ≤ |(total b x i:ℝ)| := by
    have v : (↑(N*P*n):ℤ) ≤ |total b x i| := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast (Finset.mem_filter.mp r).2.le
    rw [← mul_assoc]
    exact_mod_cast v
  have v := Window.exceptions (fun x : Δ → X => (total b x i:ℝ))
    (by positivity) (moment p u h i) _ l
  rw [mul_pow,← mul_assoc,← mul_assoc] at v
  exact_mod_cast (le_of_mul_le_mul_right v (by positivity : (0:ℝ) < (P*n:ℝ)^2))

end Band

end Kummer
end FeedbackProof
end
