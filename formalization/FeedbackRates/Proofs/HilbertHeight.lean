module

public import FeedbackRates.Proofs.HilbertDenominator

/-!
# One height bound for the full orbit of a quadratic measurement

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


theorem coupling_cleared (p : 0 < n) {q : ℚ} {w : A} (v : w^n = q) (g f : G) :
    clears (clearing n q) (coupling n w g f) := by
  have h (u : G) (i j : Fin n) :
      IsIntegral ℤ ((clearing n q:A)*u (kernel n w i j)) := by
    simpa only [map_mul,map_natCast] using (kernel_cleared p v i j).map u
  intro i j
  rw [coupling,Matrix.add_apply,transpose_apply,Matrix.map_apply,Matrix.map_apply,mul_add]
  exact (h _ _ _).add (h _ _ _)

theorem cleared (q : Shape ι) (p : 0 < n) {s : ι → ℚ}
    (v : ∀ i, r i^n = s i) (d : ∀ i, (s i).den ≤ n) (u : ∀ i, ((s i)⁻¹).den ≤ n) (g f : G) :
    ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ exp (36*n) ∧ clears k (discrepancy q n r g f) := by
  have b (i : ι) := coupling_cleared p (v i) g f
  have a (i : ι) := (cost n (s i) (d i) (u i)).1
  have w (i : ι) := (cost n (s i) (d i) (u i)).2
  refine ⟨_,?_,?_,((b q.a).mul (b q.b)).sub ((b q.c).mul (b q.d))⟩
  · exact Nat.mul_pos (Nat.mul_pos (a _) (a _)) (Nat.mul_pos (a _) (a _))
  simp only [Nat.cast_mul]
  calc
    _ ≤ (exp (9*n)*exp (9*n))*(exp (9*n)*exp (9*n)) := by gcongr <;> apply w
    _ = exp (36*n) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

theorem size (q : Shape ι) (p : 2 ≤ n) (h : marked n t r)
    (w : ∀ i, exp |t i| ≤ n) (g f τ : G) :
    limitOn (conjugate (discrepancy q n r g f) τ) (exp (36*n)) := by
  rw [observed_at]
  have a (i : ι) := coupled_size p h w i (τ*g) (mirror τ*f)
  have b := ((a q.a).mul (a q.b) (by positivity)).sub ((a q.c).mul (a q.d) (by positivity))
  simp only [measured,conjugate,discrepancy,test,Matrix.map_sub _ (map_sub (included _)),Matrix.map_mul]
  have v : (2:ℝ) ≤ n := by exact_mod_cast p
  have y : (n:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp n]
  refine b.mono ?_
  calc
    _ = 2*(n:ℝ)^9 := by ring
    _ ≤ (exp n)*(exp n)^9 := by gcongr; linarith
    _ ≤ exp (36*n) := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

theorem height (q : Shape ι) [Fintype ι] (v : ∀ i, rationalExp (t i)) :
    ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r → ∀ g f,
      controlled (discrepancy q n r g f) (36*n) := by
  choose s h using v
  have d := eventually_all.mpr (fun i => eventually_ge_atTop (s i).den)
  have b := eventually_all.mpr (fun i => eventually_ge_atTop ((s i)⁻¹).den)
  filter_upwards [eventually_ge_atTop 2,d,b,large 0 t] with n a d b y
  intro r u g f
  have p : 0 < n := by omega
  exact ⟨cleared q p (fun i => constant_power p (h i) (u i).2) d b g f,
    fun τ => size q a u y.1 g f τ⟩

end Hilbert
end Kummer
end FeedbackProof
end
