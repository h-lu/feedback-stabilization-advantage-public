module

public import FeedbackRates.Proofs.OrbitLimit

/-!
# Discarding exterior off-diagonal entries by simultaneous similarities

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

def grade (a b i : Fin d) := min i.val a.val + (i.val - b.val)
def multiplier (a b : Fin d) (n : ℕ) (i : Fin d) : ℝ := (grade a b i + (1:ℝ))^n

theorem reduce_lim (a b : Fin d) (h : P.IsUpperTriangular) :
    Tendsto (fun n => Matrix.diagonal (multiplier a b n) * P *
      Matrix.diagonal (multiplier a b n)⁻¹) atTop (𝓝 (keep a b P)) := by
  apply entry_lim.mpr
  intro i j
  let f (i) := (grade a b i:ℝ)+1
  have e (n : ℕ) : (Matrix.diagonal (multiplier a b n) * P *
      Matrix.diagonal (multiplier a b n)⁻¹) i j = (f i/f j)^n * P i j := by
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.inv_apply,div_pow,div_eq_mul_inv]
    exact mul_right_comm _ _ _
  simp only [e,keep,mask,Matrix.of_apply,true_and]
  by_cases l : j < i
  · simp [h l]
  by_cases m : (a ≤ i ∧ i ≤ b ∧ a ≤ j ∧ j ≤ b) ∨ i = j
  · have p : grade a b i = grade a b j := by unfold grade; omega
    have u : f i = f j := by simp [f,p]
    have v : 0 < f j := by unfold f; positivity
    simp [m,u,div_self v.ne']
  have p : grade a b i < grade a b j := by unfold grade; omega
  have x : 0 < f i := by unfold f; positivity
  have t : f i < f j := by unfold f; gcongr
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg x.le (x.trans t).le)
    ((div_lt_one (x.trans t)).mpr t)
  simpa [m] using z.mul_const (P i j)

theorem drop_exterior [NeZero d] (a b : Fin d) (h : upper A) (e : 1 ≤ F A) :
    1 ≤ F (fun i => keep a b (A i)) := by
  let B (n) := change (Matrix.diagonal (multiplier a b n))
    (Matrix.diagonal (multiplier a b n)⁻¹) A
  apply F_closed (A := B) _ (fun i => reduce_lim _ _ (h i))
  intro n
  have k : Matrix.diagonal (multiplier a b n)⁻¹ * Matrix.diagonal (multiplier a b n) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have v (j : Fin d) : 0 < multiplier a b n j := by unfold multiplier; positivity
    simp only [Pi.inv_apply,inv_mul_cancel₀ (v _).ne',Matrix.diagonal_one]
  exact e.trans_eq (rates_change _ k).symm

def system (A : Family 2 d) (a b : Fin d) := fun i : Fin 2 =>
  factor A b [i] • D A a b [i]

theorem system_prod (h : upper A) (a b : Fin d) (w : Word 2) :
    prod (system A a b) w = factor A b w • D A a b w := by
  induction w with
  | nil => simp [factor]
  | cons i w ih =>
    rw [prod_cons,ih,system,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ← append h,← factor_append h]
    rfl

theorem system_no_gap [NeZero d] (r : regular A) (h : upper A) (a b : Fin d) (e : L A ≤ F A) :
    1 ≤ F (system A a b) := by
  let B (i) := (|A i b b| / L A) • fraction (A i) b
  have g : upper B := fun i => scalar_upper _ (frac_upper _ (h i))
  have z : system A a b = (fun i => keep a b (B i)) := by
    ext1 i
    simp [system,factor,D,B,keep,mask_smul]
  rw [z]
  apply drop_exterior _ _ g
  have k : F A ≤ L A * F B := by
    apply (factor_bound (Plane.regular_L r) _).1
    intro i
    have p := Plane.regular_L r
    have t := diag_pos r h [i] b
    simp only [prod_cons,prod_nil,Matrix.one_mul] at t
    refine ⟨A i b b / |A i b b| * L A,?_,?_⟩
    · rw [abs_mul,abs_div,abs_abs,div_self t.ne',abs_of_pos p,one_mul]
    unfold B
    rw [fraction,smul_smul,smul_smul]
    have q := abs_pos.mp t
    have f : A i b b / |A i b b| * L A * (|A i b b| / L A) * (A i b b)⁻¹ = 1 := by
      field_simp
    rw [f,one_smul]
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact e.trans k) (Plane.regular_L r)

end Couple
end FeedbackProof
end
