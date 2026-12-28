module

public import FeedbackRates.Proofs.Completion

/-!
# One-coordinate similarities along the expanding word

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

open Matrix
def dilation (a : Fin d) (t : ℝ) := (1-E a)+t • E a

theorem proj (a : Fin d) : E a * E a = E a := by
  change E a * vecMulVec (axis a) (axis a) = _
  rw [mul_vecMulVec,E_col,axis_self,one_smul]
  rfl

theorem dilation_mul (a : Fin d) (s t : ℝ) :
    dilation a s * dilation a t = dilation a (s*t) := by
  simp only [dilation,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,proj,sub_self,
    zero_add,smul_smul]
  rw [mul_comm s t]
  abel

theorem cancel (a : Fin d) (p : 0 < t) :
    dilation a t * dilation a t⁻¹ = 1 ∧ dilation a t⁻¹ * dilation a t = 1 := by
  simp [dilation_mul,mul_inv_cancel₀ p.ne',inv_mul_cancel₀ p.ne',show dilation a 1 = 1 by
    rw [dilation,one_smul,sub_add_cancel]]

theorem column (h : upper A) (a b : Fin d) (w : Word 2) :
    D A a b w * E a = ratio A a b w • E a := by
  rw [E,mul_vecMulVec,col_a h,smul_vecMulVec]

theorem conjugate (h : upper A) (a b : Fin d) (w : Word 2) (p : 0 < t) :
    dilation a t⁻¹ * D A a b w * dilation a t =
      dilation a t⁻¹ * D A a b w + ((1-t⁻¹) * ratio A a b w) • E a := by
  have y : dilation a t = 1 + (t-1) • E a := by rw [dilation,sub_smul,one_smul]; abel
  have f : dilation a t⁻¹ * E a = t⁻¹ • E a := by
    rw [dilation,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,proj,sub_self,zero_add]
  conv => lhs; rhs; rw [y]
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_assoc,column h,
    Matrix.mul_smul,f,smul_smul,smul_smul]
  congr 2
  field_simp

theorem dil_lim {u : ℕ → ℕ} (p : 1 < t) (l : Tendsto u atTop atTop) (a : Fin d) :
    Tendsto (fun n => dilation a (t ^ u n)⁻¹) atTop (𝓝 (1-E a)) := by
  have d := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans p).le)
    (inv_lt_one_of_one_lt₀ p)).comp l
  simpa only [dilation,Function.comp_def,inv_pow,zero_smul,add_zero] using
    (tendsto_const_nhds (x := 1-E a)).add (d.smul_const (E a))

def family (A : Family 2 d) (a b : Fin d) (X : Word 2) (u : ℕ → ℕ) (n : ℕ) :=
  let v := ratio A a b X ^ u n
  change (dilation a v⁻¹) (dilation a v) (system A a b)

theorem family_prod (h : upper A) (p : 1 < ratio A a b X) (u : ℕ → ℕ) (n : ℕ) (w : Word 2) :
    prod (family A a b X u n) w =
      factor A b w • (dilation a (ratio A a b X ^ u n)⁻¹ * D A a b w +
        ((1-(ratio A a b X ^ u n)⁻¹) * ratio A a b w) • E a) := by
  obtain ⟨e,f⟩ := cancel a (pow_pos (zero_lt_one.trans p) (u n))
  simp only [family,prod_change _ e f,system_prod h,Matrix.mul_smul,Matrix.smul_mul,
    conjugate h _ _ _ (pow_pos (zero_lt_one.trans p) (u n))]

def diagonalPart (A : Family 2 d) (a b : Fin d) (w : Word 2) : Mat d :=
  factor A b w • ((1-E a)*D A a b w + ratio A a b w • E a)

theorem fixed_realized {u : ℕ → ℕ} (z : Data A a b X Y l x) (t : Tendsto u atTop atTop)
    (w : Word 2) : realized (family A a b X u) (diagonalPart A a b w) := by
  refine ⟨fun _ => w,?_⟩
  have d := dil_lim z.high t a
  have c : Tendsto (fun n => (ratio A a b X ^ u n)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans z.high).le)
        (inv_lt_one_of_one_lt₀ z.high)).comp t
  simp only [family_prod z.tri z.high]
  simpa only [sub_zero,one_mul,diagonalPart] using
    ((d.mul_const (D A a b w)).add (((c.const_sub 1).mul_const (ratio A a b w)).smul_const (E a))).const_smul
      (factor A b w)

end Couple
end FeedbackProof
end
