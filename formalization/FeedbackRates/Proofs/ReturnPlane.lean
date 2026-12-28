module

public import FeedbackRates.Proofs.Translation

/-!
# Two opposite translations exclude a uniformly nonshrinking orbit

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

variable {M : Set (Vec d)} {h u : ℝ}

theorem integer_step (p : 0 < t) (h : 0 ≤ s) :
    ∃ n : ℕ, 0 < n ∧ |s-n*t| ≤ t := by
  let k := ⌊s/t⌋₊
  have a := (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg h p.le))
  have b := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (s/t))
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  unfold k
  rw [Nat.cast_add,Nat.cast_one,abs_le]
  constructor <;> linarith

theorem jump (p : 0 < s) (q : t < 0) (x : ℝ) :
    ∃ v ∈ ({s,t} : Set ℝ), ∃ n : ℕ, 0 < n ∧ |x+n*v| ≤ max s (-t) := by
  rcases le_total 0 x with h|h
  · obtain ⟨n,l,r⟩ := integer_step (neg_pos.mpr q) h
    exact ⟨t,by simp,n,l,by rw [show x+(n:ℝ)*t = x-n*(-t) by ring]; exact r.trans (le_max_right _ _)⟩
  obtain ⟨n,l,r⟩ := integer_step p (neg_nonneg.mpr h)
  exact ⟨s,by simp,n,l,by rw [← abs_neg,neg_add' x]; exact r.trans (le_max_left _ _)⟩

theorem translate_n (e : a < b) (ya : y a = 0) (yb : y b = 1)
    (m : ∀ x ∈ M, (x a + s*x b) • axis a + x b • y ∈ M)
    (x' : x ∈ M) (n : ℕ) (p : 0 < n) :
    (x a + n*s*x b) • axis a + x b • y ∈ M := by
  induction n, p using Nat.le_induction with
  | base => simpa using m x x'
  | succ n _ ih =>
    have t := m _ ih
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis_self,mul_one,ya,yb,
      show axis a b = 0 by simp [axis,e.ne'],mul_zero,add_zero,zero_add] at t
    rw [Nat.cast_add,Nat.cast_one,show x a + (n+1:ℝ)*s*x b = x a + n*s*x b + s*x b by ring]
    exact t

theorem reduce (e : a < b) (ya : y a = 0) (yb : y b = 1)
    (p : 0 < s) (q : t < 0)
    (m : ∀ v ∈ ({s,t} : Set ℝ), ∀ x ∈ M, (x a + v*x b) • axis a + x b • y ∈ M)
    (x' : x ∈ M) (z : x b ≠ 0) :
    ∃ w ∈ M, ‖w‖ ≤ |x b| * (max s (-t)*‖axis a‖ + ‖y‖) := by
  obtain ⟨v,i,n,l,r⟩ := jump p q (x a / x b)
  refine ⟨_,translate_n e ya yb (m v i) x' n l,(norm_add_le _ _).trans ?_⟩
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add,← mul_assoc]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have b' := mul_le_mul_of_nonneg_left r (abs_nonneg (x b))
  rwa [← abs_mul,mul_add,mul_div_cancel₀ _ z,mul_comm (x b) ((n:ℝ)*v)] at b'

theorem project_last (r : regular A) (h : upper A) (e : a < b) (w : Word 2) (x : Vec d) :
    (diagonalPart A a b w).mulVec x b = factor A b w * x b := by
  rw [diagonalPart,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,E_col,E_col]
  simp [coordinate r h,axis,Pi.single_eq_of_ne e.ne']

theorem project_first (h : upper A) (a b : Fin d) (w : Word 2) :
    (diagonalPart A a b w).mulVec (axis a) =
      (factor A b w * ratio A a b w) • axis a := by
  rw [diagonalPart,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec,col_a h,Matrix.mulVec_smul,Matrix.sub_mulVec,Matrix.one_mulVec,
    E_col,axis_self,one_smul,sub_self,smul_zero,zero_add,smul_smul]

end Couple
end FeedbackProof
end
