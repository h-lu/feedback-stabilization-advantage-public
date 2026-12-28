module

public import FeedbackRates.Proofs.KnotExact
public import Mathlib.NumberTheory.DiophantineApproximation.Hurwitz

/-!
# Long repetitions of an irrational mechanical prefix from Hurwitz approximation

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace SpecialEnd
open Real (log exp)
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}
open Mech

structure Good (x : ℝ) (p q J : ℕ) : Prop where
  pos : 0 < x
  irr : Irrational x
  large : 5*J < q
  close : (11/5:ℝ)*q*|(q:ℝ)*x-p| < 1

theorem good_exists (hx : 1/2 < x) (lx : x < 1) (ix : Irrational x) (J : ℕ) :
    ∃ p q : ℕ, Good x p q J := by
  let S := (Set.Iic (10*J)).prod (Set.Iic (5*J))
  have f : S.Finite := (Set.finite_Iic _).prod (Set.finite_Iic _)
  obtain ⟨u,h,o⟩ := (Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational ix).exists_notMem_finite (f.image (fun g => (g.1:ℚ)/g.2))
  let q := u.den
  have lq : (1:ℝ) ≤ q := Nat.one_le_cast.mpr u.den_pos
  have g : 11/5 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  change |x-(u:ℝ)| < 1/(Real.sqrt 5 * (q:ℝ)^2) at h
  have z : |x-(u:ℝ)| < 1/2 := by
    apply h.trans
    have t : 2 < Real.sqrt 5 * (q:ℝ)^2 :=
      (show 2 < Real.sqrt 5 by linarith).trans_le
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lq))
    exact one_div_lt_one_div_of_lt (by norm_num) t
  have pu : 0 < u.num := Rat.num_pos.mpr (Rat.cast_pos.mp
    (by linarith [(abs_lt.mp z).2] : (0:ℝ) < u))
  let p := u.num.natAbs
  have e : (u:ℝ) = (p:ℝ)/q := by
    rw [Rat.cast_def,← Int.cast_natCast p,Int.natAbs_of_nonneg pu.le]
  have pq : (p:ℝ) < 2*q := (div_lt_iff₀ (by linarith : (0:ℝ) < q)).mp
    (by rw [← e]; linarith [(abs_lt.mp z).1])
  refine ⟨p,q,by linarith,ix,?_,?_⟩
  · by_contra! m
    have pp : p < 2*q := by exact_mod_cast pq
    refine o ⟨(p,q),⟨show p ≤ 10*J by omega,m⟩,?_⟩
    apply Rat.cast_inj (α := ℝ) |>.mp
    dsimp only
    push_cast
    exact e.symm
  have qq : (0:ℝ) < q := by linarith
  have E : (q:ℝ)*x-p = q*(x-u) := by rw [e,mul_sub,mul_div_cancel₀ _ qq.ne']
  rw [E,abs_mul,abs_of_pos qq]
  have t := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 5*(q:ℝ)^2)).mp h
  calc
    _ ≤ Real.sqrt 5*q*((q:ℝ)*|x-u|) := by gcongr
    _ = |x-u| * (Real.sqrt 5*(q:ℝ)^2) := by ring
    _ < 1 := t

theorem int_zero {z : ℤ} (e : |(z:ℝ)| < 1) : z = 0 := by
  by_contra k
  have u : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs k
  linarith

variable {J : ℕ} (g : Good x p q J)
include g

theorem Good.hq : 0 < q := by have := g.large; omega

theorem Good.small : |(q:ℝ)*x-p| < 1/2 := by
  have e : (1:ℝ) ≤ q := Nat.one_le_cast.mpr g.hq
  nlinarith [g.close,abs_nonneg ((q:ℝ)*x-p)]

theorem Good.stable (lo : i ≤ q+J) (y : ℕ)
    (h : |(i:ℝ)*x-y| ≤ |(q:ℝ)*x-p|) :
    (q:ℝ)*((i:ℝ)*x-y) = i*((q:ℝ)*x-p) := by
  have u : ((i:ℝ)+q) ≤ 11/5*q := by
    have a : 5*(J:ℝ) < q := by exact_mod_cast g.large
    have b : (i:ℝ) ≤ q+J := by exact_mod_cast lo
    linarith
  have e : |(((i:ℤ)*p-q*y:ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (i:ℝ)*p-q*y = q*((i:ℝ)*x-y) - i*((q:ℝ)*x-p) by ring]
    apply lt_of_le_of_lt (abs_sub _ _) _
    rw [abs_mul,abs_mul (i:ℝ) ((q:ℝ)*x-p),abs_of_nonneg (Nat.cast_nonneg q),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)]
    exact lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_right u (abs_nonneg ((q:ℝ)*x-p)),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) q)]) g.close
  have z : (i:ℝ)*p-q*y=0 := by exact_mod_cast int_zero e
  linarith

end SpecialEnd
end FeedbackProof
end
