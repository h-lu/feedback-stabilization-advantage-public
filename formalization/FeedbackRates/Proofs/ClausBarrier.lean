module

public import FeedbackRates.Proofs.ClausRate

/-!
# A nonnegative observation after every suffix of ordinary tiles

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Hist Pivot
variable (K : Kit k) (e : ℕ) (w : Word k)

open Couple
variable {P : Mat 6}

theorem at_end (h : P.IsUpperTriangular) (x : Vec 6) :
    P.mulVec x 5 = P 5 5 * x 5 := by
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single 5]
  · intro i _ e
    rw [show P 5 i = 0 from h (show i < 5 by omega),zero_mul]
  simp

theorem at_start (h : P.IsUpperTriangular) : P.mulVec firstVec = P 0 0 • firstVec := by
  rw [firstVec,axis,Matrix.mulVec_single_one]
  funext i
  change P i 0 = _
  by_cases e : i = 0
  · simp [e]
  simp [show P i 0 = 0 from h (show 0 < i by omega),e]

theorem tiles_start : (prod (tiles K) w).mulVec firstVec =
    prod (tiles K) w 0 0 • firstVec := at_start (triangular_prod (tile_upper K) _)

theorem tile_pos : 0 < prod (tiles K) w 0 0 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h : (tiles K i).IsUpperTriangular := fun j r e => tile_upper K i j r e
    rw [prod_cons,diagonal_mul (triangular_prod (tile_upper K) w) h]
    exact mul_pos ih (pow_pos (zero_lt_one.trans (xp K i)) 2)

def Safe (x : Vec 6) := ∀ w : Word k, 0 ≤ dotProduct (observe K) ((prod (tiles K) w).mulVec x)

theorem Safe.add {x y : Vec 6} (h : Safe K x) (g : Safe K y) : Safe K (x+y) := by
  intro w
  rw [Matrix.mulVec_add,dotProduct_add]
  exact add_nonneg (h w) (g w)

theorem Safe.smul {x : Vec 6} (h : Safe K x) {s : ℝ} (g : 0 ≤ s) : Safe K (s • x) := by
  intro w
  rw [Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  exact mul_nonneg g (h w)

theorem safe_axis : Safe K firstVec := by
  intro w
  rw [tiles_start,dotProduct_smul,coord_axis,ob,smul_eq_mul,mul_one]
  exact (tile_pos K w).le

theorem stable {x z : Vec 6} (sz : Safe K z) (sx : Safe K x) (p : 0 ≤ x 5)
    (i : Fin (k+2)) : Safe K ((assemble K z i).mulVec x) := by
  have g := pos K
  have v : 1 < R K^2 := one_lt_pow₀ (big K) (by decide)
  induction i using cases3 with
  | tile i =>
    rw [as_left,ordinary,Matrix.smul_mulVec]
    apply Safe.smul _ _ (inv_nonneg.mpr (zero_lt_one.trans (xp K i)).le)
    intro u
    rw [Matrix.mulVec_mulVec,← prod_cons]
    exact sx _
  | expand =>
    rw [as_X,X_action]
    have b : 0 ≤ dotProduct (observe K) x := by simpa using sx []
    exact Safe.smul _ (Safe.add _ sx (Safe.smul _ (safe_axis _)
      (mul_nonneg (sub_nonneg.mpr v.le) b))) (by positivity)
  | collapse =>
    rw [as_Y,Y_action]
    exact Safe.smul _ (Safe.add _ (Safe.smul _ sx (by positivity)) (Safe.smul _ sz
      (mul_nonneg (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ v).le) p))) g.le

theorem all {z : Vec 6} (qz : z 5 = 1) (sz : Safe K z) (u : Word (k+2)) :
    Safe K ((prod (assemble K z) u).mulVec z) := by
  induction u using List.reverseRecOn with
  | nil => simpa
  | append_singleton u i ih =>
    rw [prod_act,prod_cons,prod_nil,Matrix.one_mul]
    apply stable K sz ih
    rw [at_end (triangular_prod (triangular K z) _),qz,mul_one]
    exact (ends K qz u).1.le


theorem no_gain {z : Vec 6} (qz : z 5 = 1) (sz : Safe K z) : 1 ≤ F (assemble K z) := by
  have g := zero_lt_one.trans_le (size_ge (observe K))
  apply away (x := firstVec + z) pi_norm zero_lt_one (inv_pos.mpr g)
  intro u
  have h := triangular_prod (triangular K z) u
  rw [one_pow,mul_one,inv_le_iff_one_le_mul₀ g,mul_comm _ (size _)]
  rcases large_end K qz u with b|b
  · apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (size_ge _))
    refine le_trans ?_ (coord_pi _ 5)
    rw [at_end h,Pi.add_apply,top_bot,qz,zero_add,mul_one]
    exact b.trans (le_abs_self _)
  apply le_trans _ (dot_bound _ _)
  apply le_trans _ (le_abs_self _)
  rw [Matrix.mulVec_add,at_start h,dotProduct_add,dotProduct_smul,coord_axis,
    ob,smul_eq_mul,mul_one]
  exact b.trans (le_add_of_nonneg_right (by simpa using all K qz sz u []))

theorem obstruction (s : K.represents (fun e _ => halt e)) (n : ¬ halt e) :
    1 ≤ F (assemble K (initial K e)) :=
  no_gain K (inz K e) fun w => (positive K e w fun h => n ((exists_word K e s).mpr ⟨w,h⟩)).le

end Claus
end FeedbackProof
end
