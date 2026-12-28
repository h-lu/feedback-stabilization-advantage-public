module

public import FeedbackRates.Proofs.ClausBarrier

/-!
# Completing an ordinary word to balance both exterior multipliers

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

def lengthX := (tape K.x w).length
def completed := repeatWord [beta k] (lengthX K w) ++ w.map (Fin.castAdd 2)

theorem prod_ordinary :
    prod (ordinary K) w = ((R K)⁻¹)^lengthX K w • prod (tiles K) w := by
  induction w with
  | nil => simp [lengthX]
  | cons i w h =>
    rw [prod_cons,h,prod_cons,ordinary,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [p,lengthX,tape_cons,List.length_append,pow_add,inv_pow,mul_comm]

theorem col_tiles :
    (prod (tiles K) w).mulVec firstVec = ((R K)^lengthX K w)^2 • firstVec := by
  rw [tiles_start]
  congr 1
  induction w with
  | nil => simp [lengthX]
  | cons i w h =>
    have h' : (tiles K i).IsUpperTriangular := fun _ _ e => tile_upper K i _ _ e
    rw [prod_cons,diagonal_mul (triangular_prod (tile_upper K) w) h',h,
      show tiles K i 0 0 = (p K i)^2 by simp [tiles,lift]]
    simp only [p,lengthX,tape_cons,List.length_append,pow_add,mul_pow,mul_comm]

theorem prod_complete {z : Vec 6} (qz : z 5 = 1) :
    prod (assemble K z) (completed K w) =
    prod (tiles K) w * ((((R K^2)^lengthX K w)⁻¹) • (1:Mat 6) +
      (1-((R K^2)^lengthX K w)⁻¹) • down z) := by
  have a : assemble K z ∘ Fin.castAdd 2 = ordinary K := funext (as_left K z)
  rw [completed,prod_append,prod_map,a,prod_ordinary,prod_repeat,prod_cons,prod_nil,
    Matrix.one_mul,as_Y,Y_pow qz]
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_pow,
      inv_mul_cancel₀ (pos K).ne',one_pow,one_smul]


theorem complete_top {z : Vec 6} (qz : z 5 = 1) :
    (prod (assemble K z) (completed K w)).mulVec firstVec = firstVec := by
  rw [prod_complete K w qz,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,down_apply,top_bot,zero_smul,smul_zero,add_zero,Matrix.one_mulVec,
    Matrix.mulVec_smul,col_tiles,smul_smul,← pow_mul,← pow_mul,
    Nat.mul_comm (lengthX K w),inv_mul_cancel₀ (pow_pos (pos K) _).ne',one_smul]

theorem complete_seed {z : Vec 6} (qz : z 5 = 1) :
    (prod (assemble K z) (completed K w)).mulVec z = (prod (tiles K) w).mulVec z := by
  rw [prod_complete K w qz,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,down_apply,qz,one_smul,Matrix.one_mulVec,← add_smul,
    add_sub_cancel,one_smul]

theorem from_negative (u : Word k) (h : score K e u < 0) :
    F (assemble K (initial K e)) < 1 := by
  have f : ∀ t ∈ Set.range (completed K),
      (prod (assemble K (initial K e)) t).mulVec (initial K e) 5 = 1 := by
    rintro _ ⟨w,rfl⟩
    rw [complete_seed K w (inz _ _),action]
    simp [vec]
  refine gain (big K) (ob K) (inz K e) (alpha k) (beta k) (as_X _ _) (as_Y _ _)
    (Set.range (completed K)) ?_ f _ _ (mem_range_self [K.r]) (mem_range_self u) ?_ ?_
  · rintro _ ⟨w,rfl⟩
    exact complete_top _ _ (inz _ _)
  · rw [complete_seed _ _ (inz _ _)]
    exact fixed_positive K e
  rw [complete_seed _ _ (inz _ _)]
  exact h

theorem gain_iff (s : K.represents (fun e _ => halt e)) :
    halt e ↔ F (assemble K (initial K e)) < L (assemble K (initial K e)) := by
  rw [rate K (inz _ _)]
  constructor
  · intro h
    obtain ⟨w,g⟩ := (exists_word K e s).mp h
    exact from_negative K e w (negative K e w g)
  intro h
  exact by_contra fun n => h.not_ge (obstruction K e s n)

end Claus
end FeedbackProof
end
