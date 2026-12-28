module

public import FeedbackRates.Proofs.PlaneSearch
public import FeedbackRates.Proofs.Scalar

/-!
# Recovering the lower endpoint by rational changes of the second letter

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

def slope (A : Family 2 2) (u : ℝ) := log u + costs A 1 - costs A 0
def boost (A : Family 2 2) (u : ℝ) := scale A ![0,log u]

theorem boost_eq (A : Family 2 2) (u : ℝ) :
    boost A u = exp (costs A 0) • scale (normal A) ![0,slope A u] := by
  rw [boost,remove]
  ext1 i
  rw [Pi.smul_apply,scale,scale,smul_smul,← Real.exp_add]
  fin_cases i <;> simp [slope]

theorem boost_rates (A : Family 2 2) (u : ℝ) :
    F (boost A u) = exp (costs A 0) * F (scale (normal A) ![0,slope A u]) ∧
    L (boost A u) = exp (costs A 0) * L (scale (normal A) ![0,slope A u]) := by
  rw [boost_eq]
  exact common_scale _ (Real.exp_pos _)

theorem boost_formula (p : regular A) (f : F (normal A) < 1) (b : 0 < slope A u)
    (h : F (boost A u) < L (boost A u)) :
    log (L (boost A u)) = costs A 0 + slope A u * left A := by
  obtain ⟨a,l⟩ := boost_rates A u
  rw [a,l,mul_lt_mul_iff_right₀ (Real.exp_pos _)] at h
  have v := strict_H (normal_unit p) h
  rw [shifted p f b,EReal.coe_eq_coe_iff] at v
  rw [l,Real.log_mul (Real.exp_pos _).ne' (L_pos (normal_unit p) _).ne',Real.log_exp,v]

theorem boost_exists (p : regular A) (f : F (normal A) < 1) :
    ∃ u : ℚ, 0 < u ∧ 0 < slope A u ∧ F (boost A u) < L (boost A u) := by
  have g := normal_unit p
  have b := regular_F (unimod_regular g)
  have a : log (F (normal A)) < 0 := Real.log_neg b f
  obtain ⟨u,l,r⟩ := exists_rat_btwn (Real.exp_lt_exp.mpr
    (show costs A 0 - costs A 1 < costs A 0 - costs A 1 - log (F (normal A)) by linarith))
  have pu := (Real.exp_pos _).trans l
  have z : 0 < slope A u := by
    unfold slope; linarith [(Real.lt_log_iff_exp_lt pu).mpr l]
  refine ⟨u,Rat.cast_pos.mp pu,z,?_⟩
  obtain ⟨s,t⟩ := boost_rates A u
  rw [s,t,mul_lt_mul_iff_right₀ (Real.exp_pos _)]
  have c : scale (normal A) (fun _ => 0) = normal A := by ext1; simp [scale]
  have z' := cost_difference (A := normal A) (c := ![0,slope A u]) (b := fun _ => 0)
    (C := slope A u) (by intro i; fin_cases i <;> simp [z.le])
  have y := cost_difference (A := normal A) (b := ![0,slope A u]) (c := fun _ => 0)
    (C := 0) (by intro i; fin_cases i <;> simp [z.le])
  rw [c] at z' y
  rw [Real.exp_zero,one_mul,one_mul] at y
  apply lt_of_lt_of_le _ ((unimod_L g).trans y.2)
  apply z'.1.trans_lt
  rw [← Real.exp_log b,← Real.exp_add,Real.exp_lt_one_iff]
  unfold slope
  linarith [(Real.log_lt_iff_lt_exp pu).mpr r]

theorem common_gain (A : Family 2 2) (h : 0 < a) :
    F (extend A (fun _ (_ : Fin 1) => a)) < L (extend A (fun _ (_ : Fin 1) => a)) ↔
      F A < L A ∧ a < L A := by
  change radius true _ < radius false _ ↔ _
  rw [Block.single true A h,Block.single false A h]
  change max (F A) a < max (L A) a ↔ _
  rw [lt_max_iff,or_iff_left (not_lt.mpr (le_max_right _ _)),max_lt_iff]

theorem recover_iff (p : regular A) (f : F (normal A) < 1) (q : ℚ) :
    (q:ℝ) < left A ↔ ∃ u s : ℚ, 0 < u ∧ 0 < s ∧ 0 < slope A u ∧
      costs A 0 + slope A u * q < log s ∧
      F (extend (boost A u) (fun _ (_ : Fin 1) => s)) <
        L (extend (boost A u) (fun _ (_ : Fin 1) => s)) := by
  constructor
  · intro a
    obtain ⟨u,pu,h,k⟩ := boost_exists p f
    have e := boost_formula p f h k
    have l : costs A 0 + slope A u * q < log (L (boost A u)) := by
      rw [e]; exact add_lt_add_right (mul_lt_mul_of_pos_left a h) _
    obtain ⟨s,b,c⟩ := exists_rat_btwn ((Real.lt_log_iff_exp_lt
      (regular_L (scaled_regular p _))).mp l)
    have ps := (Real.exp_pos _).trans b
    exact ⟨u,s,pu,Rat.cast_pos.mp ps,h,(Real.lt_log_iff_exp_lt ps).mpr b,
      (common_gain _ ps).mpr ⟨k,c⟩⟩
  rintro ⟨u,s,_,ps,h,l,r⟩
  obtain ⟨k,c⟩ := (common_gain _ (Rat.cast_pos.mpr ps)).mp r
  have e := l.trans (Real.log_lt_log (Rat.cast_pos.mpr ps) c)
  rw [boost_formula p f h k,add_lt_add_iff_left,mul_lt_mul_iff_right₀ h] at e
  exact e

end Cut
end FeedbackProof
end
