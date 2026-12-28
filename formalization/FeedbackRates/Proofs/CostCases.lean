module

public import FeedbackRates.Proofs.BalanceInterval
public import FeedbackRates.Proofs.RotationAlgorithm
public import FeedbackRates.Proofs.Repair

/-!
# Singular, constant-cost and ordered planar pairs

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

theorem necessary (p : regular A) (f : F A < L A) : F (normal A) < 1 := by
  apply (exists_strict (normal_unit p)).mp
  exact ⟨costs A,by simpa⟩

theorem cost_equal (p : regular A) (h : costs A 0 = costs A 1) :
    F A < L A ↔ F (normal A) < 1 := by
  refine ⟨necessary p,fun l => ?_⟩
  have e : exp (costs A 0) • normal A = A := by
    exact (show exp (costs A 0) • normal A = scale (normal A) (costs A) by
      ext1 i
      fin_cases i <;> simp [scale,h]).trans (restore A)
  obtain ⟨f,b⟩ := common_scale (normal A) (Real.exp_pos (costs A 0))
  rw [e] at f b
  rw [f,b,mul_lt_mul_iff_right₀ (Real.exp_pos _)]
  exact l.trans_le (unimod_L (normal_unit p))

def left (A : Family 2 2) := sInf (balanced (normal A))

theorem left_of (h : endpoints (normal A) a b) : left A = a := by
  rw [left,h.2.2.2,csInf_Icc h.2.1]

theorem shifted (p : regular A) (f : F (normal A) < 1) (h : 0 < t) :
    H (normal A) ![0,t] = ↑(t * left A) := by
  obtain ⟨a,b,e,j⟩ := prove_endpointInterval _ (normal_unit p) f
  rw [j,left_of e]
  simp only [avg,Matrix.cons_val_zero,Matrix.cons_val_one,mul_zero,zero_add]
  rw [min_eq_left (mul_le_mul_of_nonneg_right e.2.1 h.le),mul_comm]

theorem ordered (p : regular A) :
    F A < L A ↔
      K (normal A) ![0,costs A 1 - costs A 0] < H (normal A) ![0,costs A 1 - costs A 0] := by
  rw [← strict_iff (normal_unit p)]
  let B := scale (normal A) ![0,costs A 1 - costs A 0]
  have e : A = exp (costs A 0) • B := by
    apply (Rot.scale_difference A).trans
    apply congrArg (fun P : Family 2 2 => exp (costs A 0) • P)
    ext1 i
    fin_cases i <;> simp [duo,B,scale]
  obtain ⟨j,k⟩ := common_scale B (Real.exp_pos (costs A 0))
  rw [← e] at j k
  rw [j,k,mul_lt_mul_iff_right₀ (Real.exp_pos _)]

end Cut

theorem prove_equalCosts :
  ∀ A : Family 2 2, (¬ regular A → F A = L A) ∧ (regular A →
    unimod (normal A) ∧ scale (normal A) (costs A) = A ∧
    (F A < L A → F (normal A) < 1) ∧
    (costs A 0 = costs A 1 → (F A < L A ↔ F (normal A) < 1))) := by
  intro A
  exact ⟨(prove_planarUnit 2 (by decide) A).2,fun p =>
    ⟨Plane.normal_unit p,Plane.restore A,Cut.necessary p,Cut.cost_equal p⟩⟩

end FeedbackProof
end
