module

public import FeedbackRates.Proofs.ConeTails

/-!
# Evaluation of the planar strip as a difference of two one-dimensional series

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

theorem anchor_sum (h : seriesData a b r s) (u : Irrational (nu a b))
    (f : Frame (nu a b) σ A B) (t : Summable (layer a b r s σ A B)) :
    HasSum (fun j : ℕ => anchored a b r s σ A (j+1))
      (s * star a b r s - jump a r s * W a b r s σ A B) := by
  have g : HasSum (strip a b r s σ A) (W a b r s σ A B) :=
    (f.mix_inj.hasSum_iff (fun _ e => strip_none fun w => e (f.contains w))).mp t.hasSum
  let d (n : ℕ) := ∑' k, jump a r s * strip a b r s σ A (n,k)
  have q : HasSum d (jump a r s * W a b r s σ A B) := by
    have v := (g.mul_left (jump a r s)).summable
    exact v.prod.hasSum_iff.mpr (v.tsum_prod.symm.trans (g.mul_left _).tsum_eq)
  have e : d 0 = 0 := by
    simp [d,strip_none (off_zero _ _ _ _)]
  have k := (hasSum_nat_add_iff' 1).mpr q
  rw [Finset.sum_range_one,e,sub_zero] at k
  apply (((Mech.summable h).hasSum.mul_left s).sub k).congr_fun
  intro j
  simp only [d]
  rw [summand,← mul_assoc,← pow_succ',row h u f (Nat.succ_pos j),sub_sub_cancel]

theorem section_value (h : Frame (nu a b) 1 A B) (N : ℕ) (r s : ℝ) :
    ∑ i ∈ points (A.tilt B (nu a b)) N, layer a b r s 1 A B i =
      evaluate (A.base r s) (B.base r s) (A.twist a b) (B.twist a b)
        (sectionP (A.tilt B (nu a b)) N) := by
  classical
  rw [sectionP,map_sum]
  apply Finset.sum_congr rfl
  intro i m
  rw [layer,Function.comp_apply,strip,ite_eq_left ((h.wedge_mix _).mpr (mem_points.mp m).2),
    one_mul,atom,Beam.base_mix,Beam.twist_mix,evaluate,eval_atom,delta,map_sub,map_one,
    value,eval_atom,map_one,one_mul,mul_comm]

end Cone
end FeedbackProof
end
