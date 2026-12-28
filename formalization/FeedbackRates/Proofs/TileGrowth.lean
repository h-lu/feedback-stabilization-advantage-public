module

public import FeedbackRates.Proofs.TileReturns

/-!
# Integer growth away from the matching words, including inserted doublings

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Kit
variable (K : Kit k)

def weight (e : ℕ) (w : Word k) := coeff (ordinary (K.M e)) K.f K.g w

theorem weight_eq (e : ℕ) (w : Word k) :
    K.weight e w = 4^w.length * K.score e w + 2 := by
  rw [weight,coeff,ordinary,f,g,Block.split_word,prod_scaled,Matrix.smul_mulVec]
  unfold dotProduct
  rw [Fin.sum_univ_add (a:=3) (b:=1)]
  simp [List.map_const',Block.side,score,dotProduct,Finset.mul_sum,mul_left_comm]

theorem weight_bad {e : ℕ} {w : Word k} (n : w ∉ K.sol e) :
    (2:ℝ)^w.length ≤ |K.weight e w| := by
  by_cases z : w = []
  · simp [z,weight,coeff,K.fg]
  have q := mt (K.score_zero e w).mp n
  obtain ⟨i,a⟩ := K.score_int e w
  have hi : i ≠ 0 := fun e => q (by rw [a,e,Int.cast_zero])
  have h : 1 ≤ |K.score e w| := by
    rw [a]
    exact_mod_cast Int.one_le_abs hi
  have b : (2:ℝ) ≤ 2^w.length := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (List.length_pos_iff.mpr z)
  have s : (4:ℝ)^w.length ≤ |K.weight e w| + 2 := by
    have r := abs_sub (K.weight e w) 2
    rw [weight_eq,add_sub_cancel_right,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4^w.length),
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at r
    rw [weight_eq]
    exact le_trans (le_mul_of_one_le_right (by positivity) h) r
  rw [show (4:ℝ) = 2^2 by norm_num,pow_right_comm] at s
  nlinarith

theorem reduce_plus (M : Family k 3) (w : Word (k+1)) :
    ∃ (v : Word k) (n : ℕ), w.length = v.length+n ∧
      prod (plus M) w = (2:ℝ)^n • prod (ordinary M) v := by
  induction w with
  | nil => exact ⟨[],0,rfl,by simp⟩
  | cons i w ih =>
    obtain ⟨v,n,l,a⟩ := ih
    rw [List.length_cons,prod_cons,a]
    induction i using Fin.addCases with
    | left i =>
      refine ⟨i :: v,n,by simp;omega,?_⟩
      simp [prod_cons,plus]
    | right i =>
      refine ⟨v,n+1,by omega,?_⟩
      simp [plus,double,smul_smul,pow_succ,mul_comm]

theorem bound (e N : ℕ) (hn : 1 ≤ N) (cap : ∀ w ∈ K.sol e, w.length ≤ N)
    (w : Word (k+1)) : 2^w.length ≤ |coeff (plus (K.M e)) K.f K.g w|^N := by
  obtain ⟨v,n,l,a⟩ := reduce_plus (K.M e) w
  have b : (2:ℝ)^v.length ≤ |K.weight e v|^N := by
    by_cases h : v ∈ K.sol e
    · rw [weight_eq,(K.score_zero _ _).mpr h,mul_zero,zero_add,
        abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact pow_le_pow_right₀ (by norm_num) (cap _ h)
    have p := K.weight_bad h
    have d := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans p
    exact p.trans (by simpa using pow_le_pow_right₀ d hn)
  rw [coeff,a,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^n),mul_pow,l,pow_add,mul_comm]
  have u : (2:ℝ)^n ≤ (2^n)^N :=
    by simpa using pow_le_pow_right₀ (one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 2)) hn
  exact mul_le_mul u b (by positivity) (by positivity)

theorem realizing (e : ℕ) {n : ℕ} (p : n ∈ insert 1 (List.length '' K.sol e)) :
    ∃ w : Word (k+1), w.length = n ∧ coeff (plus (K.M e)) K.f K.g w = 2 := by
  rcases p with rfl | ⟨v,h,rfl⟩
  · exact ⟨[Fin.natAdd k (0 : Fin 1)],rfl,by
      simp [coeff,plus,double,Matrix.smul_mulVec,dotProduct_smul,K.fg]⟩
  refine ⟨v.map (Fin.castAdd 1),List.length_map _,?_⟩
  rw [coeff,prod_map,show plus (K.M e) ∘ Fin.castAdd 1 = ordinary (K.M e) by
    ext i; simp [plus]]
  change K.weight e v = _
  rw [weight_eq,(K.score_zero _ _).mpr h,mul_zero,zero_add]

end Kit

end Hist
end FeedbackProof
end
