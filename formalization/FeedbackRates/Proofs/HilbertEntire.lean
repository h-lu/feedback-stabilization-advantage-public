module

public import FeedbackRates.Proofs.ClockFamily

/-!
# A global divided exponential and its finite rank approximants

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


def divExp (z : ℂ) := dslope Complex.exp 0 z

def series (k : ℕ) (z : ℂ) := ∑ j ∈ Finset.range k, z^j / ((j+1).factorial:ℂ)

theorem origin : divExp 0 = 1 := by
  rw [divExp,dslope_same,Complex.deriv_exp,Complex.exp_zero]

theorem away (a : z ≠ 0) : divExp z = (Complex.exp z-1)/z := by
  rw [divExp,dslope_of_ne _ a,slope_def_field,Complex.exp_zero,sub_zero]

theorem entire (z : ℂ) : HasSum (fun j : ℕ => z^j / ((j+1).factorial:ℂ)) (divExp z) := by
  by_cases q : z = 0
  · rw [q, origin]
    convert hasSum_single (0:ℕ) (f:=fun j : ℕ => (0:ℂ)^j / ((j+1).factorial:ℂ)) (by
      intro b k
      rw [zero_pow k,zero_div]) using 1
    simp
  have v : HasSum (fun n => z ^ n / (n.factorial:ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have w := (hasSum_nat_add_iff' 1).mpr v
  rw [Finset.sum_range_one,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at w
  rw [away q]
  exact (w.div_const z).congr_fun fun i => by rw [pow_succ]; field_simp

theorem error (s : 0 ≤ σ) (k : ℕ) (z : ℂ) :
    ‖divExp z - series k z‖ ≤ exp (exp σ * ‖z‖ - σ*k) := by
  have a := (hasSum_nat_add_iff' k).mpr (entire z)
  have b := (hasSum_nat_add_iff' k).mpr (exponential (exp σ * ‖z‖))
  have p := Real.exp_pos (σ*k)
  rw [Real.exp_sub,le_div_iff₀ p,mul_comm]
  refine le_trans ?_ (sub_le_self _ (Finset.sum_nonneg (s:=Finset.range k)
    (f:=fun i => (exp σ * ‖z‖)^i/(i.factorial:ℝ)) fun _ _ => by positivity))
  rw [← abs_of_pos p,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul]
  refine (a.mul_left (exp (σ*k):ℂ)).norm_le_of_bounded b fun i => ?_
  rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p,← mul_div_assoc,mul_pow,← Real.exp_nat_mul]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) i])) (by positivity))
      (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))

theorem rank_series [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) (k : ℕ) :
    (Matrix.of fun i j => series k (f i + g j)).rank ≤ k := by
  let a (l : ℕ) := ((l+1).factorial:ℂ)⁻¹
  refine le_trans (sum_rank (τ:=Fin k)
    (fun i l => f i ^ l.val)
    (fun l j => ∑ m ∈ Finset.range k, a m * g j^(m-l.val) * (m.choose l.val:ℂ))
    ?_) (Fintype.card_fin k).le
  intro i j
  rw [of_apply,series]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_pow,Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun l =>
    f i ^ l * (a m * g j ^ (m-l) * (m.choose l:ℂ))) k]
  have v : m+1 ≤ k := Finset.mem_range.mp hm
  refine (Finset.sum_subset (Finset.range_mono v) ?_).trans
    (Finset.sum_congr rfl fun l _ => by unfold a; ring)
  intro j' _ l
  have w : m < j' := le_of_not_gt (mt Finset.mem_range.mpr l)
  simp [Nat.choose_eq_zero_of_lt w]

end Hilbert
end Kummer
end FeedbackProof
end
