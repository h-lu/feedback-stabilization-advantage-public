module

public import FeedbackRates.Proofs.ExpZeros
public import FeedbackRates.Proofs.IntegralBlocks

/-!
# Simultaneous small moments with bounded integer coefficients

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable [Fintype ι]

def moment (t c : ι → ℝ) (k : ℕ) := ∑ i, c i * t i ^ k

/-- A common logarithmic bound on the number and size of coefficients. -/
theorem sum_bound {f : ι → ℝ} (num : (Fintype.card ι : ℝ) ≤ exp H)
    (pos : 0 ≤ a) (h : ∀ i, |f i| ≤ exp H * a) : |∑ i, f i| ≤ exp (2*H) * a := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have l := Finset.sum_le_card_nsmul Finset.univ (fun i => |f i|) (exp H*a) fun i _ => h i
  rw [nsmul_eq_mul,Finset.card_univ] at l
  rw [two_mul,Real.exp_add,mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_right num (by positivity))

variable {K : ℕ}

theorem grid_size [DecidableEq ι] (h : 1 ≤ H) (k1 : 1 ≤ (K:ℝ)) (cards : 24*m*K < Fintype.card ι) :
    Fintype.card (Fin m → Fin ⌈exp (23*(K*H))⌉₊) <
      Fintype.card (ι → Fin ⌈exp H⌉₊) := by
  classical
  have w := Nat.ceil_lt_add_one (Real.exp_pos (23*(K*H))).le
  have b : (⌈exp (23*(K*H))⌉₊:ℝ) ≤ exp (24*(K*H)) := by
    have kh := one_le_mul_of_one_le_of_one_le k1 h
    have v := Real.add_one_le_exp (K*H)
    have u := Real.add_one_le_exp (23*(K*H))
    rw [show (24:ℝ)*(K*H) = 23*(K*H)+K*H by ring,Real.exp_add]
    nlinarith
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) b m).trans_lt
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (Nat.le_ceil (exp H)) _)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_lt_exp,← mul_assoc,mul_comm (m:ℝ),← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by linarith)
  exact_mod_cast cards

theorem grid_room (h : 1 ≤ H) (l : |x| ≤ exp (2*H)) :
    0 ≤ (x + exp (2*H))*exp (17*H) ∧
    (x + exp (2*H))*exp (17*H) < exp (23*H) := by
  obtain ⟨d,e⟩ := abs_le.mp l
  refine ⟨mul_nonneg (by linarith) (Real.exp_pos _).le,?_⟩
  rw [show (23:ℝ)*H = (2*H+4*H)+17*H by ring,Real.exp_add,Real.exp_add]
  apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
  nlinarith [Real.add_one_le_exp (4*H),Real.exp_pos (2*H)]

def bin (H x : ℝ) := ⌊(x + exp (2*H))*exp (17*H)⌋₊

theorem bin_close (h : 1 ≤ H) (l : |x| ≤ exp (2*H)) (u : |y| ≤ exp (2*H))
    (e : bin H x = bin H y) : |x-y| ≤ exp (-(17*H)) := by
  have p := Nat.floor_le (grid_room h l).1
  have q := Nat.floor_le (grid_room h u).1
  have r := Nat.lt_floor_add_one ((x + exp (2*H))*exp (17*H))
  have s := Nat.lt_floor_add_one ((y + exp (2*H))*exp (17*H))
  unfold bin at e
  rw [e] at p r
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),← abs_of_pos (Real.exp_pos (17*H)),
    ← abs_mul,abs_le]
  constructor <;> nlinarith


theorem pigeon (h : 1 ≤ H) (num : (Fintype.card ι : ℝ) ≤ exp H) (k1 : 1 ≤ (K:ℝ)) (cards : 24*m*K < Fintype.card ι)
    (A : Fin m → ι → ℝ) (ha : ∀ j i, |A j i| ≤ 1) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧
      ∀ j, |∑ i, c i * A j i| ≤ exp (-(17*(K*H))) := by
  classical
  have hK : H ≤ K*H := le_mul_of_one_le_left (by linarith) k1
  have h' := h.trans hK
  let f (u : ι → Fin ⌈exp H⌉₊) (j : Fin m) := ∑ i, (u i:ℝ) * A j i
  have b (u : ι → Fin ⌈exp H⌉₊) (i) : (u i:ℝ) < exp H := Nat.lt_ceil.mp (u i).isLt
  have l (u j) : |f u j| ≤ exp (2*(K*H)) := by
    refine le_trans (b := exp (2*H)) ?_ (Real.exp_le_exp.mpr (by linarith))
    rw [← mul_one (exp (2*H))]
    apply sum_bound num zero_le_one
    intro i
    rw [abs_mul,Nat.abs_cast]
    exact mul_le_mul (b u i).le (ha j i) (abs_nonneg _) (Real.exp_pos _).le
  let g (u : ι → Fin ⌈exp H⌉₊) (j : Fin m) : Fin ⌈exp (23*(K*H))⌉₊ :=
    ⟨bin (K*H) (f u j),(Nat.floor_lt (grid_room h' (l u j)).1).mpr
      ((grid_room h' (l u j)).2.trans_le (Nat.le_ceil _))⟩
  obtain ⟨u,v,n,e⟩ := Fintype.exists_ne_map_eq_of_card_lt g (grid_size h k1 cards)
  refine ⟨fun i => u i - (v i:ℝ),?_,?_,?_,?_⟩
  · intro w
    apply n
    ext i
    have k : (u i:ℝ) - v i = 0 := congrFun w i
    exact_mod_cast sub_eq_zero.mp k
  · intro i
    exact ⟨(u i:ℤ) - v i,by push_cast; rfl⟩
  · intro i
    rw [abs_le]
    constructor <;> linarith [b u i,b v i,Nat.cast_nonneg (α := ℝ) (u i).val,
      Nat.cast_nonneg (α := ℝ) (v i).val]
  intro j
  simp only [sub_mul,Finset.sum_sub_distrib]
  exact bin_close h' (l u j) (l v j) (congrArg Fin.val (congrFun e j))

theorem small (h : 1 ≤ H) (num : (Fintype.card ι : ℝ) ≤ exp H) (k1 : 1 ≤ (K:ℝ)) (cards : 24*m*K < Fintype.card ι)
    (t : ι → ℝ) (b : 0 < B) (ht : ∀ i, |t i| ≤ B) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ (∀ i, Zval (c i)) ∧ (∀ i, |c i| ≤ exp H) ∧
      ∀ k < m, |moment t c k| ≤ exp (-(17*(K*H))) * B^k := by
  obtain ⟨c,n,z,s,u⟩ := pigeon h num k1 cards (fun j i => (t i/B)^j.val)
    (fun j i => by
      rw [abs_pow,abs_div,abs_of_pos b]
      exact pow_le_one₀ (by positivity) ((div_le_one b).mpr (ht i)))
  refine ⟨c,n,z,s,fun k hk => ?_⟩
  have g : moment t c k = (∑ i, c i * (t i/B)^k)*B^k := by
    unfold moment
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_pow,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  rw [g,abs_mul,abs_of_pos (pow_pos b k)]
  exact mul_le_mul_of_nonneg_right (u ⟨k,hk⟩) (by positivity)

end LogMatrix
end FeedbackProof
end
