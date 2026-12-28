module

public import FeedbackRates.Proofs.KillPrefix

/-!
# Geometric scales for alternating drops of the two rates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

def level (a γ : ℝ) (k i : ℕ) := a * γ^(k-i/2)

variable {a γ : ℝ} {i j : ℕ}

theorem level_pos (pa : 0 < a) (pg : 1 < γ) (k i : ℕ) : 0 < level a γ k i :=
  mul_pos pa (pow_pos (zero_lt_one.trans pg) _)

theorem level_anti (pa : 0 < a) (pg : 1 < γ) (k : ℕ) (h : i ≤ j) :
    level a γ k j ≤ level a γ k i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pg.le (by omega)) pa.le

theorem level_even (h : i%2 = 0) : level a γ k (i+1) = level a γ k i := by
  rw [level,level,show (i+1)/2=i/2 by omega]

theorem level_odd (l : i ≤ 2*k) (h : i%2 = 1) :
    level a γ k (i+1) * γ = level a γ k i := by
  rw [level,level,mul_assoc,← pow_succ,show k-(i+1)/2+1 = k-i/2 by omega]

theorem level_scaled (pg : 1 < γ) (l : i ≤ 2*k) (h : i%2 = 1) :
    level a γ k i * γ⁻¹ = level a γ k (i+1) := by
  rw [← level_odd (γ := γ) l h,mul_inv_cancel_right₀ (zero_lt_one.trans pg).ne']

theorem level_gap (pa : 0 < a) (pg : 1 < γ) (b : j ≤ 2*k)
    (g : i + 2*(p+1) ≤ j) :
    level a γ k j * γ^p ≤ level a γ k (i+1) := by
  rw [level,level,mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pg.le (by omega)) pa.le

namespace Bundle

variable (B : Bundle m h γ)

theorem separated_residues {i j : ℕ} (h : i < j) (g : B.residue j = B.residue i) :
    i + 2*(B.p+1) ≤ j := by
  let n := 2*(B.p+1)
  have e : j%n = i%n := congrArg Fin.val g
  have b := Nat.mod_add_div j n
  have d := Nat.mod_add_div i n
  have t : i/n < j/n := by
    by_contra! a
    have := Nat.mul_le_mul_left n a
    omega
  have := Nat.mul_le_mul_left n t
  rw [Nat.mul_succ] at this
  change i+n ≤ j
  omega

def signal (i : ℕ) (w : Word B.n) : List B.Instr :=
  w.map (fun j => Sum.inr (B.residue i,j))

theorem idle_event (K : Hist.Kit h) (e i : ℕ) (w : Word B.n) :
    play (B.event K e) (B.signal i w) = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold signal at ih
    rw [signal,List.map_cons,play,ih,event,Matrix.mul_one]

theorem drive (hi : i%2=1) (w : Word B.n) :
    play (B.plane i) (B.signal i w) = prod B.D w := by
  rw [signal,play_map]
  congr 1
  funext j
  simp [plane,hi]

theorem other (i j : ℕ) (w : Word B.n) :
    play (B.plane j) (B.signal i w) = 1 ∨
      B.residue j = B.residue i ∧ play (B.plane j) (B.signal i w) = prod B.D w := by
  by_cases b : j%2 = 1 ∧ B.residue j = B.residue i
  · right
    refine ⟨b.2,?_⟩
    rw [signal,← b.2]
    exact B.drive b.1 w
  left
  induction w with
  | nil => rfl
  | cons c w ih =>
    unfold signal at ih
    rw [signal,List.map_cons,play,ih,plane,ite_eq_right b,Matrix.mul_one]

end Bundle

end Stack
end FeedbackProof
end
