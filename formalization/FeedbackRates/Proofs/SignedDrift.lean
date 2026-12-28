module

public import FeedbackRates.Proofs.GroupAction
public import FeedbackRates.Proofs.Diagonal

/-!
# A one-sided orbit forces nonnegative displacement at any attracting middle coordinate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

theorem drift {G : ℕ → ℝ} {H t : ℝ} (nh : H ≤ 1) (nn : ∀ n, 0 ≤ G n)
    (u : Tendsto (fun n => G (n+1) - H*G n) atTop (𝓝 t)) : 0 ≤ t := by
  by_contra! l
  obtain ⟨c,m,p⟩ := exists_between l
  obtain ⟨N,e⟩ := eventually_atTop.1 (u.eventually (gt_mem_nhds m))
  have g (n : ℕ) : G (N+n) ≤ G N + n*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t := e (N+n) (Nat.le_add_right _ _)
      rw [← Nat.add_assoc,Nat.cast_add_one]
      linarith [mul_le_of_le_one_left (nn (N+n)) nh]
  obtain ⟨n,h⟩ := exists_nat_gt (G N / -c)
  rw [div_lt_iff₀ (neg_pos.mpr p)] at h
  linarith [nn (N+n),g n]

theorem orbit_displacement {P : Mat 3} {l w : Vec 3} {y t σ : ℝ}
    (tr : P.IsUpperTriangular) (h : P 0 0 ≤ 1) (k : 0 ≤ P 1 1) (d : P 1 1 < 1)
    (c : P 2 2 = 1) (e : P.mulVec ![0,y,1] = ![t,y,1]) (l0 : l 0 = 1) (w2 : w 2 = 1)
    (non : ∀ n : ℕ, 0 ≤ σ * dotProduct l ((P^n).mulVec w)) :
    0 ≤ σ * (t + (1-P 0 0)*(l 1*y+l 2)) := by
  have v₁ : P 1 0 = 0 := tr (show (0:Fin 3)<1 by decide)
  have v₂ : P 2 0 = 0 := tr (show (0:Fin 3)<2 by decide)
  have v₃ : P 2 1 = 0 := tr (show (1:Fin 3)<2 by decide)
  have ty := congrFun e 0
  have sy := congrFun e 1
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three] at ty sy
  let V (n : ℕ) := (P^n).mulVec w
  have succ (n) : V (n+1) = P.mulVec (V n) := by unfold V; rw [pow_succ',Matrix.mulVec_mulVec]
  have ll (n) : V n 2 = 1 := by
    induction n with
    | zero => simpa [V]
    | succ n ih => rw [succ]; simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,v₂,v₃,c,ih]
  have lm (n) : V n 1 = y+(P 1 1)^n*(w 1-y) := by
    induction n with
    | zero => simp [V]
    | succ n ih =>
      rw [succ,pow_succ']
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,v₁,ll,ih]
      linarith
  let G (n : ℕ) := σ * dotProduct l (V n)
  let U (z : ℝ) := σ*((P 0 1*z+P 0 2)+l 1*(P 1 1*z+P 1 2)+l 2-P 0 0*(l 1*z+l 2))
  have u : Continuous U := by unfold U; fun_prop
  have eq : U y = σ * (t + (1-P 0 0)*(l 1*y+l 2)) := by unfold U; rw [ty,sy]; ring
  have b : Tendsto (fun n => V n 1) atTop (𝓝 y) := by
    simp_rw [lm]
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one k d).mul_const (w 1-y)).const_add y)
  rw [← eq]
  apply drift (G := G) h non
  apply ((u.tendsto _).comp b).congr'
  filter_upwards with n
  change U (V n 1) = G (n+1) - P 0 0 * G n
  unfold G U
  rw [succ]
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_three,l0,v₁,v₂,v₃,c,ll]
  ring

theorem diag_pair {A : Family 2 d} (h : upper A) (w : Word 2) (i : Fin d) :
    prod A w i i = A 0 i i ^ w.count 0 * A 1 i i ^ w.count 1 := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [prod_cons,diagonal_mul (triangular_prod h w) (h l),ih]
    rcases (show l = 0 ∨ l = 1 by omega) with rfl|rfl <;>
      simp [pow_succ] <;> ring

theorem chart_upper (a b r s c d' u v : ℝ) : upper (chart a b r s c d' u v) := by
  intro i j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num at h

end Mech
end FeedbackProof
end
