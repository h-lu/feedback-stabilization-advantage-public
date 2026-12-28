module

public import FeedbackRates.Proofs.FiberAverage

/-!
# A common set of representatives for several algebraic matrices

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

variable {τ μ : Type} [Fintype τ] [Fintype μ] {H : Subgroup G} {g : G}

theorem join {z : τ → A} {P : τ → G → Prop}
    (h : ∀ i, IsIntegral ℤ (z i)) (u : ∀ i, z i ≠ 0)
    (b : ∀ i g, ‖included g (z i)‖ ≤ exp B)
    (v : ∀ i g, P i g → ‖included g (z i)‖ ≤ exp (B-K)) :
    ∃ x : A, IsIntegral ℤ x ∧ x ≠ 0 ∧
      (∀ g, ‖included g x‖ ≤ exp (Fintype.card τ*B)) ∧
      ∀ g, ¬(∀ i, ¬P i g) → ‖included g x‖ ≤ exp (Fintype.card τ*B-K) := by
  classical
  refine ⟨∏ i, z i,IsIntegral.prod z (fun i _ => h i),Finset.prod_ne_zero_iff.mpr (fun i _ => u i),
    fun g => ?_,fun g y => ?_⟩
  · rw [map_prod,norm_prod,Real.exp_nat_mul]
    simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _)
      (fun i _ => b i g))
  obtain ⟨i,p⟩ := not_forall.mp y
  have e : (Fintype.card τ:ℝ) * B - K = ∑ j : τ, (B - if j = i then K else 0) := by
    simp [Finset.sum_sub_distrib]
  rw [map_prod,norm_prod,e,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  split_ifs with r
  · subst j; exact v i g (not_not.mp p)
  rw [sub_zero]
  exact b j g

theorem avoids [H.FiniteIndex] [Nonempty μ] (a : G ⧸ H) (v : μ → G)
    (p : 0 < n) (b : 0 ≤ B) (e : 0 ≤ ε) (k : 0 ≤ K)
    {Z : τ → Sq A n} (h : ∀ i, controlled (Z i) (B*n))
    (u : H.index * (Fintype.card τ * (2*B+6)) < δ*ε*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧
      Most δ (fun j => ∀ i, ¬loses (K*n) ε (Z i) (g*v j)) := by
  choose z l o c r using fun i => receipt p b e (mul_nonneg k (Nat.cast_nonneg _)) (h i)
  obtain ⟨x,w,y,f,t⟩ := join l o c r
  refine many a v w y _ f t (by positivity) ?_
  have q := mul_lt_mul_of_pos_right u (show 0 < (n:ℝ)*n by positivity)
  dsimp [margin]
  linarith only [q]

theorem budget (H : Subgroup G) (l : ℕ) (B : ℝ) (b : 0 ≤ B)
    (d : 0 < δ) (e : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ H.index * (l * (2*B+6)) < δ*ε*K := by
  let x := (H.index:ℝ) * (l * (2*B+6))
  refine ⟨(x+1)/(δ*ε),by unfold x; positivity,?_⟩
  rw [mul_div_cancel₀ _ (by positivity : δ*ε ≠ 0)]
  exact lt_add_one x

theorem common_cost (Z : τ → Data) (p : ∀ i, priced (Z i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ i, controlled (Z i n) (B*n) := by
  choose C c e using p
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => c i),?_⟩
  filter_upwards [eventually_all.mpr e] with n v
  exact fun i => (v i).mono (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun i _ => c i) (Finset.mem_univ i)) (Nat.cast_nonneg _))

end Transfer
end Kummer
end FeedbackProof
end
