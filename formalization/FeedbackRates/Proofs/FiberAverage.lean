module

public import FeedbackRates.Proofs.FiberReceipt

/-!
# Charging the frequency of a rank loss within a translated sample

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

def Most (δ : ℝ) (P : μ → Prop) :=
  ∃ S : Finset μ, (S.card:ℝ) ≤ δ*Fintype.card μ ∧ ∀ i, i ∉ S → P i

theorem Most.mono {P Q : μ → Prop} (v : Most δ P) (f : ∀ i, P i → Q i) :
    Most δ Q := by
  obtain ⟨S,h,e⟩ := v
  exact ⟨S,h,fun i u => f i (e i u)⟩

theorem sum_cut {x : μ → A} (L K : ℝ) (P : μ → Prop)
    (b : ∀ i, ‖included g (x i)‖ ≤ exp L)
    (v : ∀ i, ¬P i → ‖included g (x i)‖ ≤ exp (L-K)) (k : 0 ≤ K)
    (w : ¬Most δ P) :
    ‖included g (∏ i, x i)‖ ≤ exp (Fintype.card μ * L - δ*Fintype.card μ*K) := by
  classical
  let S := Finset.univ.filter (fun i => ¬P i)
  have h : δ*Fintype.card μ < (S.card:ℝ) := by
    refine lt_of_not_ge fun u => w ⟨S,u,fun i l => ?_⟩
    simpa [S] using l
  have a : (Fintype.card μ:ℝ)*L - S.card*K =
      ∑ i : μ, (L - if i ∈ S then K else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem]
    simp
  rw [map_prod,norm_prod]
  refine le_trans ?_ (Real.exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h.le k) _))
  rw [a, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  split_ifs with j
  · exact v i (Finset.mem_filter.mp j).2
  rw [sub_zero]
  exact b i

variable [H.FiniteIndex]

theorem many [Nonempty μ] (a : G ⧸ H) (v : μ → G) {z : A}
    (h : IsIntegral ℤ z) (u : z ≠ 0)
    (P : G → Prop) (b : ∀ g, ‖included g z‖ ≤ exp B)
    (w : ∀ g, ¬P g → ‖included g z‖ ≤ exp (B-K))
    (k : 0 ≤ K) (cost : H.index * B < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ Most δ (fun i => P (g*v i)) := by
  have eq (g : G) (i : μ) : included g (v i z) = included (g*v i) z := rfl
  by_contra! y
  let X (i : μ) := v i z
  have e : IsIntegral ℤ (∏ i, X i) :=
    IsIntegral.prod X fun i _ => h.map (v i)
  have s : (∏ i, X i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (map_ne_zero_iff (v i) (v i).injective).mpr u
  have d := Estimate.price e s (B:=Fintype.card μ*B) (K:=δ*Fintype.card μ*K) (fun g => ?_) a
    fun g l => sum_cut _ _ _ (fun i => b (g*v i)) (fun i => w (g*v i)) k (y g l)
  · have t := mul_lt_mul_of_pos_left cost
      (show 0 < (Fintype.card μ:ℝ) by positivity)
    linarith only [d,t]
  rw [map_prod,norm_prod,Real.exp_nat_mul]
  simpa [X,eq] using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => norm_nonneg _)
    (fun i _ => b (g*v i)))

end Transfer
end Kummer
end FeedbackProof
end
