module

public import FeedbackRates.Proofs.PacketNorm

/-!
# Bounds for every packet without a normality hypothesis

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

theorem finite_stabilizer_index (z : A) : (MulAction.stabilizer G z).FiniteIndex := by
  have n : (minpoly ℚ z).map (algebraMap ℚ A) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))
  have p : (MulAction.orbit G z).Finite := by
    apply (Polynomial.finite_setOfPred_isRoot n).subset
    rintro _ ⟨g,rfl⟩
    change Polynomial.eval (g z) _ = 0
    rw [Polynomial.eval_map,← Polynomial.aeval_def,Polynomial.aeval_algHom_apply,
      minpoly.aeval,map_zero]
  have : Finite (MulAction.orbit G z) := p
  have : Finite (G ⧸ MulAction.stabilizer G z) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G z)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem all_packets_aux [Fintype (G ⧸ H)] [Fintype (G ⧸ L)] (l : L ≤ H)
    (p : ∀ g ∈ L, g z = z) (h : IsIntegral ℤ z) (u : z ≠ 0) (f : G ⧸ H → ℝ)
    (e : ∀ g : G, log ‖included g z‖ ≤ f g) : 0 ≤ ∑ j, f j := by
  let e' := Subgroup.quotientEquivProdOfLE l
  have : Finite ((G ⧸ H) × (H ⧸ L.subgroupOf H)) := Finite.of_equiv _ e'
  have : Finite (H ⧸ L.subgroupOf H) := Finite.of_injective (Prod.mk ((1 : G) : G ⧸ H))
    (fun _ _ h => (Prod.mk.inj h).2)
  let := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  have t := (sum_log p h u).trans (Finset.sum_le_sum fun i _ => e i.out)
  have a : ∀ i : G ⧸ L, (i.out : G ⧸ H) = (e' i).1 := by
    intro i
    have x := congrArg Prod.fst (congrArg e' (QuotientGroup.out_eq' i))
    exact x
  simp only [a] at t
  have w : 0 ≤ ∑ i : (G ⧸ H) × (H ⧸ L.subgroupOf H), f i.1 := by
    rw [← e'.sum_comp]
    exact t
  rw [Fintype.sum_prod_type] at w
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at w
  exact nonneg_of_mul_nonneg_right w (by positivity)

theorem all_packets [Fintype (G ⧸ H)] (h : IsIntegral ℤ z) (u : z ≠ 0) (f : G ⧸ H → ℝ)
    (e : ∀ g : G, log ‖included g z‖ ≤ f g) : 0 ≤ ∑ j, f j := by
  let L := H ⊓ MulAction.stabilizer G z
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := finite_stabilizer_index z
  let : Fintype (G ⧸ L) := Subgroup.fintypeQuotientOfFiniteIndex
  exact all_packets_aux (show L ≤ H from inf_le_left) (fun _ v => v.2) h u f e

theorem price [H.FiniteIndex] (h : IsIntegral ℤ z) (u : z ≠ 0)
    (large : ∀ g : G, ‖included g z‖ ≤ exp B) (a : G ⧸ H)
    (small : ∀ g : G, (g : G ⧸ H) = a → ‖included g z‖ ≤ exp (B - K)) :
    K ≤ H.index * B := by
  classical
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have e := all_packets h u (fun i : G ⧸ H => B - if i = a then K else 0) (by
    intro g
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero_iff (included g)
      (included g).injective).mpr u))).mpr
    split_ifs with t
    · exact small g t
    rw [sub_zero]
    exact large g)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,sub_nonneg] at e
  rwa [Subgroup.index_eq_card,Nat.card_eq_fintype_card]

theorem simultaneous [H.FiniteIndex] (a : G ⧸ H) [Fintype ι]
    {v : ι → A} (h : ∀ i, IsIntegral ℤ (v i)) (u : ∀ i, v i ≠ 0)
    (large : ∀ i, ∀ g : G, ‖included g (v i)‖ ≤ exp B)
    (bound : H.index * (Fintype.card ι * B) < K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i, exp (B - K) < ‖included g (v i)‖ := by
  classical
  by_contra! c
  apply bound.not_ge
  apply price (IsIntegral.prod v (fun i _ => h i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => u i)) _ a
  · intro g e
    obtain ⟨i,p⟩ := c g e
    rw [map_prod,norm_prod]
    have t : (Fintype.card ι : ℝ) * B - K = ∑ j : ι, (B - if j = i then K else 0) := by
      classical
      simp [Finset.sum_sub_distrib]
    rw [t,Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    split_ifs with l
    · exact l.symm ▸ p
    rw [sub_zero]; exact large j g
  intro g
  rw [map_prod,norm_prod,Real.exp_nat_mul]
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun i _ => norm_nonneg (included g (v i))) (fun i _ => large i g))

end Estimate

end Kummer
end FeedbackProof
end
