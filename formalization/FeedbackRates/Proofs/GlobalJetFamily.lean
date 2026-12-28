module

public import FeedbackRates.Proofs.GlobalJetPlan

/-!
# The finite comparison on an arbitrary family of Galois translates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

open Kummer (G)
open Kummer.Estimate (included conjugate)
variable {V : Matrix κ ι Kummer.A} {o : κ → ℕ}
variable {D A : ℕ} {P : ι → Kummer.A} {T E : ℕ} {S δ : ℝ}
variable [Fintype κ] [Fintype τ] {s : τ → G} {g : G}

theorem finite (j0 : 0 < J) (k : 0 < K) (m : J ≤ M) (c : A*J = M*K)
    (y : 0 < D) (u : (D:ℝ) ≤ exp B) (z : 0 ≤ B) (h : ∀ a, o a ≤ J)
    (p : ∀ i, IsIntegral ℤ (D*P i)) (v : ∀ a i, IsIntegral ℤ (V a i))
    (i : Function.Injective P) (n : ∀ u, P u ≠ 0) (w : ample (conjugate V 1) o K)
    (s : τ → G) :
    ∃ g, ∀ S Y, 0 ≤ S → control M J K B Y S g s P V o := by
  have pm := j0.trans_le m
  obtain ⟨a,r,b,e,a0,ae⟩ := witness j0 (Nat.mul_pos pm k) c.ge y h p v i n w
  obtain ⟨f,l⟩ := translate_norm e a0 s
  refine ⟨f,?_⟩
  intro S Y s0 t wt ht
  let price' := (Fintype.card ι:ℝ)*K * price M (Fintype.card ι) (M*K) J B S Y
  have t1 : 0 ≤ ∑ j, (M:ℝ)*(price' - (t j).value B*M + (t j).cost J B) := by
    refine l.trans <| Finset.sum_le_sum fun j _ => ?_
    have nz := (map_ne_zero_iff (included (f*s j)) (included (f*s j)).injective).mpr a0
    rw [Real.log_le_iff_le_exp (norm_pos_iff.mpr nz),ae]
    exact Plan.point j0 m c u z s0 h (ht _) (wt j) r b
  rw [← Finset.mul_sum] at t1
  have q := nonneg_of_mul_nonneg_right t1 (Nat.cast_pos.mpr pm)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ,← Finset.sum_mul,price'] at q
  linarith only [q]

omit [Fintype κ] in
theorem change {f : G}
    (m : ∀ i, (included (g*s i) ∘ P = included (f*s i) ∘ P)
      ∧ conjugate V (g*s i) = conjugate V (f*s i))
    (u : control M J K B Y S g s P V o) : control M J K B Y S f s P V o := by
  intro a t v
  apply u a
  · intro i
    rw [(m i).1,(m i).2]
    exact t i
  intro i
  rw [(m i).2]
  exact v i

theorem recurrent (j : 0 < J) (k : 0 < K)
    (y : 0 < D) (u : (D:ℝ) ≤ exp B) (z : 0 ≤ B) (h : ∀ a, o a ≤ J)
    (p : ∀ i, IsIntegral ℤ (D*P i)) (v : ∀ a i, IsIntegral ℤ (V a i))
    (i : Function.Injective P) (n : ∀ u, P u ≠ 0) (w : ample (conjugate V 1) o K)
    (s : τ → G) :
    ∃ g, ∃ᶠ a : ℕ in atTop, ∀ S Y, 0 ≤ S → control (J*a^2) J K B Y S g s P V o := by
  have r (a : ℕ) : ∃ g, 0 < a →
      ∀ S Y, 0 ≤ S → control (J*a^2) J K B Y S g s P V o := by
    by_cases e : 0 < a
    · have t : J ≤ J*a^2 := Nat.le_mul_of_pos_right _ (by positivity)
      obtain ⟨g,b⟩ := finite j k t (A:=a^2*K) (by ring) y u z h p v i n w s
      exact ⟨g,fun _ => b⟩
    exact ⟨1,fun q => (e q).elim⟩
  choose a t using r
  obtain ⟨f,m⟩ := recurring_data P V s a
  exact ⟨f,(m.and_eventually (eventually_gt_atTop 0)).mono fun b r S Y q =>
    change r.1 (t b r.2 S Y q)⟩

end LogMatrix.GlobalJet
end FeedbackProof
end
