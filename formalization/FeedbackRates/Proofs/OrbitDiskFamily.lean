module

public import FeedbackRates.Proofs.OrbitDiskPoint

/-!
# One translated set of embeddings for a family of auxiliary polynomials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}

variable [Fintype τ] {P : τ → A[X]} {d U : τ → ℝ}

theorem bound_family (a : ∀ i, entire (P i)) (b : ∀ i, P i ≠ 0)
    (s : τ → G) (f : ∀ i, ((P i).natDegree:ℝ) ≤ d i)
    (j : ∀ i g w, ‖w‖ ≤ 1 → ‖read g w (P i)‖ ≤ exp (U i))
    (u : 2 ≤ r) (h : Level.good r l x) (k : 0 < l.degree) :
    ∃ (g : G) (z : ℂ), ‖z-x‖ ≤ exp (-Cluster.radius l) ∧
      exp (-(r*(l.degree*(∑ i, U i) + 2*l.height*∑ i, d i))) ≤
        ∏ i, ‖read (g*s i) z (P i)‖ := by
  let v i := act (s i) (P i)
  let p := ∏ i, v i
  have A : entire p := entire.prod fun i _ => (a i).act _
  have nz : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => act_ne_zero _ (b i)
  have deg : (p.natDegree:ℝ) ≤ ∑ i, d i := by
    refine (Nat.cast_le.mpr (natDegree_prod_le Finset.univ v)).trans ?_
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => (Nat.cast_le.mpr (show (v i).natDegree ≤
      (P i).natDegree from natDegree_map_le)).trans (f i)
  have E (g w) : ‖read g w p‖ = ∏ i, ‖read (g*s i) w (P i)‖ := by
    simp only [p,v,map_prod,read_act,norm_prod]
  have m (g w) (q : ‖w‖ ≤ 1) : ‖read g w p‖ ≤ exp (∑ i, U i) := by
    rw [E,Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => j i _ _ q
  obtain ⟨g,z,t,y⟩ := single u h k A nz deg m
  exact ⟨g,z,t,by rwa [E] at y⟩

theorem translations (a : entire p) (b : p ≠ 0)
    (s : τ → G) (f : (p.natDegree:ℝ) ≤ H)
    (j : ∀ g w, ‖w‖ ≤ 1 → ‖read g w p‖ ≤ exp B)
    (u : 2 ≤ r) (h : Level.good r l x) (k : 0 < l.degree) :
    ∃ (g : G) (z : ℂ), ‖z-x‖ ≤ exp (-Cluster.radius l) ∧
      ∀ U : τ → ℝ, (∀ i, ‖read (g*s i) z p‖ ≤ exp (B - U i)) →
        ∑ i, U i ≤ Fintype.card τ * (B + r*(l.degree*B + 2*l.height*H)) := by
  obtain ⟨g,z,t,y⟩ := bound_family (P:=fun _ : τ => p) (d:=fun _ => H) (U:=fun _ => B)
    (fun _ => a) (fun _ => b) s (fun _ => f) (fun _ => j) u h k
  refine ⟨g,z,t,fun W e => ?_⟩
  have v := y.trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => e i)
  rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_sub_distrib] at v
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
  linarith only [v]
end Kummer.OrbitDisk
end FeedbackProof
end
