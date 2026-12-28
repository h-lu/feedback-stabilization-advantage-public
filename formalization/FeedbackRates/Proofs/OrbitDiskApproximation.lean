module

public import FeedbackRates.Proofs.OrbitDiskMixture

/-!
# Variable Taylor orders and precision at a chosen conjugate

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


open LogMatrix.GlobalJet (trunc trunc_tail)
variable {μ : Type} [Fintype μ] {U V σ R : ℝ} {j b : ℕ}
variable {F : μ → Matrix ι κ A[X]} {c : μ → A} {t : μ → ℂ}

def heightCost (x V U H : ℝ) (D : ℕ) := V+(U+Cluster.charge x H D)

def bill (x V U H : ℝ) (D : ℕ) := heightCost x V U H D + 1 + U

def cleared (F : μ → Matrix ι κ A[X]) (c : μ → A) (d : ℕ) :=
  mix F (fun i => (d:A)*c i)

theorem read_clear (F : μ → Matrix ι κ A[X]) (c : μ → A) (d : ℕ) (g : G) (z : ℂ) :
    view (cleared F c d) g z = (d:ℂ) • combine F g z (included g ∘ c) := by
  rw [cleared,view_mix]
  ext i j
  simp only [combine,of_apply,Function.comp_apply,map_mul,map_natCast,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem clear_bound (a : ∀ i, controlled (F i) D H) (e : ∀ i, IsIntegral ℤ (d*c i))
    (m : (Fintype.card μ:ℝ) ≤ exp V) (s : (d:ℝ) ≤ exp U)
    (h : ∀ g i, ‖included g (c i)‖ ≤ exp U) :
    controlled (cleared F c d) D (V+(U+U+H)) := by
  refine mix_bound a e m (fun g i => ?_)
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,Real.exp_add]
  exact mul_le_mul s (h g i) (norm_nonneg _) (Real.exp_pos _).le

theorem size (a : ∀ i, controlled (F i) D H) (m : (Fintype.card μ:ℝ) ≤ exp V)
    (h : ∀ i, ‖included g (c i)‖ ≤ exp U) (x : ℝ) :
    Estimate.bounded (combine F g x (included g ∘ c)) (heightCost x V U H D) := by
  have e : ‖(x:ℂ)‖ ≤ exp |x| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |x|]
  exact combine_bound (M:=fun u => view (F u) g (x:ℂ)) (t:=included g ∘ c)
    (fun i => (a i).local_bound g e) m h

def approx (F : μ → Matrix ι κ A[X]) (g : G) (x : ℂ) (n : ℕ) (t : μ → ℂ) :=
  combine F g x (trunc n ∘ t)

theorem approximation (a : ∀ i, controlled (F i) D H) (m : (Fintype.card μ:ℝ) ≤ exp V)
    (c' : ∀ i, included g (c i) = Complex.exp (t i))
    (y : ∀ i, ‖t i‖ ≤ R) (r : 0 ≤ σ)
    (k : K ≤ σ*n + U - exp σ * R) :
    Estimate.bounded (combine F g x (included g ∘ c) - approx F g x n t)
      (heightCost x V U H D - K) := by
  have e : ‖(x:ℂ)‖ ≤ exp |x| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [Real.add_one_le_exp |x|]
  have f (i) : ‖included g (c i) - trunc n (t i)‖ ≤ exp (U-K) := by
    rw [c']
    exact (GlobalJet.trunc_tail r _ _).trans
      (Real.exp_le_exp.mpr (by linarith only [k,mul_le_mul_of_nonneg_left (y i) (Real.exp_pos σ).le]))
  intro i j
  simp only [approx,combine,of_apply,Matrix.sub_apply,Function.comp_apply,
    ← Finset.sum_sub_distrib,← sub_mul]
  rw [show heightCost x V U H D - K = V+((U-K)+Cluster.charge x H D) by
    unfold heightCost; ring]
  exact combine_bound (M:=fun u => view (F u) g (x:ℂ))
    (t:=fun u => included g (c u)-trunc n (t u)) (fun i => (a i).local_bound g e) m f _ _
end Kummer.OrbitDisk
end FeedbackProof
end
