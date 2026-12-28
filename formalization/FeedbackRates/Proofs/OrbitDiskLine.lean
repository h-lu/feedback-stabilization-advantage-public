module

public import FeedbackRates.Proofs.OrbitDiskComparison

/-!
# A bounded integral sample for a matrix of truncated exponentials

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
open GlobalJet (specialize)
variable [Fintype ι] [Fintype κ]

def expand (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range n, C (k.factorial:ℂ)⁻¹ * P^k

theorem eval_expand (n : ℕ) (P : ℂ[X]) (x : ℂ) :
    (expand n P).eval x = GlobalJet.trunc n (P.eval x) := by
  simp only [expand,eval_finsetSum,eval_mul,eval_C,eval_pow,GlobalJet.trunc,div_eq_mul_inv]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem degree_expand (n : ℕ) {P : ℂ[X]} (e : P.natDegree ≤ 1) :
    (expand n P).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i t => (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left _ e).trans (by rw [mul_one]; exact (Finset.mem_range.mp t).le)

theorem deg_line (a b : ℂ) : (C a + C b * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le))

theorem sample_line (F : μ → Matrix ι κ A[X]) (a : ∀ i, controlled (F i) D H)
    (g : G) (n : ℕ) (c d : ℂ) (u v : μ → ℂ) (z : ℂ) :
    ∃ k : ℕ, k ≤ Fintype.card κ * (n+D) ∧
      (approx F g (c+d*z) n (fun i => u i + v i*z)).rank ≤
      (approx F g (c+d*k) n (fun i => u i + v i*k)).rank := by
  let P i := expand n (C (u i) + C (v i)*X)
  let Q (s : μ) (i : ι) (j : κ) := ((F s i j).map (included g).toRingHom).comp (C c + C d * X)
  let Z : Matrix ι κ ℂ[X] := .of fun i j => ∑ s, P s * Q s i j
  apply specialize Z _
    (fun z => approx F g (c+d*z) n (fun i => u i + v i*z))
  · intro z
    ext i j
    simp only [approx,combine,view,map_apply,Z,of_apply,P,Q,Function.comp_apply,read_as]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul]
    simp only [coe_evalRingHom,eval_expand,eval_comp,eval_add,eval_mul,eval_X,eval_C]
  intro i j
  refine natDegree_sum_le_of_forall_le _ _ fun s _ =>
    (natDegree_mul_le.trans (Nat.add_le_add (degree_expand _ (deg_line _ _)) ?_))
  dsimp only [Q]
  rw [natDegree_comp]
  exact (Nat.mul_le_mul
    (natDegree_map_le.trans ((a s).2.1 i j)) (deg_line c d)).trans (by simp)
end Kummer.OrbitDisk
end FeedbackProof
end
