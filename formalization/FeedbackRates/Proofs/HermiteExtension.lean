module

public import FeedbackRates.Proofs.HermiteBasis

/-!
# A common denominator for multiplication by a finite family

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
open IntermediateField Module
variable {S : IntermediateField (base x) ℝ} (b : Basis (Fiber r) (base x) S)

theorem in_basis (a : S) :
    ∑ i, ((b.repr a i : base x):ℝ) * (b i:ℝ) = (a:ℝ) := by
  conv_rhs => rw [← b.sum_repr a,IntermediateField.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [IntermediateField.coe_smul,Algebra.smul_def,IntermediateField.algebraMap_apply]

theorem block (y : Transcendental ℚ x) (a : S) (q : ℤ[X]) (P : Block r)
    (e : ∀ i j, aeval x (P i j) = aeval x q * (b.repr (a * b j) i : ℝ)) :
    acts (ofBasis b y) P (aeval (x:ℂ) q * (a:ℝ)) := by
  unfold acts
  funext j
  change ∑ i, (↑((b i:ℝ)/(b 0:ℝ)):ℂ) * aeval (x:ℂ) (P i j) =
    (aeval (x:ℂ) q * (a:ℝ)) * (↑((b j:ℝ)/(b 0:ℝ)):ℂ)
  simp_rw [at_complex,← Complex.ofReal_mul,← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  calc
    _ = aeval x q * (∑ i, ((b.repr (a*b j) i : base x):ℝ) * (b i:ℝ)) / (b 0:ℝ) := by
      rw [Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [e]
      ring
    _ = _ := by rw [in_basis b,IntermediateField.coe_mul]; ring

theorem represent [Fintype ι] (a : Transcendental ℚ x) (t : ι → S) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ P : ι → Block r,
      ∀ i, acts (ofBasis b a) (P i) (z*(t i:ℝ)) := by
  obtain ⟨q,h,p,e⟩ := clear (fun u : ι × Fiber r × Fiber r =>
    b.repr (t u.1 * b u.2.2) u.2.1)
  refine ⟨aeval (x:ℂ) q,by rw [at_complex]; exact_mod_cast h,
    fun i => Matrix.of fun j k => p (i,j,k),fun i => ?_⟩
  exact block b a _ _ _ fun j k => e (i,j,k)

theorem family [Fintype ι] (a : Transcendental ℚ x) (t : ι → S) :
    ∃ z : ℂ, z ≠ 0 ∧ ∃ (D : ℕ) (H : ℝ), 0 < D ∧ 1 ≤ H ∧
      ∀ i, price (ofBasis b a) D H (z*(t i:ℝ)) := by
  obtain ⟨z,h,P,e⟩ := represent b a t
  let d i := Finset.univ.sup fun j => Finset.univ.sup fun k => (P i j k).natDegree
  choose R g w using fun i => fixed_block (P i)
  refine ⟨z,h,(Finset.univ.sup d)+1,1+∑ i, R i,by omega,
    le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => g i)),fun i => ?_⟩
  refine ⟨P i,e i,weaken (w i) ?_ ?_⟩
  · exact (Finset.le_sup (f:=d) (Finset.mem_univ i)).trans (Nat.le_succ _)
  exact (Finset.single_le_sum (f:=R) (fun i _ => g i) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
end Hermite
end LogMatrix
end FeedbackProof
end
