module

public import FeedbackRates.Proofs.GlobalJetIntegral

/-!
# One nonzero minor and a simultaneous lower bound on translated copies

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

variable [Fintype κ]

theorem witness (j : 0 < J) (k : 0 < M*K) (a : M*K ≤ A*J) (d : 0 < D)
    (h : ∀ u, o u ≤ J) (p : ∀ i, IsIntegral ℤ (D*P i)) (v : ∀ u i, IsIntegral ℤ (V u i))
    (i : Function.Injective P) (n : ∀ u, P u ≠ 0) (w : ample (conjugate V 1) o K) :
    ∃ (z : Kummer.A) (r : Fin (Fintype.card ι * (M*K)) → sample ι κ o M)
        (c : Fin (Fintype.card ι * (M*K)) → ι × Fin (M*K)),
      IsIntegral ℤ z ∧ z ≠ 0 ∧ ∀ g, included g z =
        (((clearing M (Fintype.card ι) A D J:ℂ) • grid (Casoratian.balanced J)
          (included g ∘ P) (conjugate V g) o M (M*K)).submatrix r c).det := by
  obtain ⟨Z,e,f⟩ := realized a h p v
  have g : (conjugate Z 1).rank = Fintype.card ι * (M*K) := by
    rw [f,Kummer.Estimate.scale_eq (Nat.cast_ne_zero.mpr (clearing_pos d _ _ _ _).ne')]
    exact full ((included 1).injective.comp i)
      (fun u => (map_ne_zero_iff _ (included 1).injective).mpr (n u)) k w (balanced_graded j)
  have m := Spectrum.Cluster.square (conjugate Z 1)
  rw [g] at m
  obtain ⟨r,c,y⟩ := m
  have q (u : G) : included u (Z.submatrix r c).det =
      ((conjugate Z u).submatrix r c).det := Kummer.Estimate.at_det _ _
  refine ⟨_,r,c,Kummer.Estimate.integral_det (Z:=Z.submatrix r c)
      (fun i j => e _ _),?_,fun u => by rw [q,f]⟩
  intro l
  exact y (by rw [← q,l,map_zero])

variable [Fintype τ]

theorem translate_norm {z : Kummer.A} (a : IsIntegral ℤ z) (p : z ≠ 0)
    (s : τ → G) : ∃ g : G, 0 ≤ ∑ i, log ‖included (g * s i) z‖ := by
  let u := ∏ i, (s i) z
  have h : IsIntegral ℤ u := IsIntegral.prod _ fun _ _ => a.map _
  have nz : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (map_ne_zero_iff (s i) (s i).injective).mpr p
  have f (g : G) : log ‖included g u‖ = ∑ i, log ‖included (g * s i) z‖ := by
    rw [show u = ∏ i, (s i) z from rfl,map_prod,norm_prod,
      Real.log_prod (fun i _ => norm_ne_zero_iff.mpr
        ((map_ne_zero_iff (included g) (included g).injective).mpr
          ((map_ne_zero_iff (s i) (s i).injective).mpr p)))]
    rfl
  let L := MulAction.stabilizer G u
  have : L.FiniteIndex := Kummer.Estimate.finite_stabilizer_index _
  let _ := Subgroup.fintypeQuotientOfFiniteIndex (H:=L)
  have t := Kummer.Estimate.sum_log (L:=L) (fun _ l => l) h nz
  by_contra! q
  exact t.not_gt (Finset.sum_neg (fun x _ => by rw [f]; exact q _) Finset.univ_nonempty)

end LogMatrix.GlobalJet
end FeedbackProof
end
