module

public import FeedbackRates.Proofs.RowDeterminant

/-!
# Transfer of a rank defect from a Galois packet by the product formula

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

open Matrix
variable [Fintype ι] [DecidableEq ι]
  {M X E : Matrix ι ι ℂ} {Z : Matrix ι ι A}

def atPlace (Z : Matrix ι ι A) (g : G) : Matrix ι ι ℂ := Z.map (included g)

theorem at_det (Z : Matrix ι ι A) (g : G) :
    included g Z.det = (atPlace Z g).det :=
  RingHom.map_det (included g).toRingHom Z

theorem integral_det (e : ∀ i j, IsIntegral ℤ (Z i j)) : IsIntegral ℤ Z.det := by
  rw [det_apply']
  exact IsIntegral.sum _ (fun σ _ => (isIntegral_intCast _).mul
    (IsIntegral.prod _ fun i _ => e (σ i) i))

def defect (M : Matrix ι ι ℂ) (B K : ℝ) (d : ℕ) : Prop :=
  ∃ X E : Matrix ι ι ℂ, M = X+E ∧ X.rank+d ≤ Fintype.card ι ∧
    (∀ i j, ‖X i j‖ ≤ exp B) ∧ ∀ i j, ‖E i j‖ ≤ exp (B-K)

theorem defect.det_bound (p : 0 ≤ K) (s : defect M B K d) :
    ‖M.det‖ ≤ exp (expense (Fintype.card ι) B - d*K) := by
  obtain ⟨X,E,rfl,l,a,b⟩ := s
  exact det_close p a b l

theorem packet_rank [H.FiniteIndex] (a : G ⧸ H)
    (e : ∀ i j, IsIntegral ℤ (Z i j)) (u : Z.det ≠ 0)
    (large : ∀ g i j, ‖atPlace Z g i j‖ ≤ exp B)
    (p : 0 ≤ K)
    (low : ∀ g : G, (g : G ⧸ H) = a → defect (atPlace Z g) B K d) :
    d*K ≤ H.index * expense (Fintype.card ι) B := by
  apply price (integral_det e) u _ a
  · intro g b
    rw [at_det]
    exact (low _ b).det_bound p
  intro g
  rw [at_det]
  exact det_coarse (large g)

theorem packet_singular [H.FiniteIndex] (a : G ⧸ H)
    (e : ∀ i j, IsIntegral ℤ (Z i j))
    (large : ∀ g i j, ‖atPlace Z g i j‖ ≤ exp B) (p : 0 ≤ K)
    (low : ∀ g : G, (g : G ⧸ H) = a → defect (atPlace Z g) B K d)
    (h : H.index * expense (Fintype.card ι) B < d*K) : Z.det = 0 :=
  by_contra (fun u => h.not_ge (packet_rank a e u large p low))

theorem simultaneous_ranks [Fintype κ] [H.FiniteIndex] (a : G ⧸ H)
    {Z : κ → Matrix ι ι A} (e : ∀ k i j, IsIntegral ℤ (Z k i j)) (u : ∀ k, (Z k).det ≠ 0)
    (large : ∀ k g i j, ‖atPlace (Z k) g i j‖ ≤ exp B)
    (p : 0 ≤ K) (b : H.index * (Fintype.card κ * expense (Fintype.card ι) B) < d*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ k, ¬defect (atPlace (Z k) g) B K d := by
  obtain ⟨g,r,h⟩ := simultaneous (v:=fun i => (Z i).det) a (fun i => integral_det (e i)) u
    (fun i g => by rw [at_det]; exact det_coarse (large i g)) b
  exact ⟨g,r,fun k f => (h k).not_ge (by rw [at_det]; exact f.det_bound p)⟩

end Estimate

end Kummer
end FeedbackProof
end
