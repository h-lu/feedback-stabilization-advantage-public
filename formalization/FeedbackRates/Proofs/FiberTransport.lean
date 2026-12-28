module

public import FeedbackRates.Proofs.FiberEvaluation

/-!
# A common cyclotomic embedding for all the expressions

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

open Hilbert
variable {t : ι → ℝ} {R : ℕ → ι → A} {z u : ℂ}

variable {W : ℕ → ℝ} {s : ι → ℤ}
variable {τ μ : Type} [Fintype τ] [Fintype μ] {H : Subgroup G} {g : G}

variable [Fintype ι] [DecidableEq ι] {P : τ → Expr ι}

def generic (K B δ ε : ℝ) (n : ℕ) (W : ℕ → ℝ) (t : ι → ℝ) (P : τ → Expr ι) (g : G) :=
  Most δ (fun h : ι → Fin n => ∀ i l s, fits W n s →
    dominates K B ε (evaluate n g t h 0 (P i)) (evaluate n g t l s (P i)))

omit [Fintype τ] in
theorem descend (v : markedAll t R) (p : 0 < n) (d : ∀ i, (P i).ready admissible)
    {S : (ι → Fin n) → G} (r : Batch n (R n) S)
    (y : Most δ (fun h => ∀ i ω,
      dominates K B ε ((P i).eval (observed ordinary) (usual R t) n (g*S h))
        ((P i).eval (observed first) (rotated W R t) n ω))) :
    generic K B δ ε n W t P g := by
  obtain ⟨e,q⟩ := r.read g
  apply Most.transport e
  refine y.mono ?_
  intro h u i l s b
  choose j a using fun i => offset p (l i) (s i)
  obtain ⟨k,w⟩ := e.surjective j
  have tag : Sieve.tag (R n) (g*S k) j := w ▸ q k
  rw [← usual_at v p (d i) (r.closed h) (q h),
    ← rotated_at v p (d i) (r.closed k) tag b a]
  exact u i _

theorem transport [H.FiniteIndex] (c : G ⧸ H)
    (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (d : ∀ i, (P i).ready admissible)
    (y : 0 < δ) (e : 0 < ε) (w : narrow W) :
    ∃ D : ℕ, 0 < D ∧ ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 0 < B →
      ∀ᶠ n : ℕ in atTop, D.Coprime n →
        ∃ g : G, (g : G ⧸ H) = c ∧ generic K B δ ε n W t P g := by
  obtain ⟨R,v⟩ := chooseTower a
  obtain ⟨D,b,r⟩ := batch a k
  have f (i : τ) := Expr.interpret (main_lift a v) (C:=observed ordinary)
    (fun Z (q : admissible Z) => Lift.of_price q.1 ordinary) (P i) (d i)
  have u (i : τ) := Expr.interpret (rotated_lift a v w) (C:=observed first)
    (fun Z (q : admissible Z) => Lift.of_price q.1 first) (P i) (d i)
  obtain ⟨K,h,j⟩ := comparison c f u y e
  refine ⟨D,b,K,h,fun B l => ?_⟩
  filter_upwards [eventually_gt_atTop 0,j B l] with n p j
  intro t'
  obtain ⟨S,s⟩ := r p t' (v n p)
  let : NeZero n := ⟨p.ne'⟩
  obtain ⟨g,m,h⟩ := j _ S
  exact ⟨g,m,descend v p d s h⟩

end Transfer
end Kummer
end FeedbackProof
end
