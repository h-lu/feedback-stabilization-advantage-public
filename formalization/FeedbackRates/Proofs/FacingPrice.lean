module

public import FeedbackRates.Proofs.FacingLayers

/-!
# Quadratic accumulation of reciprocal precision over rotations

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

namespace Facing
open Matrix Estimate Clock Transfer
variable {B K Y δ ε : ℝ} {z w : A} {r : ι → A} {t : ι → ℝ}
variable {Z : Sq A m} {τ g : G}

variable {p q i j : ℕ} {σ W : ℝ}

/-- Each term accounts for every primitive root of the indicated order. -/
theorem sum_bound (a : p.Prime) (b : q.Prime) (u : p.Coprime q)
    (c : 0 ≤ W) (k : ℕ) :
    (k:ℝ)*k*(W/4) ≤ ∑ v, (step p q k v).totient * (W / step p q k v) := by
  have e (v : Fin k × Fin k) :
      W/4 ≤ (step p q k v).totient * (W / step p q k v) := by
    have y : (step p q k v:ℝ) ≤ 4 * (step p q k v).totient := by
      exact_mod_cast quarter a b u v
    rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast step_pos a b v)]
    linarith only [mul_le_mul_of_nonneg_left y c]
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => e v)
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul] using l

def deficit (m : ℕ) (X : Sq ℂ m) (K : ℝ) :=
  ∃ j : ℕ, 4*j ≤ m ∧ small X j (exp (-K))

def hits (Z : Sq A m) (z : A) (τ : G) (W : ℝ) (d : ℕ) :=
  ∀ w : A, IsPrimitiveRoot w d → ∀ g : G, g z = z*w →
    deficit m (conjugate Z g) (W/d) ∨ deficit m (conjugate Z (g*τ)) (W/d)

theorem lost (p : 0 < m) (h : 3*m ≤ 4*Z.rank) (u : deficit m (conjugate Z g) K) :
    loses K (1/3) Z g := by
  obtain ⟨j,b,v⟩ := u
  exact ⟨j,v,by
    have e : 3*(m:ℝ) ≤ 4*Z.rank := by exact_mod_cast h
    have y : 4*(j:ℝ) ≤ m := by exact_mod_cast b
    have q : 0 < (m:ℝ) := by exact_mod_cast p
    linarith⟩

theorem forces_cost (a : p.Prime) (b : q.Prime) (u : p.Coprime q)
    (g : n = level p q k) (z' : IsPrimitiveRoot z n) (p₀ : 0 < m)
    (h : 3*m ≤ 4*Z.rank) (t : 0 ≤ B) (j : controlled Z B) (y : 0 ≤ W)
    (c : ∀ v, hits Z z τ W (step p q k v)) :
    (k:ℝ)*k*W ≤ 24 * n * tariff B m := by
  have r : 0 < n := by
    have := a.pos
    have := b.pos
    rw [g,level]
    positivity
  have y' := weighted (τ:=τ) (L:=fun d => W/d) r z'
    (fun v => g.symm ▸ step_square p q k v) (step_injective a b u k) p₀ t
    (show (0:ℝ) ≤ 1/3 by norm_num) j (fun v => by positivity)
    (fun v w s f d => (c v w s f d).imp (lost p₀ h) (lost p₀ h))
  have w : (n.totient:ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  linarith only [sum_bound a b u y k,y',mul_le_mul_of_nonneg_right w (tariff_nonneg t m)]

end Facing
end Kummer
end FeedbackProof
end
