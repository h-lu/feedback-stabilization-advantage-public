module

public import FeedbackRates.Proofs.FacingPrice

/-!
# A fixed translation suffices in every oriented class on the two-prime tower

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

theorem level_pos (a : p.Prime) (b : q.Prime) (k : ℕ) : 0 < level p q k := by
  unfold level
  exact pow_pos (Nat.mul_pos a.pos b.pos) _

theorem turn_order (a : p.Prime) (b : q.Prime) (e : n = level p q k)
    (f : 0 < k) : p ∣ n := by
  rw [e,level]
  exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega : 2*k ≠ 0))

theorem moves (a : p.Prime) (b : q.Prime) (e : n = level p q k)
    (f : 0 < k) (c : D.Coprime (p*q)) (u : marked n t r) (i : ι)
    (l : (τ (r i):ℂ) = primitive n ^ D * (r i:ℂ)) :
    τ (r i ^ (n/p)) ≠ r i ^ (n/p) := by
  have pn : 0 < n := e.symm ▸ level_pos a b k
  have v := turn_order a b e f
  have y : (r i:ℂ) ≠ 0 := fun h => (u i).1.1 (Subtype.ext h)
  intro h
  rw [map_pow] at h
  have s := congrArg (fun x : A => (x:ℂ)) h
  rw [IntermediateField.coe_pow,l,mul_pow,IntermediateField.coe_pow] at s
  have w : (primitive n ^ D)^(n/p) = 1 :=
    mul_right_cancel₀ (pow_ne_zero _ y) (s.trans (one_mul _).symm)
  have o : n ∣ n/p :=
    ((is_primitive pn).pow_of_coprime D (by rw [e,level]; exact c.pow_right _)).dvd_of_pow_eq_one _ w
  exact (Nat.div_lt_self pn a.one_lt).not_ge (Nat.le_of_dvd (Nat.div_pos
    (Nat.le_of_dvd pn v) a.pos) o)

def dropsWhenMoved (Z : Sq A m) (z y : A) (W : ℝ) (d : ℕ) :=
  ∀ (w : A), IsPrimitiveRoot w d → ∀ g : G, g z = z*w → g y ≠ y →
    deficit m (conjugate Z g) (W/d)

theorem paired {y : A} (s : dropsWhenMoved Z z y W d) (a : τ z = z)
    (b : τ y ≠ y) : hits Z z τ W d := by
  intro w h g e
  by_cases u : g y = y
  · right
    refine s w h _ (by rw [AlgEquiv.mul_apply,a,e]) ?_
    exact fun v => b (g.injective (v.trans u.symm))
  · exact Or.inl (s w h _ e u)

end Facing
end Kummer
end FeedbackProof
end
