module

public import FeedbackRates.Proofs.FacingMovement

/-!
# A joint price bound for every rank test on two-prime levels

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

def holdsAt (n k p q : ℕ) (t : ι → ℝ) :=
  ∀ (z : A) (r : ι → A), (z:ℂ) = primitive n → marked n t r → ∀ i,
    ∀ (m : ℕ) (Z : Sq A m) (B W : ℝ), 0 < m → 3*m ≤ 4*Z.rank →
    0 ≤ B → controlled Z B → 0 ≤ W →
    (∀ v, dropsWhenMoved Z z (r i ^ (n/p)) W (step p q k v)) →
    (k:ℝ)*k*W ≤ 24 * n * tariff B m

theorem simultaneous [Fintype ι] (a : ∀ i, rationalExp (t i))
    (l : LinearIndependent ℚ t) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p.Coprime q ∧
      ∀ k, 0 < k → holdsAt (level p q k) k p q t := by
  obtain ⟨D,d,h⟩ := Kummer.stable a l ⊤
  obtain ⟨p,q,u,v,c,e⟩ := select d
  refine ⟨p,q,u,v,c,?_⟩
  intro k b z r f s i m Z B W x y j g w test
  have pn := level_pos u v k
  obtain ⟨τ,_,a₀,r₀⟩ := h pn s fun _ => 1
  have g₀ := a₀ z (primitive_at pn f).pow_eq_one
  have b₀ := moves u v rfl b e s i (τ:=τ) (by simpa using r₀ i)
  exact forces_cost u v c rfl (primitive_at pn f) x y j g w
    (fun i => paired (test i) g₀ b₀)

theorem escapes (h : holdsAt n k p q t) (a : (z:ℂ) = primitive n)
    (u : marked n t r) (i : ι) (x : 0 < m)
    (y : 3*m ≤ 4*Z.rank) (b : 0 ≤ B) (c : controlled Z B)
    (w : 0 ≤ W) (l : 24 * n * tariff B m < (k:ℝ)*k*W) :
    ∃ (v : Fin k × Fin k) (w : A) (g : G), IsPrimitiveRoot w (step p q k v) ∧
      g z = z*w ∧ g (r i ^ (n/p)) ≠ r i ^ (n/p) ∧
      ∀ j, 4*j ≤ m → ¬small (conjugate Z g) j (exp (-(W/step p q k v))) := by
  by_contra! r'
  refine l.not_ge (h z r a u i m Z B W x y b c w ?_)
  exact fun v w e g f o => r' v w g e f o

end Facing
end Kummer
end FeedbackProof
end
