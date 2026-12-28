module

public import FeedbackRates.Proofs.FacingSlopes

/-!
# A sufficient rank estimate for the logarithmic rigidity of the frozen arithmetic problem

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

def common (t : ι → ℝ) (p q k : ℕ) (Y σ : ℝ) : Prop :=
  let n := level p q k
  ∃ (z : A) (r : ι → A), (z:ℂ) = primitive n ∧ marked n t r ∧
    ∃ (i : ι) (R : ℝ) (m : ℕ) (Z : Sq A m), 1 ≤ R ∧ 0 < m ∧
      log m ≤ fee Y R n ∧ controlled Z (fee Y R n) ∧ 3*m ≤ 4*Z.rank ∧
      ∀ v, dropsWhenMoved Z z (r i ^ (n/p)) (σ*R*n) (step p q k v)

theorem obstruction [Fintype ι] (a : ∀ i, rationalExp (t i)) (l : LinearIndependent ℚ t) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p.Coprime q ∧
      ∀ Y σ : ℝ, 0 ≤ Y → 0 < σ → ∀ᶠ k : ℕ in atTop, ¬common t p q k Y σ := by
  obtain ⟨p,q,h,u,c,e⟩ := simultaneous a l
  refine ⟨p,q,h,u,c,fun _ _ y s => ?_⟩
  filter_upwards [slope p q y s] with k v
  rintro ⟨z,r,w,d,i,R,m,Z,b,f,j,t',r',g⟩
  have pn := level_pos h u k
  exact (v.2 _ rfl pn R b m f j).not_ge
    (e k v.1 z r w d i m Z _ _ f r' (fee_nonneg y b _) t' (by positivity) g)

/-- The only analytic input in this implication is a common matrix on the
indicated rotations. Its precision may vary reciprocally with their orders. -/
def interpolates (u : Shape ι) :=
  ∀ t : ι → ℝ, (∀ i, rationalExp (t i)) → (∀ i, 0 < t i) →
    LinearIndependent ℚ t → u.quad t = 0 →
    ∀ p q : ℕ, p.Prime → q.Prime → p.Coprime q →
      ∃ Y σ : ℝ, 0 ≤ Y ∧ 0 < σ ∧ ∃ᶠ k : ℕ in atTop, common t p q k Y σ

theorem fixed [Fintype ι] [DecidableEq ι] (u : Shape ι) (h : interpolates u) :
    u.FixedValue := by
  intro t a s l e
  obtain ⟨p,q,r,b,c,g⟩ := obstruction a l
  obtain ⟨Y,σ,y,w,f⟩ := h t a s l ((u.line_zero _).mp e) p q r b c
  exact f (g Y σ y w)

theorem sufficient (h : interpolates chain) (e : interpolates grid) : LogTest.Rigidity :=
  rigidity_shapes.mpr ⟨fixed _ h,fixed _ e⟩

end Facing
end Kummer
end FeedbackProof
end
