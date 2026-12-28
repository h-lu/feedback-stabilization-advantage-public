module

public import FeedbackRates.Proofs.WeylReadout

/-!
# Uniform central readings on a positive fraction of the radical branches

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ}

theorem at_branch (p : 0 < n) (a : (z:ℂ) = primitive n)
    (e : marked n t r) (l : sends n r H g) :
    included g z = primitive n ∧ ∀ i, included g (r i) = mark n (liftLog (t i) (H i)) := by
  have v : z^n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,a,(is_primitive p).pow_eq_one,IntermediateField.coe_one]
  refine ⟨by rw [inc_apply,l.1 _ v,a],fun i => ?_⟩
  rw [inc_apply,l.2 i,(e i).2,lift_mark]

def reliable (q : Shape ι) (t : ι → ℝ) (m n : ℕ) (δ σ : ℝ) :=
  ∀ {z : A}, (z:ℂ) = primitive n → ∀ {r : ι → A}, marked n t r →
    ∀ {g : G} {H : ι → ℕ}, sends n r H g → short δ n H →
    ∀ J : ι → ℕ, (∀ i, J i ≤ n) →
    small (conjugate (target q n z r J) g - scalarMatrix n (value q n t H J))
      (allowance n m) (exp (-(σ*n)))

theorem readout [Fintype ι] (q : Shape ι) (t : ι → ℝ) (m : ℕ) :
    ∃ δ σ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < σ ∧
      ∀ᶠ n : ℕ in atTop, reliable q t m n δ σ := by
  obtain ⟨u,σ,l,h,w⟩ := stretch (2*m+1)
  obtain ⟨δ,b,f,y⟩ := small_lift l t
  let B := exp (|t q.a|+|t q.b|)+exp (|t q.c|+|t q.d|)
  refine ⟨δ,σ/2,b,f,half_pos h,?_⟩
  filter_upwards [eventually_gt_atTop 0,w,y,absorb h B 0] with n p x o e
  intro z a r k g H r₀ u J b
  obtain ⟨α,β⟩ := at_branch p a k r₀
  have d := individual p x α β (o H u) b
  have j := (d q.a q.b).sub (d q.c q.d)
  rw [sub_sub_sub_comm,scalarMatrix,scalarMatrix,Matrix.diagonal_sub] at j
  rw [show conjugate (target q n z r J) g =
      conjugate (probe n z (r q.a) (r q.b) (J q.a) (J q.b)) g -
        conjugate (probe n z (r q.c) (r q.d) (J q.c) (J q.d)) g by
          simp only [conjugate,target,Matrix.map_sub _ (map_sub _)]]
  refine j.mono ?_ ?_
  · have v := allowance_le n (2*m+1)
    rw [show allowance n m = n/(m+1) from rfl,Nat.le_div_iff_mul_le (by omega : 0 < m+1)]
    apply le_trans _ v
    exact le_of_eq (by ring)
  rw [pow_zero,mul_one] at e
  rwa [← add_mul]

theorem short.le (a : δ ≤ 1) (e : short δ n H) (i : ι) : H i ≤ n := by
  exact_mod_cast (e i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) a)

theorem short.mono (e : short δ n H) (a : δ ≤ σ) : short σ n H :=
  fun i => (e i).trans (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _))

end Weyl

end Clock

end Kummer
end FeedbackProof
end
