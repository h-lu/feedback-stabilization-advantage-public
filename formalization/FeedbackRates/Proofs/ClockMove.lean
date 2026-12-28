module

public import FeedbackRates.Proofs.ClockDetection

/-!
# Changing one radical label while fixing the embedding on a prescribed subfield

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

theorem integral_gap {i j : Fin n} (h : i ≠ j) :
    1 ≤ ‖(i.val:ℂ)-j.val‖ := by
  have e : ((i.val:ℤ)-j.val) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h)
  have t : 1 ≤ ‖(((i.val:ℤ)-j.val:ℤ):ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs e
  simpa only [Int.cast_sub,Int.cast_natCast] using t

def moved (q : Shape ι) (h h' : ι → Fin n) :=
  h' q.a ≠ h q.a ∧ ∀ i, i ≠ q.a → h' i = h i

theorem change_label (q : Shape ι) [DecidableEq ι] (d : 0 < D) (p : D < n)
    (v : realizes H n r (fun i => D * if i = q.a then 1 else 0))
    (a : (z:ℂ) = primitive n) (l : Labels n z r g c h) (u : marked n t r) :
    ∃ g' : G, ∃ h', (g' : G ⧸ H) = (g : G ⧸ H) ∧ Labels n z r g' c h' ∧ moved q h h' := by
  have b := d.trans p
  have y : z^n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,IntermediateField.coe_one,a,(is_primitive b).pow_eq_one]
  obtain ⟨τ,j,e,m⟩ := v
  choose h' k using fun i => translate_exists b (u i).1 (g*τ)
  refine ⟨g*τ,h',QuotientGroup.mk_mul_of_mem g j,⟨?_,l.2.1,k⟩,?_⟩
  · rw [inc_apply,AlgEquiv.mul_apply,e _ y,← inc_apply,l.1]
  have w (i : ι) : h' i = h i ↔ τ (r i) = r i := by
    have nz : (r i:ℂ) ≠ 0 := by rw [(u i).2]; simp
    have f := k i
    rw [inc_apply,AlgEquiv.mul_apply] at f
    have a := l.2.2 i
    rw [inc_apply] at a
    constructor
    · intro b
      rw [b,← a] at f
      exact g.injective (Subtype.ext f)
    intro v
    rw [v,a] at f
    exact Fin.ext ((is_primitive b).pow_inj (h' i).isLt (h i).isLt (mul_right_cancel₀ nz f.symm))
  constructor
  · rw [Ne,w]
    intro v
    have t := m q.a
    simp only [ite_true,mul_one,v] at t
    have z0 : (r q.a:ℂ) ≠ 0 := by rw [(u q.a).2]; simp
    apply d.ne'
    apply (is_primitive b).pow_inj p b
    rw [pow_zero]
    exact mul_right_cancel₀ z0 (by rw [one_mul,t.symm])
  intro i f
  rw [w]
  apply Subtype.ext
  simpa only [ite_eq_right f,mul_zero,pow_zero,one_mul] using m i

end Clock

end Kummer
end FeedbackProof
end
