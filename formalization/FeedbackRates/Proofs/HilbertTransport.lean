module

public import FeedbackRates.Proofs.HilbertHeight

/-!
# Simultaneous change of every marking by one small Kummer translation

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


variable {τ : G} {H : Subgroup G}

theorem shift_phase (a : cycl n τ) (u : marked n t r)
    (h : ι → ℕ) (v : ∀ i, (τ (r i):ℂ) = primitive n ^ (h i) * (r i:ℂ)) (i : ι) :
    included (τ*g) (r i) = primitive n ^ (h i) * included g (r i) := by
  rw [inc_apply,inc_apply,mult_radical (u i).1 a,phase_eq (u i).1 g,
    IntermediateField.coe_mul,IntermediateField.coe_mul,v,mul_left_comm]

theorem shift_mirror (p : 0 < n) (a : cycl n τ) (u : marked n t r)
    (h : ι → ℕ) (v : ∀ i, (τ (r i):ℂ) = primitive n ^ (h i) * (r i:ℂ)) (i : ι) :
    included (mirror τ*g) (r i) = (primitive n ^ (h i))⁻¹ * included g (r i) := by
  rw [inc_apply,inc_apply,mult_radical (u i).1 (cycl_mirror a),phase_eq (u i).1 g,
    IntermediateField.coe_mul,IntermediateField.coe_mul,mirror_apply,(u i).1.2.1,star_coe,
    v,map_mul,map_pow,← Complex.inv_eq_conj ((is_primitive p).norm'_eq_one p.ne'),
    inv_pow,← star_coe,(u i).1.2.1,mul_left_comm]

def twiceShift (h : ι → ℕ) := fun i => (2:ℤ) * h i

theorem jump_double (n d : ℕ) :
    jump n (2*(d:ℤ)) = (primitive n ^ d)^2 := by
  change _ = (Complex.exp (theta/n) ^ d)^2
  rw [jump,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem relative_mirror (p : 0 < n) (a : cycl n τ) (u : marked n t r)
    (h : ι → ℕ) (v : ∀ i, (τ (r i):ℂ) = primitive n ^ (h i) * (r i:ℂ)) (g : G) :
    relative n r (τ*g) (mirror τ*g) (twiceShift h) := by
  intro i
  rw [shift_phase a u h v,shift_mirror p a u h v,twiceShift,jump_double,← mul_assoc,sq,
    mul_assoc _ _ (_⁻¹),mul_inv_cancel₀ (pow_ne_zero _ ((is_primitive p).ne_zero p.ne')),mul_one]

theorem translated_all (q : Shape ι) (p : 0 < n) (u : marked n t r)
    (h : ι → ℕ) (w : realizes H n r h) :
    ∃ τ ∈ H, ∀ g : G, ∃ g' f' : G, relative n r g' f' (twiceShift h) ∧
      conjugate (discrepancy q n r g g) τ = measured q n r g' f' := by
  obtain ⟨τ,b,a,v⟩ := w
  exact ⟨τ,b,fun g => ⟨_,_,relative_mirror p a u h v g,observed_at _ _ _ _ _ _⟩⟩

end Hilbert
end Kummer
end FeedbackProof
end
