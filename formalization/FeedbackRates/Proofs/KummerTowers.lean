module

public import FeedbackRates.Proofs.KummerPackets

/-!
# The same packet specifies the translation at all lower levels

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

theorem marked_coherent {s : ι → A} (b : 0 < N) (w : n*k = N)
    (d : marked n t r) (e : marked N t s) (i : ι) : s i ^ k = r i := by
  apply Subtype.ext
  rw [IntermediateField.coe_pow,(e i).2,(d i).2,← Complex.ofReal_pow,← Real.exp_nat_mul]
  have c : 0 < k := Nat.pos_of_mul_pos_left (w ▸ b : 0 < n*k)
  rw [← w,Nat.cast_mul,← div_div,mul_div_cancel₀ _ (by positivity)]

theorem primitive_coherent {k : ℕ} (b : 0 < N) (w : n*k = N) :
    primitive N ^ k = primitive n := by
  have c : 0 < k := Nat.pos_of_mul_pos_left (w ▸ b : 0 < n*k)
  rw [primitive,primitive,← Complex.exp_nat_mul,← w,Nat.cast_mul,← div_div,
    mul_div_cancel₀ _ (by exact_mod_cast c.ne')]

def sends (n : ℕ) (r : ι → A) (h : ι → ℕ) (g : G) :=
  cycl n g ∧ ∀ i, (g (r i):ℂ) = primitive n ^ (h i) * (r i:ℂ)

theorem restriction {g : G} {s : ι → A} {h : ι → ℕ}
    (b : 0 < N) (w : n ∣ N) (d : marked n t r) (e : marked N t s)
    (u : sends N s h g) : sends n r h g := by
  obtain ⟨k,w⟩ := w
  refine ⟨fun z p => u.1 z (by rw [w,pow_mul,p,one_pow]),fun i => ?_⟩
  rw [← marked_coherent b w.symm d e i,map_pow,IntermediateField.coe_pow,u.2 i,
    mul_pow,← pow_mul,mul_comm (h i),pow_mul,primitive_coherent b w.symm,
    IntermediateField.coe_pow]

theorem packet {H : Subgroup G} {h : ι → ℕ} (w : realizes H n r h) :
    ∃ a : G ⧸ lock H n r, ∀ g : G, (g : G ⧸ lock H n r) = a → g ∈ H ∧ sends n r h g := by
  obtain ⟨x,u,c,e⟩ := w
  refine ⟨x,fun g b => ?_⟩
  obtain ⟨f,l,t⟩ : x⁻¹ * g ∈ H ∧ cycl n (x⁻¹ * g) ∧
      ∀ i, (x⁻¹ * g) (r i) = r i := QuotientGroup.eq.mp b.symm
  refine ⟨by simpa using H.mul_mem u f,fun z v => ?_,fun i => ?_⟩
  · exact (x.symm_apply_eq.mp (l z v)).trans (c z v)
  have j : g (r i) = x (r i) := x.symm_apply_eq.mp (t i)
  rw [j,e]

end Kummer
end FeedbackProof
end
