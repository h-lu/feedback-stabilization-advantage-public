module

public import FeedbackRates.Proofs.ClockDefect

/-!
# Clock labels under arbitrary embeddings of the radical and cyclotomic field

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

theorem cyclic_map (n : ℕ) (z w : A) (g : G) :
    conjugate (cyclic n z w) g = cyclic n (included g z) (included g w) := by
  ext i j
  simp only [conjugate,cyclic,Matrix.map_apply,of_apply,map_sum,map_div₀,map_pow,
    map_mul,map_inv₀,map_natCast]

theorem label_exists (p : 0 < n) (a : (z:ℂ) = primitive n) (g : G) :
    ∃ c : Fin n, included g z = primitive n ^ c.val ∧
      Function.Bijective (fun j => c*j) := by
  let : NeZero n := ⟨p.ne'⟩
  have u : IsPrimitiveRoot ((algebraicClosure ℚ ℂ).val z) n := by
    change IsPrimitiveRoot (z:ℂ) n
    rw [a]
    exact is_primitive p
  have b : IsPrimitiveRoot (included g z) n :=
    (u.of_map_of_injective (algebraicClosure ℚ ℂ).val.injective).map_of_injective
      (included g).injective
  obtain ⟨c,l,e⟩ := (is_primitive p).eq_pow_of_pow_eq_one b.pow_eq_one
  let k : Fin n := ⟨c,l⟩
  refine ⟨k,e.symm,Finite.injective_iff_bijective.mp ?_⟩
  intro i j h
  change k*i = k*j at h
  have key (i : Fin n) : primitive n ^ (k*i).val = (included g z)^i.val := by
    rw [Fin.val_mul,← e,← pow_mul]
    simpa only [← (is_primitive p).eq_orderOf] using
      pow_mod_orderOf (primitive n) (c*i.val)
  exact Fin.ext (b.pow_inj i.isLt j.isLt (by rw [← key,← key,h]))

theorem translate_exists (p : 0 < n) (a : pure n w) (g : G) :
    ∃ h : Fin n, included g w = primitive n ^ h.val * (w:ℂ) := by
  let : NeZero n := ⟨p.ne'⟩
  have t : (scalar n (phase a g):ℂ)^n = 1 := by
    rw [← IntermediateField.coe_pow,scalar_pow,IntermediateField.coe_one]
  obtain ⟨h,l,e⟩ := (is_primitive p).eq_pow_of_pow_eq_one t
  refine ⟨⟨h,l⟩,?_⟩
  rw [inc_apply,phase_eq a g,IntermediateField.coe_mul,← e]

def Labels (n : ℕ) (z : A) (r : ι → A) (g : G) (c : Fin n) (h : ι → Fin n) :=
  included g z = primitive n ^ c.val ∧ Function.Bijective (fun j => c*j) ∧
  ∀ i, included g (r i) = primitive n ^ (h i).val * (r i:ℂ)

theorem labels (p : 0 < n) (a : (z:ℂ) = primitive n) (u : marked n t r) (g : G) :
    ∃ c h, Labels n z r g c h := by
  obtain ⟨c,l,b⟩ := label_exists p a g
  choose h e using fun i => translate_exists p (u i).1 g
  exact ⟨c,h,l,b,e⟩

variable {g : G} {c : Fin n} {h : ι → Fin n}

theorem Labels.transport (l : Labels n z r g c h) (p : 0 < n) (u : marked n t r) (i : ι) :
    conjugate (cyclic n z (r i)) g =
      (carrier n (t i)).submatrix (fun j => c*j) (fun j => c*j+h i) := by
  rw [cyclic_map,l.1,l.2.2,(u i).2]
  ext
  exact shift (is_primitive p).pow_eq_one _ _ _ _

theorem Labels.bound (l : Labels n z r g c h) (p : 0 < n) (u : marked n t r) (i : ι) :
    bounded (conjugate (cyclic n z (r i)) g) |t i| := by
  rw [l.transport p u i]
  exact fun _ _ => carrier_bound p (t i) _ _

def digit (c : Fin n) (i : Fin n) : ℂ := (c*i).val

def translated (c h : Fin n) (x : ℝ) (i : Fin n) : ℂ := ((c*i+h).val:ℂ) + (x:ℂ)/theta

theorem Labels.lift (l : Labels n z r g c h) (p : 0 < n) (u : marked n t r) (i : ι)
    (b : small (clock n (t i)) k Y) :
    small (difference (conjugate (cyclic n z (r i)) g) (digit c) (translated c (h i) (t i))) k Y := by
  rw [l.transport p u i]
  exact b.map (fun j => c*j) (fun j => c*j+h i)

end Clock

end Kummer
end FeedbackProof
end
