module

public import FeedbackRates.Proofs.DegreeBox

/-!
# A rectangular Bézout bound via syzygies of relatively prime polynomials

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {d : Fin 2 → ℕ}

def times (p : Ring2) (e : p ∈ Rect d) (a : Fin 2 → ℕ) : Rect a →ₗ[ℝ] Rect (d+a) :=
  ((LinearMap.mulLeft ℝ p).comp (Rect a).subtype).codRestrict _
    (fun z => mul_box e z.property)

theorem rels (p q : Ring2) (e : q ∈ Rect (limits p)) (n : p ≠ 0) (k : IsRelPrime p q)
    (d : Fin 2 → ℕ) :
    finrank ℝ (LinearMap.ker ((times p (own p) (limits p+d)).coprod
      (times q e (limits p+d)))) ≤ finrank ℝ (Rect d) := by
  let A := (-times q e d).prod (times p (own p) d)
  have z : LinearMap.ker ((times p (own p) (limits p+d)).coprod
      (times q e (limits p+d))) ≤ LinearMap.range A := by
    rintro ⟨u,v⟩ w
    have h : p*u.val+q*v.val = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp w)
    have g : p ∣ q*v.val := ⟨-u.val,by rw [mul_neg]; linear_combination h⟩
    obtain ⟨a,b⟩ := k.dvd_of_dvd_mul_left g
    have l := v.property
    rw [b] at l
    refine ⟨⟨a,sub_box n l⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext b.symm)⟩
    change -(q*a) = u.val
    rw [b] at h
    apply mul_left_cancel₀ n
    linear_combination -h
  exact (Submodule.finrank_mono z).trans A.finrank_range_le

theorem codim {W : Type} [AddCommGroup W] [Module ℝ W] (p q : Ring2)
    (e : q ∈ Rect (limits p)) (n : p ≠ 0) (k : IsRelPrime p q)
    (L : Ring2 →ₗ[ℝ] W) (z : ∀ a b, L (p*a+q*b) = 0) (d : Fin 2 → ℕ) :
    finrank ℝ (LinearMap.range (L.comp (Rect (limits p+(limits p+d))).subtype)) ≤
      2 * degreeOf 0 p * degreeOf 1 p := by
  let B := (times p (own p) (limits p+d)).coprod (times q e (limits p+d))
  let U := L.comp (Rect (limits p+(limits p+d))).subtype
  have w : LinearMap.range B ≤ LinearMap.ker U := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (z a.val b.val)
  have h : finrank ℝ (LinearMap.ker B) ≤ finrank ℝ (Rect d) := rels p q e n k d
  have a := U.finrank_range_add_finrank_ker
  have b := B.finrank_range_add_finrank_ker
  rw [finrank_prod] at b
  simp only [rect_dim,Pi.add_apply,limits] at a b h
  change finrank ℝ (LinearMap.range U) ≤ _
  nlinarith [Submodule.finrank_mono w]

end Torus
end FeedbackProof
end
