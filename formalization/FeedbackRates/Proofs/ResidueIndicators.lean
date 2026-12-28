module

public import FeedbackRates.Proofs.WeightedGrams
public import Mathlib.RingTheory.Binomial

/-!
# Selecting cyclic residues in an integral lattice of diagonal functions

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

namespace Window
variable {X : Type}

/-- Arithmetic control will be applied in a second basis. -/
structure Frame (X : Type) where
  ring : Subring (X → A)
  const : ∀ v : A, IsIntegral ℤ v → (fun _ => v) ∈ ring

variable (F : Frame X) {a b : X → ℕ}

def knows (F : Frame X) (z : A) (a : X → ℕ) : Prop :=
  (fun x => z^(a x)) ∈ F.ring

theorem power_reduction (e : z^n = 1) (m : ℕ) : z^(m%n) = z^m := by
  have h := congrArg (fun k => z^k) (Nat.mod_add_div m n)
  simpa only [pow_add,pow_mul,e,one_pow,mul_one] using h

theorem root_orthogonal (u : IsPrimitiveRoot z n) (p : 0 < n) (a : ℕ) (i : Fin n) :
    ∑ j ∈ Finset.range n, (z^a * (z^i.val)⁻¹)^j =
      if (⟨a%n,Nat.mod_lt a p⟩ : Fin n) = i then (n:A) else 0 := by
  have k : z^i.val ≠ 0 := pow_ne_zero _ (u.ne_zero p.ne')
  split
  next e =>
    have h : z^a = z^i.val := by
      rw [← power_reduction u.pow_eq_one a,← Fin.ext_iff.mp e]
    simp [h,k]
  next e =>
    have b : z^a * (z^i.val)⁻¹ ≠ 1 := by
      rw [← div_eq_mul_inv,Ne,div_eq_one_iff_eq k,← power_reduction u.pow_eq_one a]
      exact fun v => e (Fin.ext (u.pow_inj (Nat.mod_lt a p) i.isLt v))
    have c : (z^a * (z^i.val)⁻¹)^n = 1 := by
      rw [mul_pow,pow_right_comm z a,inv_pow,pow_right_comm z i.val,u.pow_eq_one,
        one_pow,one_pow,inv_one,mul_one]
    exact (mul_eq_zero.mp ((geom_sum_mul _ n).trans (by rw [c,sub_self]))).resolve_right
      (sub_ne_zero.mpr b)

def residue (p : 0 < n) (a : X → ℕ) (x : X) : Fin n :=
  ⟨a x % n,Nat.mod_lt _ p⟩

theorem project (u : IsPrimitiveRoot z n) (p : 0 < n) (h : knows F z a) (i : Fin n) :
    (fun x => if residue p a x = i then (n:A) else 0) ∈ F.ring := by
  let P := fun x => z^(a x) * (z^i.val)⁻¹
  have k : IsIntegral ℤ ((z^i.val)⁻¹) := IsIntegral.of_pow p (by
    rw [inv_pow,pow_right_comm z i.val,u.pow_eq_one,one_pow,inv_one]; exact isIntegral_one)
  have b : P ∈ F.ring := F.ring.mul_mem h (F.const _ k)
  have e : (fun x => if residue p a x = i then (n:A) else 0) =
      ∑ j ∈ Finset.range n, P^j := by
    funext x
    rw [Finset.sum_apply]
    simp only [Pi.pow_apply]
    exact (root_orthogonal u p _ _).symm
  rw [e]
  exact F.ring.sum_mem fun _ _ => F.ring.pow_mem b _

theorem sample (u : IsPrimitiveRoot z n) (p : 0 < n) (h : knows F z a)
    (f : Fin n → A) (e : ∀ i, IsIntegral ℤ (f i)) :
    (fun x => (n:A)*f (residue p a x)) ∈ F.ring := by
  let t (i : Fin n) := fun x => (if residue p a x = i then (n:A) else 0) * f i
  have k : (fun x => (n:A)*f (residue p a x)) = ∑ i, t i := by
    funext x
    simp [t,Finset.sum_apply]
  rw [k]
  exact F.ring.sum_mem fun i _ => F.ring.mul_mem (project F u p h i) (F.const _ (e i))

theorem double (u : IsPrimitiveRoot z n) (p : 0 < n)
    (h : knows F z a) (b' : knows F z b)
    (f : Fin n → Fin n → A) (e : ∀ i j, IsIntegral ℤ (f i j)) :
    (fun x => (n:A)^2 * f (residue p a x) (residue p b x)) ∈ F.ring := by
  let t (i : Fin n) := fun x =>
    (if residue p a x = i then (n:A) else 0) * ((n:A)*f i (residue p b x))
  have k : (fun x => (n:A)^2 * f (residue p a x) (residue p b x)) = ∑ i, t i := by
    funext x
    simp [t,Finset.sum_apply,sq,mul_assoc]
  rw [k]
  exact F.ring.sum_mem fun i _ => F.ring.mul_mem (project F u p h i)
    (sample F u p b' _ (e i))

theorem knows_add (h : knows F z a) (v : knows F z b) :
    knows F z (fun x => a x + b x) := by
  simp only [knows,pow_add]
  exact F.ring.mul_mem h v

theorem knows_zero (z : A) : knows F z (fun _ => 0) := by
  simp only [knows,pow_zero]
  exact F.ring.one_mem

end Window

end Kummer
end FeedbackProof
end
