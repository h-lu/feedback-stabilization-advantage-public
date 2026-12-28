module

public import FeedbackRates.Proofs.FiniteFourier

/-!
# Integral translations and finite Fourier interpolation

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

namespace Fourier
open Matrix Estimate
variable [Fintype ι] [DecidableEq ι]

theorem permutation (u : IsPrimitiveRoot z n) (p : 0 < n) (b : ι → Fin n) :
    (basis ι u p).operator (fun x => char z x b) =
      Matrix.of fun i j => if i = j+b then 1 else 0 := by
  let P : Matrix (ι → Fin n) (ι → Fin n) A :=
    Matrix.of fun i j => if i = j+b then 1 else 0
  have e : (basis ι u p).rows * P =
      diagonal (fun x => char z x b) * (basis ι u p).rows := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul,Matrix.mul_apply]
    simp [P,basis,char_add u.pow_eq_one,mul_comm]
  rw [Coordinates.operator,Matrix.mul_assoc,← e,← Matrix.mul_assoc,
    Coordinates.dual',Matrix.one_mul]

theorem known_char (u : IsPrimitiveRoot z n) (p : 0 < n) (b : ι → Fin n) :
    (fun x => char z x b) ∈ (basis ι u p).frame.ring := by
  intro i j
  rw [permutation,Matrix.of_apply]
  split
  · exact isIntegral_one
  exact isIntegral_zero

theorem known_digit (u : IsPrimitiveRoot z n) (p : 0 < n) (i : ι) :
    knows (basis ι u p).frame z (fun x => (x i).val) := by
  let : NeZero n := ⟨p.ne'⟩
  have e : (fun x : ι → Fin n => z^(x i).val) =
      fun x => char z x (fun j => if j = i then 1 else 0) := by
    funext x
    rcases char_unit z x i with h|h
    · exact h.symm
    subst n
    simp only [show z = 1 by simpa using u.pow_eq_one,char,one_pow,Finset.prod_const_one]
  rw [knows,e]
  exact known_char u p _

variable {B C K Y : ℝ}

theorem cost (ι : Type) [Fintype ι] [DecidableEq ι] {q : ℚ} {r : A}
    (eq : r^n = q) (cc : Control q C) (a : IsPrimitiveRoot z n) (p : 0 < n) (D : ℕ)
    (f : 0 ≤ Y) (s : 2*(Fintype.card ι:ℝ)+2 ≤ Y^2)
    (h₀ : (multiplier n q D:ℝ) ≤ exp B) (h₂ : log 2+C+D*(5+3*C)+Y ≤ B) :
    affordable (present (compressed (basis ι a p) id D r)) B :=
  compressed_cost (d:=id) (ι:=ι) (F:=basis ι a p) (r:=r) (B:=B) (Y:=Y) eq cc (orth a p) a p Fin.revPerm (fun _ => rfl)
    (known_digit a p) D f s h₀ h₂

theorem rank (ι : Type) [Fintype ι] [DecidableEq ι] {r : A}
    (v : r ≠ 0) (a : IsPrimitiveRoot z n) (p : 0 < n) (D : ℕ) (g : G) :
    (conjugate (compressed (basis ι a p) id D r) g -
      conjugate (ordinary (basis ι a p) id r) g).rank * (D:ℝ)^2 ≤
      Fintype.card (ι → Fin n) * (2*(Fintype.card ι:ℝ)+2) :=
  rank_bound (d:=id) (r:=r) (basis ι a p) D v p Fin.revPerm (fun _ => rfl) g

end Fourier

end Window

end Kummer
end FeedbackProof
end
