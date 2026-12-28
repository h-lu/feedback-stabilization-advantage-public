module

public import FeedbackRates.Proofs.SieveArbitrary
public import FeedbackRates.Proofs.KummerFinite

/-!
# Independent samples of the short roots above a fixed image of the long cycle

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

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}
variable {H : Subgroup G} {f : G}

abbrev Grid (ι : Type) (D b : ℕ) := ι → Fin (b/D)

structure Orbit (H : Subgroup G) (D b N : ℕ) (r : ι → A) where
  sample : Grid ι D b → G
  mem : ∀ i, sample i ∈ H
  fixing : ∀ i, cycl N (sample i)
  unique : ∀ i j, (∀ k, sample i (r k) = sample j (r k)) → i = j

theorem grid_card [DecidableEq ι] : Fintype.card (Grid ι D b) =
    (b/D)^Fintype.card ι := by simp [Grid]

omit [Fintype ι] in
theorem reduce_marking {s : ι → A} (d : 0 < n) (p : 0 < b)
    (u : marked b t r) (v : marked (n*b) t s) (i : ι) :
    s i ^ n = r i := by
  apply (algebraicClosure ℚ ℂ).val.injective
  change ((s i ^ n:A):ℂ) = (r i:ℂ)
  rw [IntermediateField.coe_pow,(v i).2,(u i).2,← Complex.ofReal_pow,
      ← Real.exp_nat_mul,Nat.cast_mul]
  congr 2
  field_simp

omit [Fintype ι] in
theorem orbit_at (d : 0 < n) (p : 0 < b) (a : 0 < D) (u : marked b t r)
    (e : ∀ i, rationalExp (t i))
    (v : ∀ {s : ι → A}, marked (n*b) t s →
      ∀ h : ι → ℕ, Kummer.realizes H (n*b) s (fun i => D*h i)) :
    Nonempty (Orbit H D b (n*b) r) := by
  obtain ⟨s,w⟩ := marking (Nat.mul_pos d p) e
  choose F h c y using fun i : Grid ι D b => v w (fun j => (i j).val)
  refine ⟨F,h,c,fun i j l => ?_⟩
  have lt (i : Grid ι D b) (k : ι) : D*(i k).val*n < n*b := by
    rw [Nat.mul_comm _ n]
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (i k).isLt a) (Nat.mul_div_le _ _)) d
  funext k
  have g := l k
  rw [← reduce_marking d p u w] at g
  have z := congrArg (fun z : A => (z:ℂ)) g
  simp only [map_pow,IntermediateField.coe_pow,y,mul_pow,← pow_mul] at z
  have ne : (s k:ℂ) ≠ 0 := by rw [(w k).2]; simp
  have f := (is_primitive (Nat.mul_pos d p)).pow_inj (lt i k) (lt j k)
    (mul_right_cancel₀ (pow_ne_zero n ne) z)
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left a (Nat.eq_of_mul_eq_mul_right d f))

omit [Fintype ι] in
theorem orbit_face (F : Orbit H D b N r) (w : z^N = 1) (h : faces N z f c)
    (i : Grid ι D b) : faces N z (F.sample i * f) c := by
  change (F.sample i (f z):ℂ) = _
  rw [F.fixing i (f z) (by rw [← map_pow,w,map_one])]
  exact h

omit [Fintype ι] in
theorem orbit_unique (F : Orbit H D b (n*b) r) (u : marked b t r) (f : G)
    {i j : Grid ι D b} (y : tag r (F.sample i*f) l)
    (w : tag r (F.sample j*f) l) : i = j := by
  apply F.unique
  intro k
  have a : (F.sample i*f) (r k) = (F.sample j*f) (r k) :=
    (algebraicClosure ℚ ℂ).val.injective ((y k).trans (w k).symm)
  have b' (i : Grid ι D b) : cycl b (F.sample i) := by
    intro z v
    apply F.fixing i
    rw [Nat.mul_comm,pow_mul,v,one_pow]
  rw [mult_radical (u k).1 (b' i),mult_radical (u k).1 (b' j)] at a
  exact mul_left_cancel₀ (scalar_ne _) a

end Sieve
end Clock

end Kummer
end FeedbackProof
end
