module

public import FeedbackRates.Proofs.SieveDichotomy

/-!
# The height bound counts each pair of cyclic matrices just once per slot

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

def price (n N L : ℕ) (x : ℚ) :=
  N*((x⁻¹).den^n) * (n^L * (N*x.den^n))

theorem price_bound {x : ℚ} (d : 0 < n) (p : 0 < N)
    (a : (N:ℝ) ≤ E) (f : (n:ℝ)^L ≤ E)
    (j : (x.den:ℝ)^n ≤ E) (i : ((x⁻¹).den:ℝ)^n ≤ E) :
    0 < price n N L x ∧ (price n N L x:ℝ) ≤ E^5 := by
  have u : 0 ≤ E := (Nat.cast_nonneg _).trans a
  unfold price
  refine ⟨by have := x.den_pos; have := (x⁻¹).den_pos; positivity,?_⟩
  push_cast
  exact (mul_le_mul (mul_le_mul a i (by positivity) u)
    (mul_le_mul f (mul_le_mul a j (by positivity) u) (by positivity) u) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem priced (d : 0 < n) (p : 0 < N) (e : z^N = 1) {x : ℚ} (v : w^N = (x:A)^n)
    (c : Fin N) (f : ℤ[X]) (k : f.natDegree ≤ L) :
    clears (price n N L x) (reading n z w c f) := by
  rw [← Rat.cast_pow] at v
  have y := clears_reading d p e v c f k
  rw [← inv_pow,Rat.den_pow,Rat.den_pow] at y
  exact y

omit [Fintype ι] in
theorem denom_panel (d : 0 < n) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r) (v : N = n*b)
    (q : Shape ι) (c : Fin N)
    (y : 2 ≤ E) (w : (N:ℝ) ≤ E) (f : (n:ℝ)^L ≤ E)
    (j : ∀ i, Pack (ready b t E L) (P i))
    (s : ∀ i, ∃ x : ℚ, exp (t i) = (x:ℝ) ∧ (x.den:ℝ)^n ≤ E ∧ ((x⁻¹).den:ℝ)^n ≤ E) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ E^39 ∧ clears m (panel q n z r c P) := by
  choose x F H Y using s
  have b₀ : 0 < b := Nat.pos_of_ne_zero (fun k => by rw [k,Nat.mul_zero] at v; omega)
  have h : z^N = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,a,(is_primitive p).pow_eq_one,IntermediateField.coe_one]
  let m (i) := price n N L (x i)
  have L₁ (i) : 0 < m i := (price_bound d p w f (H i) (Y i)).1
  have L₂ (i) : (m i:ℝ) ≤ E^5 := (price_bound d p w f (H i) (Y i)).2
  have R (i : ι) {P : ℤ[X]} (y : ready b t E L P) :
      clears (m i) (reading n z (r i) c P) :=
    priced d p h (by rw [v,Nat.mul_comm,pow_mul,constant_power b₀ (F i) (u i).2]) c _ y.1
  refine ⟨m q.a * m q.b * (m q.c * m q.d),
    Nat.mul_pos (Nat.mul_pos (L₁ _) (L₁ _)) (Nat.mul_pos (L₁ _) (L₁ _)),?_,?_⟩
  · push_cast
    have y' : 1 ≤ E := by linarith
    calc
      _ ≤ E^5*E^5*(E^5*E^5) := by gcongr <;> apply L₂
      _ = E^20 := by ring
      _ ≤ E^39 := pow_le_pow_right₀ y' (by norm_num)
  intro i k
  rw [panel,Matrix.sum_apply,Finset.mul_sum]
  refine IsIntegral.sum _ fun y _ => ?_
  obtain ⟨l,r',o,g⟩ := j y
  exact (((R q.a l).mul (R q.b r')).mul ((R q.c o).mul (R q.d g))) i k

omit [Fintype ι] in
theorem controlled_panel (d : 0 < n) (p : 0 < N)
    (a : (z:ℂ) = primitive N) (u : marked b t r) (v : N = n*b)
    (q : Shape ι) (c : Fin N)
    (y : 2 ≤ E) (w : (N:ℝ) ≤ E) (f : (n:ℝ)^L ≤ E)
    (j : ∀ i, Pack (ready b t E L) (P i))
    (s : ∀ i, ∃ x : ℚ, exp (t i) = (x:ℝ) ∧ (x.den:ℝ)^n ≤ E ∧ ((x⁻¹).den:ℝ)^n ≤ E)
    (m : ∀ i, good n b (t i) E δ) (k : (Fintype.card τ:ℝ) ≤ E)
    (e : E^39 ≤ exp B) :
    controlled (panel q n z r c P) B := by
  obtain ⟨l,g,h,y'⟩ := denom_panel d p a u v q c y w f j s
  exact ⟨⟨l,g,h.trans e,y'⟩,fun g i n =>
    (panel_bound d v p a u q c g (fun i => (m i).1) j y w k _ _).trans e⟩

end Sieve
end Clock

end Kummer
end FeedbackProof
end
