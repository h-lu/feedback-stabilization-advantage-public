module

public import FeedbackRates.Proofs.WeylHeight

/-!
# Matrices with one denominator for all branches of the quadratic test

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

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

def funded (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) :=
  ∃ D : ℕ, 0 < D ∧ D ≤ n^16 ∧ ∀ J : ι → ℕ, box n J →
    clears D (target q n z r J) ∧ ∀ g : G,
      limitOn (conjugate (target q n z r J) g) ((n:ℝ)^16)

theorem table_cost [Fintype ι] (q : Shape ι) (v : ∀ i, rationalExp (t i)) :
    ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
      ∀ {r : ι → A}, marked n t r → funded q n z r := by
  choose s h using v
  have d := eventually_all.mpr (fun i => eventually_ge_atTop (s i).den)
  have b := eventually_all.mpr (fun i => eventually_ge_atTop ((s i)⁻¹).den)
  have y := eventually_all.mpr (fun i =>
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (exp |t i|)))
  filter_upwards [eventually_ge_atTop 2,d,b,y] with n a d b y
  intro z e r u
  have p : 0 < n := by omega
  have t : z^n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,e,(is_primitive p).pow_eq_one,IntermediateField.coe_one]
  have x (i : ι) := constant_power p (h i) (u i).2
  have k (i j : ι) := common_size p (s i) (s j) (d i) (d j) (b i) (b j)
  refine ⟨_,Nat.mul_pos (k q.a q.b).1 (k q.c q.d).1,
    (Nat.mul_le_mul (k _ _).2 (k _ _).2).trans_eq (by ring),fun J a' => ?_⟩
  have l (i j : ι) := probe_clear p t (x i) (x j) (a' i) (a' j)
  refine ⟨(l q.a q.b).sub (l q.c q.d),fun g => ?_⟩
  have m (i j : ι) := probe_size p e u y g i j (a' i) (a' j)
  have w := (m q.a q.b).sub (m q.c q.d)
  simp only [conjugate,target,Matrix.map_sub _ (map_sub _)]
  have aR : (2:ℝ) ≤ n := by exact_mod_cast a
  refine w.mono ?_
  calc
    _ = 2*(n:ℝ)^9 := (two_mul _).symm
    _ ≤ (n:ℝ)*(n:ℝ)^9 := mul_le_mul_of_nonneg_right aR (by positivity)
    _ = (n:ℝ)^10 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem funded.control (p : 0 < n) (a : funded q n z r) (h : box n J) :
    controlled (target q n z r J) (16*log n) := by
  obtain ⟨D,l,e,f⟩ := a
  have w : exp (16*log n) = (n:ℝ)^16 := by
    rw [show (16:ℝ) = ↑(16:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  refine ⟨⟨D,l,?_,(f J h).1⟩,fun g i j => ?_⟩
  · rw [w]; exact_mod_cast e
  rw [w]
  exact (f J h).2 g i j

end Weyl

end Clock

end Kummer
end FeedbackProof
end
