module

public import FeedbackRates.Proofs.ClockTransport

/-!
# Uniform height of the algebraic matrix used to compare embeddings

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

variable {f τ : G} {Z W : Matrix (Fin n) (Fin n) A}

theorem clears.twist (d : clears m Z) (g f : G) : clears m (twisted Z g f) := by
  intro i j
  rw [twisted,Matrix.sub_apply,mul_sub,Matrix.map_apply,Matrix.map_apply]
  have v (u : G) : IsIntegral ℤ ((m:A)*u (Z i j)) := by
    simpa only [map_mul,map_natCast] using (d i j).map u
  exact (v _).sub (v _)

theorem clears.action_matrix (p : 0 < n) (e : z^n = 1) {q : ℚ} (v : w^n = q) (c : Fin n) :
    clears (divisor n q) (action n z w c) := by
  have w' : w⁻¹^n = (↑q⁻¹:A) := by rw [inv_pow,v,Rat.cast_inv]
  have g := ((clears.cyclic_matrix p e (q:=q⁻¹) w').mul
    (clears.diag (fun j => (c*j).val))).mul (clears.cyclic_matrix p e v)
  simpa only [Nat.mul_one,divisor,action] using g

theorem clears.pair_matrix (q : Shape ι) (p : 0 < n) (e : z^n = 1)
    {s : ι → ℚ} (v : ∀ i, r i^n = s i) (d : ∀ i, (s i).den ≤ n)
    (u : ∀ i, ((s i)⁻¹).den ≤ n) (c : Fin n) (g f : G) :
    ∃ k, 0 < k ∧ k ≤ n^16 ∧ clears k (pair q n z r c g f) := by
  have b (i : ι) := (clears.action_matrix p e (v i) c).twist g f
  have a (i : ι) := (divisor_bound p (s i) (d i) (u i)).1
  have r (i : ι) := (divisor_bound p (s i) (d i) (u i)).2
  refine ⟨_,?_,?_,((b q.a).mul (b q.b)).sub ((b q.c).mul (b q.d))⟩
  · exact Nat.mul_pos (Nat.mul_pos (a _) (a _)) (Nat.mul_pos (a _) (a _))
  exact (Nat.mul_le_mul (Nat.mul_le_mul (r _) (r _)) (Nat.mul_le_mul (r _) (r _))).trans_eq
    (by ring)

theorem pair_size (q : Shape ι) (a : (z:ℂ) = primitive n) (p : 2 ≤ n)
    (u : marked n t r) (e : ∀ i, ceiling n (t i) ≤ (n:ℝ)^5)
    (g f τ : G) (c : Fin n) :
    limitOn (conjugate (pair q n z r c g f) τ) ((n:ℝ)^16) := by
  rw [pair_at]
  have v (i : ι) : limitOn
      (conjugate (twisted (action n z (r i) c) (τ*g) (mirror τ*f)) 1)
      ((n:ℝ)^5+n^5) := by
    rw [twisted_at]
    have b (w : G) := (action_size a (by omega) u i w c).mono (e i)
    exact (b _).sub (b _).reflect
  have b := ((v q.a).mul (v q.b) (by positivity)).sub ((v q.c).mul (v q.d) (by positivity))
  simp only [observed,conjugate,pair,test,Matrix.map_sub _ (map_sub (included _)),Matrix.map_mul]
  have d : (2:ℝ) ≤ n := by exact_mod_cast p
  refine b.mono ?_
  calc
    _ = 2^3*(n:ℝ)^11 := by ring
    _ ≤ (n:ℝ)^3*(n:ℝ)^11 := by gcongr
    _ = (n:ℝ)^14 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem pair_cost (q : Shape ι) [Fintype ι] (v : ∀ i, rationalExp (t i)) :
    ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
      ∀ {r : ι → A}, marked n t r → ∀ c g f,
        controlled (pair q n z r c g f) (16*log n) := by
  choose s h using v
  have d := eventually_all.mpr (fun i => eventually_ge_atTop (s i).den)
  have b := eventually_all.mpr (fun i => eventually_ge_atTop ((s i)⁻¹).den)
  have y := eventually_all.mpr (fun i => controls (t i))
  filter_upwards [eventually_ge_atTop 2,d,b,y] with n a d b y
  intro z e r u c g f
  have p : 0 < n := by omega
  have t : z^n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,e,(is_primitive p).pow_eq_one,IntermediateField.coe_one]
  have w : exp (16*log n) = (n:ℝ)^16 := by
    rw [show (16:ℝ) = ↑(16:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  obtain ⟨k,i,j,l⟩ := clears.pair_matrix q p t
    (fun i => constant_power p (h i) (u i).2) d b c g f
  refine ⟨⟨k,i,?_,l⟩,fun τ _ _ => ?_⟩
  · rw [w]; exact_mod_cast j
  rw [w]
  exact pair_size q e a u (fun i => (y i).2.1) g f τ c _ _

end Clock

end Kummer
end FeedbackProof
end
