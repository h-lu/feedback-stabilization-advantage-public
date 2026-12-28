module

public import FeedbackRates.Proofs.HilbertWindow

/-!
# Quadratic recovery at any exponential precision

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


def target (q : Shape ι) (t : ι → ℝ) (s : ι → ℤ) :=
  q.quad (fun i => line (twice t i) (s i))

theorem central (q : Shape ι) (t : ι → ℝ) : target q t 0 = (4:ℂ)*q.quad t := by
  simp only [target,Shape.quad,line,twice,Pi.zero_apply,Int.cast_zero]
  push_cast
  ring

theorem factor (q : Shape ι) (t : ι → ℝ) (s : ι → ℤ) :
    target q t s = theta^2 * q.quad (lifted (twice t) s) := by
  rw [← Shape.quad_scale]
  exact congrArg q.quad (funext fun i => by
    simp only [line,lifted,Pi.add_apply,normalized]
    field_simp [theta_ne]
    ring)

theorem evaluate_at (q : Shape ι) (p : 2 ≤ n) (e : 0 ≤ σ)
    (h : marked n t r) (w : ∀ i, exp |t i| ≤ n) (x : ∀ i, exp σ * (4*|t i|) ≤ n)
    (d : (B+2)*n ≤ σ*k) (s : ι → ℤ) (v : band n (scale σ) s) (a : relative n r g f s) :
    small (measured q n r g f - scalarMatrix n (target q t s)) (4*(k+k))
      (8*n^5*exp (-(B*n))) := by
  have l : 0 < n := by omega
  have y : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have b (i : ι) := simple_bounds e (x i) (v i)
  have u := Clock.evaluate q (fun i => coupling n (r i) g f)
      (fun i _ => line (twice t i) (s i)) 1
      (fun i => elementary l h s a i e (step_line σ (x _) (v _)) (b _).1 d)
      (fun i => coupled_size p h w i g f)
      (fun i => limitOn.diag (fun _ => (b _).2.trans (le_self_pow₀ y (by norm_num))))
      (by positivity)
  exact u.mono le_rfl (le_of_eq (by ring))

theorem local_readout (q : Shape ι) [Fintype ι] (t : ι → ℝ) (m : ℕ) (b : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r →
      ∀ {g f s}, band n δ s → relative n r g f s →
        small (measured q n r g f - scalarMatrix n (target q t s))
          (allowance n m) (exp (-(B*n))) := by
  let σ := (2*B+2)/step m
  have k := (step_bounds m).1
  have p : 0 < 2*B := by positivity
  refine ⟨_,(scale_bounds σ).1,(scale_bounds σ).2,?_⟩
  filter_upwards [eventually_ge_atTop 2,large σ t,fits m,absorb p 8 5] with n l w i j
  intro r h g f s v a
  have u := evaluate_at q l (σ:=σ) (by unfold σ; positivity) h w.1 w.2 (times p m n) s v a
  rw [show 2*B/2 = B by ring] at j
  unfold Clock.expense at i
  exact u.mono (by omega) j

end Hilbert
end Kummer
end FeedbackProof
end
