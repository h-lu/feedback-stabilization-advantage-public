module

public import FeedbackRates.Proofs.ClockPair

/-!
# Uniform accuracy of the comparison between two embeddings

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

theorem action_size (a : (z:ℂ) = primitive n) (p : 0 < n) (u : marked n t r)
    (i : ι) (g : G) (c : Fin n) :
    limitOn (conjugate (action n z (r i) c) g) (ceiling n (t i)) := by
  obtain ⟨_,_,l⟩ := labels p a u g
  rw [action_at]
  have w : limitOn (conjugate (cyclic n z (r i)⁻¹) g) (exp |t i|) := inverse_bound p a u g i
  exact ((w.mul (digit_limit c) (Real.exp_pos _).le).mul (l.bound p u i)
    (by positivity)).mono (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem paired_evaluation (q : Shape ι) (a : (z:ℂ) = primitive n)
    (l : Labels n z r g c h) (l' : Labels n z r f c h')
    (p : 0 < n) (u : marked n t r) (v : ∀ i, small (clock n (t i)) k B)
    (b : 0 ≤ B) (d : 0 ≤ Y)
    (e : ∀ i, exp |t i| ≤ Y) (j : ∀ i, ceiling n (t i) ≤ Y)
    (w : ∀ i, (n:ℝ)+‖normalized (twice t) i‖+n ≤ Y) :
    small (observed q n z r c g f -
      diagonal (fun a => q.quad (fun i => offset c h' h (twice t) i a)))
      (4*(k+k)) (4*(n*((Y+Y)*(2*(n*(Y*B)))))) := by
  exact evaluate q (fun i => twisted (action n z (r i) c) g f) (offset c h' h (twice t)) 1
    (fun i => (twisted_small a l l' p u i (v i)).mono le_rfl (by gcongr; apply e))
    (fun i => by
      rw [twisted_at]
      exact ((action_size a p u i g c).mono (j i)).sub
        ((action_size a p u i f c).reflect.mono (j i)))
    (fun i => (offset_limit _ _ _ _ _).mono ((w i).trans (le_add_of_nonneg_right d)))
    (by positivity)

theorem paired_estimate (q : Shape ι) [Fintype ι] (v : ∀ i, t i ≠ 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {z : A}, (z:ℂ) = primitive n → ∀ {r : ι → A}, marked n t r →
        ∀ {g f c h h'}, Labels n z r g c h → Labels n z r f c h' →
        small (observed q n z r c g f -
          diagonal (fun a => q.quad (fun i => offset c h' h (twice t) i a)))
            (allowance n m) (exp (-(σ*n))) := by
  let M := m*2+1
  obtain ⟨s,e⟩ := step_bounds M
  obtain ⟨σ,B,l,_,f⟩ := clock_bound s e
  let δ := step M
  have d : 0 < σ*δ := mul_pos l s
  have b : ∀ᶠ n : ℕ in atTop, ∀ i, small (clock n (t i)) (expense n ⌈δ*n⌉₊ δ)
      (n*exp (-(σ*δ*n))) := eventually_all.mpr fun i => scales _ s l (f (t i) (v i))
  have a := eventually_all.mpr (fun i => controls (t i))
  have a' := eventually_all.mpr (fun i => controls (twice t i))
  refine ⟨σ*δ/2,half_pos d,?_⟩
  filter_upwards [eventually_gt_atTop 0,b,a,a',fits M,absorb d 16 13]
    with n p x y y' u w
  intro z vz r vr g f c h h' l l'
  have b := paired_evaluation q vz l l' p vr x (by positivity) (by positivity : 0 ≤ (n:ℝ)^5)
    (fun i => (y i).1) (fun i => (y i).2.1) (fun i => (y' i).2.2)
  refine b.mono ?_ (le_trans (le_of_eq (by ring)) w)
  change 4 * expense n ⌈δ*n⌉₊ δ ≤ allowance n M at u
  rw [allowance,Nat.le_div_iff_mul_le (Nat.succ_pos _)] at u ⊢
  exact le_trans (le_of_eq (by simp only [M,Nat.succ_eq_add_one]; ring)) u

end Clock

end Kummer
end FeedbackProof
end
