module

public import FeedbackRates.Proofs.WeylUniform
public import FeedbackRates.Proofs.ClockRecovery

/-!
# The modulus of a branch value determines a rational power product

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

def shift (H J : ι → ℕ) (i : ι) : ℝ := H i - (J i:ℝ)

def mix (t : ι → ℝ) (H J : ι → ℕ) (i j : ι) :=
  shift H J i * t j + shift H J j * t i

theorem in_axis (a : ℝ) : ((a:ℂ)/theta).re = 0 := by
  rw [Complex.div_re,theta]
  simp

theorem central_real (t : ι → ℝ) (H J : ι → ℕ) (i j : ι) :
    (position t H J i * position t H J j / theta).re = mix t H J i j := by
  have e (i : ι) : position t H J i = (t i:ℂ) + theta * (shift H J i:ℂ) := by
    simp only [position,liftLog,shift,Complex.ofReal_sub,Complex.ofReal_natCast]
    ring
  rw [e,e,show ((t i:ℂ) + theta * (shift H J i:ℂ)) *
      (t j + theta * (shift H J j:ℂ)) /theta =
      ((t i*t j:ℝ):ℂ)/theta+(mix t H J i j:ℂ)+theta*((shift H J i*shift H J j:ℝ):ℂ) by
        have := theta_ne
        unfold mix
        push_cast
        field_simp
        ring]
  rw [Complex.add_re,Complex.add_re,in_axis]
  simp [theta]

theorem modulus (n : ℕ) (t : ι → ℝ) (H J : ι → ℕ) (i j : ι) :
    ‖center n (position t H J i) (position t H J j)‖ = exp (mix t H J i j/n) := by
  rw [center,Complex.norm_exp,← div_div,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    central_real]

theorem modulus_gap (q : Shape ι) (n : ℕ) (t : ι → ℝ) (H J : ι → ℕ) :
    |exp (mix t H J q.a q.b/n) - exp (mix t H J q.c q.d/n)| ≤ ‖value q n t H J‖ := by
  rw [← modulus,← modulus]
  exact abs_norm_sub_norm_le _ _

def coordinate (H J : ι → ℕ) (i j : ι) [DecidableEq ι] (l : ι) : ℚ :=
  if l = j then (H i:ℚ) - J i else 0

theorem form_coordinate [Fintype ι] [DecidableEq ι]
    (H J : ι → ℕ) (i j : ι) (t : ι → ℝ) :
    ∑ l, coordinate H J i j l • t l = shift H J i * t j := by
  simp [coordinate,shift,ite_smul,Rat.smul_def]

theorem inject_mix [Fintype ι] (v : covers q)
    (u : LinearIndependent ℚ t) (e : mix t H J q.a q.b = mix t H J q.c q.d) : H = J := by
  classical
  let a := fun l => coordinate H J q.a q.b l + coordinate H J q.b q.a l -
      (coordinate H J q.c q.d l + coordinate H J q.d q.c l)
  have h : ∑ l, a l • t l = 0 := by
    simp only [a,sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      form_coordinate]
    exact sub_eq_zero.mpr e
  have f := Fintype.linearIndependent_iff.mp u _ h
  have i := f q.b
  have j := f q.a
  have k := f q.d
  have l := f q.c
  simp only [a,coordinate] at i j k l
  simp [q.ab,q.ab.symm,q.ac,q.ad,q.bc,q.bd,q.ac.symm,q.ad.symm,q.bc.symm,q.bd.symm] at i j k l
  have ia : H q.a = J q.a := by exact_mod_cast sub_eq_zero.mp i
  have jb : H q.b = J q.b := by exact_mod_cast sub_eq_zero.mp j
  by_cases c : q.c = q.d
  · rw [c] at k
    simp at k
    have kd : H q.d = J q.d := by
      exact_mod_cast (show (H q.d:ℚ) = J q.d by linarith)
    funext r
    rcases v r with rfl|rfl|rfl|rfl <;> first | assumption | rwa [c]
  simp [c,Ne.symm c] at k l
  have kc : H q.c = J q.c := by exact_mod_cast (show (H q.c:ℚ) = J q.c by linarith)
  have ld : H q.d = J q.d := by exact_mod_cast (show (H q.d:ℚ) = J q.d by linarith)
  funext r
  rcases v r with rfl|rfl|rfl|rfl <;> assumption

end Weyl

end Clock

end Kummer
end FeedbackProof
end
