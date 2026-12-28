module

public import FeedbackRates.Proofs.KnotPeriod
public import FeedbackRates.Proofs.DecisionRules
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# A finite test for rational relations between two positive logarithms

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

variable {u v : ℚ} {p q : ℕ}

theorem log_power (hu : 1 < u) (hv : 1 < v) :
    (q:ℝ) * (log u / log v) = p ↔ u^q = v^p := by
  have pu : 1 < (u:ℝ) := by exact_mod_cast hu
  have pv : 1 < (v:ℝ) := by exact_mod_cast hv
  rw [← mul_div_assoc,div_eq_iff (Real.log_pos pv).ne',← Real.log_pow,← Real.log_pow,
    Real.log_injOn_pos.eq_iff (mem_Ioi.mpr (pow_pos (one_pos.trans pu) _))
      (mem_Ioi.mpr (pow_pos (one_pos.trans pv) _))]
  norm_cast

/-- A bound computed from the original fraction code suffices even before reduction. -/
def cap (u : ℚ) := Eff.pos (pack u)

@[fun_prop] theorem ccap : Computable cap := cpos.comp comp_pack

theorem num_bound (hu : 1 < u) : 1 < u.num.natAbs ∧ u.num.natAbs ≤ cap u := by
  constructor
  · have g : (u.den:ℤ) < u.num := by
      have w := hu
      rw [← Rat.num_div_den u,lt_div_iff₀ (by exact_mod_cast u.den_pos),one_mul] at w
      exact_mod_cast w
    have := u.den_pos
    omega
  have l : 0 < (Eff.den (pack u):ℤ) := by exact_mod_cast Eff.den_pos _
  have e : Rat.divInt ((Eff.pos (pack u):ℤ) - Eff.neg (pack u)) (Eff.den (pack u)) = u := by
    rw [Rat.divInt_eq_div, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ← rat_eq,pack_spec]
  have pos : (0:ℤ) < (Eff.pos (pack u):ℤ) - Eff.neg (pack u) := by
    have z : (0:ℚ) < u := one_pos.trans hu
    rw [← e,Rat.divInt_eq_div,lt_div_iff₀ (by exact_mod_cast l),zero_mul] at z
    exact_mod_cast z
  have t := Rat.num_dvd ((Eff.pos (pack u):ℤ) - Eff.neg (pack u)) l.ne'
  rw [e] at t
  have g := Int.le_of_dvd pos t
  have h := Rat.num_pos.mpr (one_pos.trans hu)
  unfold cap
  omega

theorem relation_bound (hu : 1 < u) (hv : 1 < v) (h : q.Coprime p)
    (e : u^q = v^p) : p < cap u ∧ q < cap v := by
  have d := congrArg (fun r : ℚ => r.num.natAbs) e
  simp only [Rat.num_pow,Int.natAbs_pow] at d
  obtain ⟨c,x,y⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow h d
  have t : 2 ≤ c := by
    by_contra! w
    have f := Nat.pow_le_pow_left (show c ≤ 1 by omega) p
    rw [one_pow,← x] at f
    exact (num_bound hu).1.not_ge f
  constructor
  · refine lt_of_lt_of_le ?_ (num_bound hu).2
    rw [x]
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left t _)
  refine lt_of_lt_of_le ?_ (num_bound hv).2
  rw [y]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left t _)

def related (u v : ℚ) := ∃ p < cap u, ∃ q < cap v, 0 < p ∧ 0 < q ∧ u^q = v^p

theorem related_iff (hu : 1 < u) (hv : 1 < v) :
    related u v ↔ ¬ Irrational (log u / log v) := by
  constructor
  · rintro ⟨p,_,q,_,_,hq,w⟩
    exact Mech.negative_irr hq ((log_power hu hv).mpr w)
  intro w
  obtain ⟨z,hz⟩ := not_not.mp w
  have t : 0 < (z:ℝ) := by
    rw [hz]
    exact div_pos (Real.log_pos (by exact_mod_cast hu)) (Real.log_pos (by exact_mod_cast hv))
  have a := Rat.num_pos.mpr (Rat.cast_pos.mp t)
  have e : (z.den:ℝ) * (log u / log v) = z.num.natAbs := by
    rw [← hz,Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr z.den_pos.ne'),
      ← Int.cast_natCast z.num.natAbs, Int.natAbs_of_nonneg a.le]
  have f := (log_power hu hv).mp e
  obtain ⟨i,j⟩ := relation_bound hu hv z.reduced.symm f
  exact ⟨_,i,_,j,Int.natAbs_pos.mpr a.ne',z.den_pos,f⟩

@[fun_prop] theorem crelated {f g : X → ℚ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun x => related (f x) (g x) := by
  apply ex_lt (ccap.comp hf)
  apply ex_lt ((ccap.comp hg).comp fst)
  fun_prop


end LogTest
end FeedbackProof
end
