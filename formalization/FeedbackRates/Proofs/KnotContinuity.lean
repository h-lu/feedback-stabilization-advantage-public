module

public import FeedbackRates.Proofs.KnotSeries

/-!
# Continuity at both sides of every interpolation knot

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}

variable {α : Type*} {f : Filter α} {B : α → ℝ} (h : seriesData a b r s)
include h

theorem nu_lim (e : Tendsto B f (𝓝 b)) : Tendsto (fun i => nu a (B i)) f (𝓝 (nu a b)) :=
  ((tendsto_const_nhds.div e h.pb.ne').log (one_div_pos.mpr h.pb).ne').div_const _

theorem rate_lim (e : Tendsto B f (𝓝 b)) :
    Tendsto (fun i => s*r^nu a (B i)) f (𝓝 (s*r^nu a b)) := by
  simp only [Real.rpow_def_of_pos h.pr]
  exact ((nu_lim h e).const_mul (log r)).rexp.const_mul _

theorem near (e : Tendsto B f (𝓝 b)) : ∀ᶠ i in f, seriesData a (B i) r s := by
  filter_upwards [e.eventually (lt_mem_nhds h.pb),e.eventually (gt_mem_nhds h.b1),
    (rate_lim h e).eventually (gt_mem_nhds h.decay)] with i p q v
  exact ⟨h.a1,p,q,h.pr,h.ps,h.ra,v⟩

theorem interpolate_lim (e : Tendsto B f (𝓝 b)) (j : ℕ) :
    Tendsto (fun i => atKnot a (B i) r s j) f (𝓝 (atKnot a b r s j)) := by
  let n := ⌊(j:ℝ)*nu a b⌋₊
  have l := (e.pow j).inv₀ (pow_pos h.pb j).ne'
  have lt : (b ^ j)⁻¹ < a ^ (n+1) := (h.window j).2
  intro U u
  have g : ∀ᶠ i in f, ∀ m ∈ Iic n, (B i ^ j)⁻¹ < a ^ (m+1) →
      piece a r s m ((B i ^ j)⁻¹) ∈ U := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro m hm
    have l' : Tendsto (fun i => piece a r s m ((B i ^ j)⁻¹)) f
        (𝓝 (piece a r s m ((b ^ j)⁻¹))) :=
      ((l.sub_const _).const_mul _).const_add _
    have ma : m ≤ n := hm
    rcases ma.eq_or_lt with rfl|mm
    · rw [← at_piece h] at l'
      exact (l'.eventually u).mono fun _ a _ => a
    have wa : a^(m+1) ≤ (b^j)⁻¹ :=
      (pow_le_pow_right₀ h.a1.le mm).trans (h.window j).1
    rcases wa.eq_or_lt with eq|lw
    · have t : m+1 = n := by
        have ng := (h.window j).1
        rw [← eq] at ng
        exact (Nat.le_of_lt_succ (Nat.lt_succ_of_le mm)).antisymm
          (le_of_not_gt fun k => ng.not_gt (pow_lt_pow_right₀ h.a1 k))
      have k : piece a r s m ((b ^ j)⁻¹) = atKnot a b r s j := by
        unfold n at t
        rw [at_piece h,← eq,right h,← t,left]
      rw [k] at l'
      exact (l'.eventually u).mono fun _ a _ => a
    filter_upwards [l.eventually (lt_mem_nhds lw)] with i hi
    exact fun y => (hi.not_ge y.le).elim
  change ∀ᶠ i in f, atKnot a (B i) r s j ∈ U
  filter_upwards [near h e,l.eventually (gt_mem_nhds lt),g] with i k p t
  have w := k.window j
  rw [at_piece k]
  apply t _ _ w.2
  exact Nat.le_of_lt_succ (lt_of_not_ge fun t => p.not_ge
    ((pow_le_pow_right₀ h.a1.le t).trans w.1))

theorem star_lim (e : Tendsto B f (𝓝 b)) :
    Tendsto (fun i => star a (B i) r s) f (𝓝 (star a b r s)) := by
  obtain ⟨R,r₀,r₁⟩ := exists_between h.decay
  have cl : Tendsto (fun i => cost a (B i) r s) f (𝓝 (cost a b r s)) :=
    (((nu_lim h e).const_add _).add_const _).div_const _
  apply tendsto_tsum_of_dominated_convergence
    (major_sum (C := cost a b r s+1) (h.prod_pos.trans r₀) r₁).summable
    (fun j => (interpolate_lim h e (j+1)).const_mul _)
  filter_upwards [near h e,(rate_lim h e).eventually (gt_mem_nhds r₀),
    cl.eventually (gt_mem_nhds (lt_add_one (cost a b r s)))] with i k r' m j
  obtain ⟨l,u⟩ := bounds k j
  unfold summand at l
  rw [Real.norm_eq_abs,abs_of_nonneg l]
  apply u.trans
  have := cost_pos k
  have := k.prod_pos
  have := cost_pos h
  unfold major
  gcongr

end Mech
end FeedbackProof
end
