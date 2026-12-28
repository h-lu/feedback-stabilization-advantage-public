module

public import FeedbackRates.Proofs.ConeDenominator
public import FeedbackRates.Proofs.ConePade

/-!
# Rational evaluations force the slopes of all neighboring limits into a finite set

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {s : ℕ → Datum} {a v b c H : ℝ} {P : Pattern D} {F : Poly}

variable {L : ℕ}

theorem Track.vanish (h : Track s a v b c) (u : Irrational a)
    (f : ∀ᶠ n in atTop, (s n).Funded H)
    (k : 5*H < b*L) (l : 0 < L) (d : 0 < D)
    (g : small P) (t : low (expand P (sectionP a (L*D))) (L*D)) :
    ∀ᶠ n in atTop, (s n).atP P = 0 := by
  have m := (h.small_output t u (Nat.mul_pos l d)).lim.abs.const_mul (scale P : ℝ)
  rw [abs_zero,mul_zero] at m
  filter_upwards [f,h.grow.eventually (eventually_ge_atTop 0),
    m.eventually (gt_mem_nhds zero_lt_one)] with n p q y
  by_contra e
  have r := (p.atP g).bound e
  have z : (0:ℝ) < scale P := by exact_mod_cast scale_pos P
  rw [Real.exp_add,Real.exp_log z,mul_assoc] at r
  change (scale P:ℝ) * |exp ((s n).q * (b * ↑(L*D))) * (s n).atP P| < 1 at y
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at y
  apply (not_le.mpr y) (r.trans _)
  apply mul_le_mul_of_nonneg_left _ z.le
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  push_cast
  change 0 ≤ (s n).q at q
  rw [show (D:ℝ) * (5 * ((s n).q * H)) = (s n).q * ((5*H)*D) by ring,
    ← mul_assoc b]
  gcongr

def Attained (b c H : ℝ) (z : ℝ × ℝ) (s : ℕ → Datum) :=
  Track s z.1 z.2 b c ∧ Irrational z.1 ∧ Irrational z.2 ∧ ∀ᶠ n in atTop, (s n).Funded H

theorem local_exclusion (p : 0 < b) (ca : 0 < a) (cv : 0 < v)
    (u : Irrational a) (j : Irrational v) (c H : ℝ) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 (a,v),
      ∀ s, Attained b c H z s → z.1 ∈ S ∧ ¬ (∀ᶠ n in atTop, (s n).slope = z.1) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max (5*H/b) 0)
  rw [max_lt_iff,div_lt_iff₀ p,mul_comm (L:ℝ)] at hL
  let D := (L+1)^4
  let N := L*D
  obtain ⟨P,nz,sp,lo⟩ := auxiliary (D := D) (L := L) (Nat.lt_succ_self _)
    _ (section_excess a N)
  obtain ⟨i,w⟩ := eventually_initial ca u cv j nz
  obtain ⟨M,hm,pr⟩ := (w.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (max (c * wt 1 v i / b) 0)))).exists
  rw [max_lt_iff,div_lt_iff₀ p,mul_comm (M:ℝ)] at pr
  let C := (expand P (sectionP a M)).coeff i
  refine ⟨{x | ¬ regular C x}, generic u (Finsupp.mem_support_iff.mp hm.mem),?_⟩
  have x : Tendsto Prod.fst (𝓝 (a,v)) (𝓝 a) := continuous_fst.tendsto _
  have y : Tendsto Prod.snd (𝓝 (a,v)) (𝓝 v) := continuous_snd.tendsto _
  have f : Continuous (fun x => c * wt 1 x i) := by simp only [wt_formula]; fun_prop
  filter_upwards [x.eventually (stable_section u N),x.eventually (stable_section u M),
    y.eventually (stable_initial hm),
    y.eventually ((f.tendsto _).eventually (gt_mem_nhds pr.1))] with z g t r l
  rintro s ⟨h,jz,_,k⟩
  have e : low (expand P (sectionP z.1 N)) N := by rw [g]; exact lo
  have van := h.vanish jz k hL.1 (by exact_mod_cast hL.2) (by unfold D; positivity) sp e
  have f : Initial (wt 1 z.2) (expand P (sectionP z.1 M)) i := by rw [t]; exact r
  have no := fun o => h.no_relation jz (by exact_mod_cast pr.2) f l o van
  rw [t] at no
  exact ⟨fun e => no (Or.inl e),fun e => no (Or.inr e)⟩

end Cone
end FeedbackProof
end
