module

public import FeedbackRates.Proofs.CanonicalChart

/-!
# Passing the non-strict side constraint to all good real frequencies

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
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

open Couple Pivot
variable {T : Family 2 3} {X Y w R : Word 2} {L' V : Vec 3}

theorem safe_unit (h : seriesData a b r s) (c d' u v : ℝ) :
    safe (chart a b r s c d' u v) ↔ 1 ≤ F (canonical a b r s c d' u v) := by
  obtain ⟨e,g⟩ := canonical_rate h c d' u v
  have w := safe_iff e
  rw [norm_canonical,g] at w
  exact w.symm.trans ⟨fun l => l.ge,fun l => ((F_le_L _).trans_eq g).antisymm l⟩

theorem chart_lim {B V : ℕ → ℝ} (l : Tendsto B atTop (𝓝 b)) (t : Tendsto V atTop (𝓝 v))
    (a r s c d' u : ℝ) (i : Fin 2) :
    Tendsto (fun n => chart a (B n) r s c d' u (V n) i) atTop (𝓝 (chart a b r s c d' u v i)) := by
  apply entry_lim.mpr
  intro j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact l | exact t | exact tendsto_const_nhds

theorem safe_lim {B V : ℕ → ℝ} (h : seriesData a b r s) (l : Tendsto B atTop (𝓝 b))
    (t : Tendsto V atTop (𝓝 v))
    (m : ∀ᶠ n in atTop, safe (chart a (B n) r s c d' u (V n))) :
    safe (chart a b r s c d' u v) := by
  obtain ⟨N,f⟩ := eventually_atTop.mp (m.and (near h l))
  rw [safe_unit h]
  apply F_closed (A := fun n => canonical a (B (n+N)) r s c d' u (V (n+N)))
  · intro i
    obtain ⟨k,e⟩ := f (i+N) (Nat.le_add_left _ _)
    exact (safe_unit e _ _ _ _).mp k
  intro i
  apply (tendsto_add_atTop_iff_nat N (f := fun n => canonical a (B n) r s c d' u (V n) i)).mpr
  have w := chart_lim l t a r s c d' u i
  have p := (chart_pos h c d' u v).2.2 i 0
  exact ((((entry_lim.mp w 0 0).log p.ne').neg.div_const 2).rexp).smul w

def perturb (a b r s u v σ B : ℝ) := v + σ * |σ * (u*(star a B r s - star a b r s))|

theorem perturb_ok (h : seriesData a b r s) {B σ : ℝ} (k : seriesData a B r s) (e : |σ| = 1)
    (t : ∀ x ∈ interval a b r s, 0 ≤ σ*(v + u*x)) :
    ∀ x ∈ interval a B r s, 0 ≤ σ*(perturb a b r s u v σ B + u*x) := by
  have f : σ*σ=1 := by rw [← sq,← sq_abs,e,one_pow]
  obtain ⟨d,m⟩ := (weak h v u σ).mp t
  apply (weak k _ _ _).mpr
  let X := σ * (u*(star a B r s-star a b r s))
  have w : σ * perturb a b r s u v σ B = σ*v + |X| := by
    rw [perturb,mul_add,← mul_assoc σ σ,f,one_mul]
  constructor
  · rw [mul_add,w]
    have z := neg_le_abs X
    unfold X at *
    linarith
  unfold far at *
  split_ifs at * with g
  · rw [mul_add,w]
    linarith [abs_nonneg X]
  exact m

theorem real_control (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    (g : ¬ chartGain a b r s c d' u v) : safe (chart a b r s c d' u v) := by
  obtain ⟨P,Q,B,t⟩ := approx h
  change ¬ bothSigns ((fun x => v+u*amp r c d'*x) '' interval a b r s) at g
  obtain ⟨σ,k,d⟩ := (not_both _).mp g
  rw [Set.forall_mem_image] at d
  let U := u*amp r c d'
  have l : Tendsto (fun n => perturb a b r s U v σ (B n)) atTop (𝓝 v) := by
    have w := (star_lim h t.nb).sub_const (star a b r s)
    simpa only [perturb,sub_self,mul_zero,abs_zero,add_zero] using
      (((w.const_mul U).const_mul σ).abs.const_mul σ).const_add v
  apply safe_lim h t.nb l
  filter_upwards [t.agree] with n e
  obtain ⟨_,w,_,h',z⟩ := e
  apply control_rat h' m (negative_irr w z)
  unfold chartGain
  rw [not_both]
  refine ⟨σ,k,?_⟩
  rw [Set.forall_mem_image]
  exact perturb_ok h h' k d

theorem mechanical (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0) :
    ¬safe (chart a b r s c d' u v) ↔ chartGain a b r s c d' u v := by
  refine ⟨fun e => by_contra fun g => e (real_control h m g),?_⟩
  rintro e ⟨l,w,σ,k⟩
  exact k.excludes h m e

end Mech
end FeedbackProof
end
