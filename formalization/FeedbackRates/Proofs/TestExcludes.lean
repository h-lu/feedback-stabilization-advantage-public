module

public import FeedbackRates.Proofs.IntervalTest

/-!
# A one-sided pairing controls both mechanical endpoints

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

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

variable {P Q : ℕ → ℕ} {B : ℕ → ℝ}

theorem sign_at_infty {x y : ℝ} {U V X : ℕ → ℝ}
    (p : Tendsto U atTop (𝓝 x)) (q : Tendsto V atTop (𝓝 y)) (r : Tendsto X atTop atTop)
    (h : ∀ᶠ n in atTop, 0 ≤ V n + U n * X n) : 0 ≤ x := by
  have z : Tendsto (fun i => V i / X i + U i) atTop (𝓝 x) := by
    simpa only [zero_add] using (q.div_atTop r).add p
  apply ge_of_tendsto z
  filter_upwards [h,r.eventually (eventually_gt_atTop 0)] with i e t
  simpa only [add_div,mul_div_cancel_right₀ _ t.ne'] using div_nonneg e t.le


theorem end_control (t : Approx a b r s P Q B) {U V : ℕ → ℝ}
    (l : Tendsto U atTop (𝓝 (x*u))) (m : Tendsto V atTop (𝓝 (x*v)))
    (h : ∀ᶠ n in atTop, 0 ≤ V n + U n *
      value a (B n) r s (P n) (Q n) (singleRun (P n) (Q n))) :
    0 ≤ x * far a r s v u := by
  by_cases e : r < a ∧ s < 1
  · rw [far,ite_eq_left e,mul_add,← mul_assoc x u]
    exact ge_of_tendsto (m.add (l.mul (t.run_lim e.1 e.2))) h
  rw [far,ite_eq_right e]
  apply sign_at_infty l m _ h
  exact t.diverge (by have := t.ok.ra; grind)

theorem Test.excludes (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    {l w : Vec 3} {σ : ℝ} (t : Test (chart a b r s c d' u v) l w σ) :
    ¬ chartGain a b r s c d' u v := by
  obtain ⟨C,D,e⟩ := control h m t
  obtain ⟨P,Q,B,j⟩ := approx h
  have d := coef_lim j.unit (σ*(u*amp r c d')) D
  have f := coef_lim j.unit (σ*v) C
  change ¬ bothSigns ((fun x => v + u*amp r c d' * x) '' interval a b r s)
  rw [not_both]
  refine ⟨σ,t.unit,?_⟩
  rw [Set.forall_mem_image,weak h]
  constructor
  · rw [mul_add,← mul_assoc σ (u*amp r c d')]
    apply ge_of_tendsto (f.add (d.mul (star_lim h j.nb)))
    filter_upwards [j.agree] with i y
    obtain ⟨_,q',le,a',k⟩ := y
    rw [← even_value a' k q']
    exact e le (even_spin a' k q')
  apply end_control j d f
  filter_upwards [j.agree,j.ep] with i y k
  exact e y.2.2.1 k

theorem both_pairings (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    {l w : Vec 3} (l0 : l 0 = 1) (w2 : w 2 = 1) (g : chartGain a b r s c d' u v) :
    bothSigns (Set.range fun P => dotProduct l ((prod (chart a b r s c d' u v) P).mulVec w)) := by
  by_contra k
  obtain ⟨σ,t,e⟩ := (not_both _).mp k
  exact Test.excludes h m (l := l) (w := w) (σ := σ)
    ⟨l0,w2,t,fun P => e _ ⟨P,rfl⟩⟩ g

end Mech
end FeedbackProof
end
