module

public import FeedbackRates.Proofs.KnotMargin

/-!
# A positive three-dimensional pair detecting the logarithmic comparison

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogGate
open Real (log)
open Mech
variable {a b r s x y u v t : ℝ}

open Three

def threshold {𝕜 : Type} [Field 𝕜] (a b r s : 𝕜) :=
  1 / (1-s) + margin a b r / 2

theorem interval_signs (h : seriesData a b r s) (p : 1 < r) (q : r < a) :
    chartGain a b r s 0 1 1 (-threshold a b r s) := by
  have u := h.small p.le
  rw [Mech.chart_iff h]
  simp only [Mech.amp,Mech.far,Mech.finite,ite_eq_right p.ne',one_mul,
    ite_eq_left (And.intro q u),knot,pow_zero,mul_one,← one_div]
  have t := (size h p).1
  unfold threshold
  exact mul_neg_of_pos_of_neg (by linarith [margin_bound h p]) (by linarith)

def pair (a b r s t : ℝ) : Family 2 3 :=
  duo !![a,0,0; 0,r,0; 0,0,1] !![1,b⁻¹,-t*b⁻¹; 0,s*b⁻¹,b⁻¹; 0,0,b⁻¹]

theorem ordered (ha : 1 < a) (h : 0 < b) (hb : b < 1) (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    Ordered (pair a b r s t) := by
  have h' : upper (pair a b r s t) := by
    intro i j k e
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | norm_num at e
  have p (i j) : 0 < pair a b r s t i j j := by
    fin_cases i <;> fin_cases j <;> norm_num [pair,duo] <;> positivity
  refine ⟨⟨h',Tri.regular_diag h' (fun i j => (p i j).ne'),p⟩,?_⟩
  have v := (one_lt_inv₀ h).mpr hb
  simpa [crossing,exterior,pair,duo,abs_of_pos (zero_lt_one.trans ha),
    abs_of_pos h,max_lt_iff] using And.intro ha v

theorem in_chart (h : seriesData a b r s) (p : 1 < r) (t : ℝ) :
    inChart (pair a b r s t) a b r s 0 1 1 (-t) := by
  refine ⟨h,by simp [p.ne'],1,by simp,?_,?_⟩
  · intro i j e
    exact Matrix.one_apply_ne e.ne'
  intro i
  rw [Matrix.one_mul,Matrix.mul_one]
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pair,chart,duo,h.pb.ne',mul_comm]

theorem gain_test (ha : 1 < a) (h : 0 < b) (hb : b < 1) (p : 1 < r) (q : r < a)
    (hs : 0 < s) :
    let A := pair a b r s (threshold a b r s)
    F A < L A ↔ s*r^nu a b < 1 := by
  intro A
  have z : Ordered A := ordered ha h hb (zero_lt_one.trans p) hs _
  have k : low A ↔ s*r^nu a b < 1 := by
    simp [low,mid₀,mid₁,Three.top,Three.bot,A,pair,duo,h.ne']
  constructor
  · exact fun g => k.mp (z.criterion.mpr (ends z.pos g))
  intro d
  have u : seriesData a b r s := ⟨ha,h,hb,zero_lt_one.trans p,hs,q.ne,d⟩
  exact (Three.gain_iff z.pos (z.criterion.mp (k.mpr d)) (in_chart u p _)).mpr
    (interval_signs u p q)

theorem ratio_test (hx : 1 < x) (hy : 1 < y) (hu : 1 < u) (hv : 1 < v) :
    (1/v)*u^nu (x*u) (1/(y*v)) < 1 ↔ log u / log x < log v / log y := by
  have px := zero_lt_one.trans hx
  have py := zero_lt_one.trans hy
  have pu := zero_lt_one.trans hu
  have pv := zero_lt_one.trans hv
  have p := Real.log_pos (one_lt_mul_of_lt_of_le hx hu.le)
  rw [middle_lt pu (one_div_pos.mpr pv),nu,one_div_one_div,one_div,Real.log_inv,
    div_mul_eq_mul_div,← sub_eq_add_neg,sub_lt_zero,div_lt_iff₀ p,
    Real.log_mul px.ne' pu.ne',Real.log_mul py.ne' pv.ne',
    div_lt_div_iff₀ (Real.log_pos hx) (Real.log_pos hy)]
  constructor <;> intro k <;> linarith

end LogGate
end FeedbackProof
end
