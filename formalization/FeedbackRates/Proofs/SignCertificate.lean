module

public import FeedbackRates.Proofs.RationalPolys

/-!
# Sign-change certificates for isolated roots, including roots of even multiplicity

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace RootCut
open Eff Computable Polynomial
variable {p q r : ℚ[X]} {a b : ℚ} {x : ℝ}

theorem simple_factor (p : ℚ[X]) (h : p.Separable) (z : aeval x p = 0) :
    ∃ t : ℝ[X], t.eval x ≠ 0 ∧ ∀ y : ℝ, aeval y p = (y-x)*t.eval y := by
  let g := p.map (algebraMap ℚ ℝ)
  have s : g.Separable := h.map
  have e (y : ℝ) : aeval y p = eval y g := by rw [aeval_def,← eval_map]
  rw [e] at z
  have nz := s.eval₂_derivative_ne_zero (RingHom.id ℝ) (show g.eval₂ (RingHom.id ℝ) x = 0 from z)
  change eval x (derivative g) ≠ 0 at nz
  obtain ⟨t,c⟩ := (dvd_iff_isRoot.mpr (show IsRoot g x from z))
  refine ⟨t,?_,fun y => ?_⟩
  · simpa [c,derivative_mul] using nz
  rw [e,c,eval_mul,eval_sub,eval_X,eval_C]

theorem sign_change (h : p.Separable) (z : aeval x p = 0)
    (l : (a:ℝ) < x) (u : x < (b:ℝ)) :
    ∃ c d : ℚ, a < c ∧ c < d ∧ d < b ∧ p.eval c * p.eval d < 0 := by
  obtain ⟨t,f,r⟩ := simple_factor p h z
  have v : ∀ᶠ y in 𝓝 x, 0 < t.eval y * t.eval x :=
    (t.continuous.continuousAt.mul continuousAt_const).eventually_const_lt
      (by simpa only [sq,Pi.mul_apply] using sq_pos_of_ne_zero f)
  obtain ⟨i,j,⟨hi,hj⟩,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp v
  obtain ⟨c,hc,cl⟩ := exists_rat_btwn (max_lt l hi)
  obtain ⟨d,dl,hd⟩ := exists_rat_btwn (lt_min u hj)
  obtain ⟨ac,ic⟩ := max_lt_iff.mp hc
  obtain ⟨db,dj⟩ := lt_min_iff.mp hd
  have g : 0 < t.eval (c:ℝ) * t.eval x := w ⟨ic,cl.trans hj⟩
  have k : 0 < t.eval (d:ℝ) * t.eval x := w ⟨hi.trans dl,dj⟩
  have b' : 0 < t.eval (c:ℝ) * t.eval (d:ℝ) := by
    apply pos_of_mul_pos_left _ (sq_nonneg (t.eval x))
    convert mul_pos g k using 1
    ring
  refine ⟨c,d,Rat.cast_lt.mp ac,Rat.cast_lt.mp (cl.trans dl),Rat.cast_lt.mp db,?_⟩
  suffices aeval (c:ℝ) p * aeval (d:ℝ) p < 0 by
    rw [rat_point,rat_point] at this
    exact_mod_cast this
  rw [r,r,mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr cl) (sub_pos.mpr dl)) b'

def cert (l : List ℕ) (a b : ℚ) (w : List ℕ × List ℕ × ℚ × ℚ) :=
  let c := w.2.2.1
  let d := w.2.2.2
  poly l = poly w.1 * poly w.2.1 ∧
    a < c ∧ c < d ∧ d < b ∧ (poly w.1).eval c * (poly w.1).eval d < 0

theorem cert_iff (l : List ℕ) (ne : poly l ≠ 0) (a b : ℚ) :
    (∃ w, cert l a b w) ↔ ∃ y ∈ Ioo (a:ℝ) (b:ℝ), aeval y (poly l) = 0 := by
  constructor
  · rintro ⟨⟨s,t,c,d⟩,e,u,v,h,z⟩
    have cross : aeval (c:ℝ) (poly s) * aeval (d:ℝ) (poly s) < 0 := by
      rw [rat_point,rat_point]
      exact_mod_cast z
    have mid : ∃ y ∈ Icc (c:ℝ) (d:ℝ), aeval y (poly s) = 0 := by
      have cd : (c:ℝ) ≤ d := (Rat.cast_lt.mpr v).le
      have k := ((poly s).continuous_aeval (A := ℝ)).continuousOn (s := Icc (c:ℝ) d)
      rcases mul_neg_iff.mp cross with ⟨r,l⟩|⟨r,l⟩
      · exact intermediate_value_Icc' cd k ⟨l.le,r.le⟩
      exact intermediate_value_Icc cd k ⟨r.le,l.le⟩
    obtain ⟨y,⟨r,f⟩,j⟩ := mid
    refine ⟨y,⟨(Rat.cast_lt.mpr u).trans_le r,f.trans_lt (Rat.cast_lt.mpr h)⟩,?_⟩
    change poly l = poly s * poly t at e
    rw [e,map_mul,j,zero_mul]
  rintro ⟨y,⟨r,f⟩,z⟩
  have alg : IsAlgebraic ℚ y := ⟨_,ne,z⟩
  have sep := (minpoly.irreducible alg.isIntegral).separable
  obtain ⟨t,h⟩ := minpoly.dvd ℚ y z
  obtain ⟨c,d,w⟩ := sign_change sep (minpoly.aeval _ _) r f
  obtain ⟨u,e⟩ := represent (minpoly ℚ y)
  obtain ⟨v,k⟩ := represent t
  exact ⟨(u,v,c,d),by simpa only [cert,e,k] using And.intro h w⟩

end RootCut
end FeedbackProof
end
