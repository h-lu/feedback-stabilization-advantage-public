module

public import FeedbackRates.Proofs.ExactEntries
public import FeedbackRates.Proofs.MetricForm

/-!
# Threshold decision with no numerical tests at equality

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Rot
variable {P Q G T : Mat 2} {x y : Vec 2} {B : Family 2 2} {t u : ℝ}

open Eff Computable
open Real (exp log)

variable {X : Type} [Primcodable X] {U V : X → Mat 2} {r : X → ℝ}

theorem entries_excess (g : Entries U) (h : Entries V) (a : Exact r) :
    Entries fun x => excess (U x) (V x) (r x) :=
  fun i j => (a.mul (g i j)).sub (((h.transpose.mul g).mul h) i j)

theorem cpd (h : Entries U) : ComputablePred fun x => PD (U x) :=
  Eff.and (Exact.zero.lt (h 0 0)) (Exact.zero.lt h.det)

theorem cpsd (h : Entries U) : ComputablePred fun x => PSD (U x) :=
  Eff.and (Exact.zero.le (h 0 0)) (Eff.and (Exact.zero.le (h 1 1)) (Exact.zero.le h.det))

def promise (z : Input) := invPair z ∧ traceTest (plane z 0) ∧ costs (plane z) 0 ≤ costs (plane z) 1

def Gz (z : Input) := ellipticMetric (plane z 0)

theorem know {z : Input} (h : promise z) : infiniteRotation (Gz z) (normal (plane z) 0) :=
  (recognize (plane_rational z) h.2.1.1).2 h.2.1

theorem approximation : approximable promise fun z => log (stretch (Gz z) (plane z)) := by
  have q := Exact.rat (snd (α := Input) (β := ℚ))
  have e := entries_excess (read_pair fst 0).metric (read_pair fst 1)
    (q.sq.mul (read_pair fst 1).det.abs)
  have b : Both promise (fun z => stretch (Gz z) (plane z)) := by
    constructor
    · exact (semi_of_comp (Eff.or (q.lt Exact.zero) (cpsd e).not)).iff fun _ h =>
        (stretch_lower (know h).1 h.1.2 _).symm
    exact (semi_of_comp (Eff.and (Exact.zero.lt q) (cpd e))).iff fun _ h =>
      (stretch_upper (know h).1 h.1.2 _).symm
  exact (b.logarithm fun z h => stretch_pos (know h).1 h.1.2).approx

theorem scale_difference (B : Family 2 2) :
    B = exp (costs B 0) • duo (normal B 0) (exp (costs B 1 - costs B 0) • normal B 1) := by
  ext1 i
  fin_cases i
  · change B 0 = exp (costs B 0) • normal B 0
    exact (congrFun (Plane.restore B) 0).symm
  change B 1 = exp (costs B 0) • exp (costs B 1 - costs B 0) • normal B 1
  rw [smul_smul,← Real.exp_add,add_sub_cancel]
  exact (congrFun (Plane.restore B) 1).symm

theorem price (h : regular B) (i) : exp (costs B i)^2 = |(B i).det| := by
  rw [costs,Real.exp_half,Real.exp_log (abs_pos.mpr (h i)),Real.sq_sqrt (abs_nonneg _)]

theorem comparison (h : regular B) (g : infiniteRotation G (normal B 0))
    (o : costs B 0 ≤ costs B 1) :
    F B < L B ↔ ¬PSD (excess G (B 1) (|(B 1).det| / |(B 0).det| * |(B 1).det|)) := by
  let u := costs B 1 - costs B 0
  let A := duo (normal B 0) (exp u • normal B 1)
  have a : F B = exp (costs B 0) * F A :=
    (congrArg F (scale_difference B)).trans (common_scale A (Real.exp_pos _)).1
  have b : L B = exp (costs B 0) * L A :=
    (congrArg L (scale_difference B)).trans (common_scale A (Real.exp_pos _)).2
  have c : F A < L A ↔ u < log (stretch G B) :=
    (prove_rotationThreshold _ _ (Plane.normal_unit h) g u (sub_nonneg.mpr o)).2
  rw [a,b,mul_lt_mul_iff_right₀ (Real.exp_pos _),c,Real.lt_log_iff_exp_lt (stretch_pos g.1 h),
    stretch_lower g.1 h,or_iff_right (Real.exp_pos _).not_gt]
  unfold u
  rw [Real.exp_sub,div_pow,price h,price h]

theorem decision : decides promise planeStrict := by
  have p := read_pair Computable.id 0
  have q := read_pair Computable.id 1
  have c := cpsd (entries_excess p.metric q ((q.det.abs.div p.det.abs).mul q.det.abs))
  apply semi_both
  · exact (semi_of_comp c.not).iff fun x h => (comparison h.1.2 (know h) h.2.2).symm
  exact (semi_of_comp c).iff fun x h => by
    unfold planeStrict
    rw [comparison h.1.2 (know h) h.2.2,not_not]; rfl

end Rot

theorem prove_rotationAlgorithm :
  (∀ A : Family 2 2, rational A → regular A → 0 < (A 0).det →
    (traceTest (A 0) ↔ ∃ G, infiniteRotation G (normal A 0)) ∧
    (traceTest (A 0) → infiniteRotation (ellipticMetric (A 0)) (normal A 0))) ∧
  let D := fun z => invPair z ∧ traceTest (plane z 0) ∧ costs (plane z) 0 ≤ costs (plane z) 1
  decides D planeStrict ∧ approximable D
    (fun z => Real.log (op (metricNorm (ellipticMetric (plane z 0))) (normal (plane z) 1))) := by
  exact ⟨fun _ q _ p => Rot.recognize q p,Rot.decision,Rot.approximation⟩

end FeedbackProof
end
