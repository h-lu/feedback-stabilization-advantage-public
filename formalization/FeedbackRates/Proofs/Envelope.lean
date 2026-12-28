module

public import FeedbackRates.Proofs.SplitWeights
public import FeedbackRates.Proofs.BalanceInterval
public import FeedbackRates.Proofs.Threshold

/-!
# Supporting envelope on the whole weight simplex

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Split
open Real (exp log)
open Block Plane
variable {A B : Family 2 2} {r : Fin 2 → Vec k} {a b s t u l h v : ℝ}
  {θ η : Weight k} {q : Bool}

def line (A : Family 2 2) (r : Fin 2 → Vec k) (θ : Weight k) (i : Fin 2) :=
  θ.1 * costs A i + scalarCost r θ i

def tilt (A : Family 2 2) (r : Fin 2 → Vec k) (θ : Weight k) (i : Fin 2) :=
  scalarCost r θ i / θ.1 + costs A i

theorem line_scale (b : 0 < θ.1) (A : Family 2 2) (r : Fin 2 → Vec k) (i) :
    line A r θ i = θ.1 * tilt A r θ i := by
  rw [tilt,line,mul_add,mul_div_cancel₀ _ b.ne',add_comm]

theorem envelope_scale (b' : 0 < θ.1) (A : Family 2 2) (r : Fin 2 → Vec k) (a b : ℝ) :
    envelope A r a b θ = θ.1 * min (avg (tilt A r θ) a) (avg (tilt A r θ) b) := by
  change min (avg (line A r θ) a) (avg (line A r θ) b) = _
  rw [mul_min_of_nonneg _ _ b'.le]
  congr 1 <;> simp only [avg,line_scale b'] <;> ring

theorem mixed_line (A : Family 2 2) (r : Fin 2 → Vec k) (θ η : Weight k) (s : ℝ) (i) :
    line A r (mix s θ η) i = s*line A r θ i + (1-s)*line A r η i := by
  simp only [line,scalar_mix]
  simp only [mix]
  ring

theorem mixed_avg (A : Family 2 2) (r : Fin 2 → Vec k) (θ η : Weight k) (s u : ℝ) :
    avg (line A r (mix s θ η)) u =
      s * avg (line A r θ) u + (1-s)*avg (line A r η) u := by
  simp only [avg,mixed_line]
  ring

theorem concave_env (i : s ∈ Icc (0:ℝ) 1) :
    s*envelope A r a b θ + (1-s)*envelope A r a b η ≤ envelope A r a b (mix s θ η) := by
  change _ ≤ min (avg (line A r (mix s θ η)) a) (avg (line A r (mix s θ η)) b)
  rw [mixed_avg,mixed_avg]
  exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) i.1)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr i.2)))
    (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) i.1)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr i.2)))

theorem score_tilt (b : 0 < θ.1) (q : Bool) (A : Family 2 2) (r : Fin 2 → Vec k) :
    score q A r θ = θ.1 * log (radius q (scale (normal A) (tilt A r θ))) := by
  rw [score,ite_eq_left b,remove]
  rfl

theorem gap_tilt (p : regular A) (b : 0 < θ.1) :
    score true A r θ < score false A r θ ↔
    F (scale (normal A) (tilt A r θ)) < L (scale (normal A) (tilt A r θ)) := by
  rw [score_lt p b,remove]
  rfl

theorem envelope_leader (p : regular A) (e : endpoints (normal A) a b)
    (h : θ ∈ simplex k) : score false A r θ ≤ envelope A r a b θ := by
  rcases h.1.eq_or_lt with z|u
  · obtain ⟨p,l,q,_⟩ := e
    have lb (t : ℝ) (pt : 0 ≤ t) (lt : t ≤ 1) :
        sInf (Set.range (scalarCost r θ)) ≤ avg (scalarCost r θ) t := by
      have b (j : Fin 2) : sInf (Set.range (scalarCost r θ)) ≤ scalarCost r θ j :=
        csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self _)
      unfold avg
      linarith [mul_le_mul_of_nonneg_left (b 0) (sub_nonneg.mpr lt),
        mul_le_mul_of_nonneg_left (b 1) pt]
    simp only [score,envelope,← z,lt_self_iff_false,ite_false,zero_mul,zero_add]
    exact le_min (lb a p (l.trans q)) (lb b (p.trans l) q)
  have g := normal_unit p
  have r' := L_le_H g (tilt A r θ)
  rw [Balance.formula g e] at r'
  rw [envelope_scale u,score_tilt u]
  exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp r') u.le

theorem contact (p : regular A) (e : endpoints (normal A) a b)
    (lt : score true A r θ < score false A r θ) :
    score false A r θ = envelope A r a b θ := by
  have u := positive_main lt
  have g := normal_unit p
  have z := strict_H g ((gap_tilt p u).mp lt)
  rw [Balance.formula g e,EReal.coe_eq_coe_iff] at z
  rw [envelope_scale u,score_tilt u,z]
  rfl

theorem envelope_continuous (A : Family 2 2) (r : Fin 2 → Vec k) (a b : ℝ) :
    Continuous (envelope A r a b) := by
  unfold envelope avg scalarCost
  fun_prop

theorem vertex_mem (k : ℕ) : vertex k ∈ simplex k := by simp [vertex,simplex]

theorem maxima [NeZero k] (A : Family 2 2) (r : Fin 2 → Vec k) (a b : ℝ) :
    ∃ u v, IsGreatest (envelope A r a b '' simplex k) u ∧
      IsGreatest (envelope A r a b '' face k) v := by
  have h := simplex_compact k
  have f : IsCompact (face k) := h.inter_right (isClosed_eq continuous_fst continuous_const)
  have c := envelope_continuous A r a b
  have n : (face k).Nonempty := by
    refine ⟨(0,axis 0),?_,rfl⟩
    simp [simplex,axis,Pi.single_apply]
    intro j
    split <;> simp
  obtain ⟨u,s⟩ := (h.image c).exists_isGreatest ((show (simplex k).Nonempty from
    ⟨_,vertex_mem k⟩).image _)
  obtain ⟨v,t⟩ := (f.image c).exists_isGreatest (n.image _)
  exact ⟨u,v,s,t⟩

end Split
end FeedbackProof
end
