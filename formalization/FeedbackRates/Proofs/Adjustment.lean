module

public import FeedbackRates.Proofs.Dilation

/-!
# Steering by two symbols and prescribed dilation with bounded overhead

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K N n : ℕ} {ε t z : ℝ}

def lo (hm : 2 ≤ m) : Fin m := ⟨0,by omega⟩
def hi (hm : 2 ≤ m) : Fin m := ⟨1,hm⟩

def twoLetters (w : Word m) : Prop := ∀ i ∈ w, i.val < 2

theorem two_append {w v : Word m} (hw : twoLetters w) (hv : twoLetters v) :
    twoLetters (w ++ v) := fun i e => (List.mem_append.mp e).elim (hw i) (hv i)

theorem two_low (hm : 2 ≤ m) (n : ℕ) : twoLetters (List.replicate n (lo hm)) := by
  intro i h
  rw [(List.mem_replicate.mp h).2]
  exact Nat.zero_lt_succ _

theorem two_high (hm : 2 ≤ m) (n : ℕ) : twoLetters (List.replicate n (hi hm)) := by
  intro i h
  rw [(List.mem_replicate.mp h).2]
  exact Nat.lt_succ_self _

@[simp] theorem act_low (hm : 2 ≤ m) (K : ℕ) (t : ℝ) (w : Word m) :
    act K (lo hm :: w) t = act K w (-((m:ℝ)/K)*t) := by
  simp [lo,slope,neg_div]

@[simp] theorem act_high (hm : 2 ≤ m) (K : ℕ) (t : ℝ) (w : Word m) :
    act K (hi hm :: w) t = act K w ((m:ℝ)*K*t+1) := by
  simp [hi,slope]

theorem act_low_pow (hm : 2 ≤ m) (K n : ℕ) (t : ℝ) :
    act K (List.replicate n (lo hm)) t = (-((m:ℝ)/K))^n*t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,act_low,ih,pow_succ,mul_assoc]

theorem act_high_pow (hm : 2 ≤ m) (hk : admissibleK m K) (n : ℕ) (t : ℝ) :
    let a := (m:ℝ)*K
    act K (List.replicate n (hi hm)) t = a^n*t + (a^n-1)/(a-1) := by
  have p := sub_pos.mpr (affine_params hm hk).2.2.1
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    dsimp only
    rw [List.replicate_succ,act_high,ih,pow_succ]
    field_simp
    ring

def adjustWord (hm : 2 ≤ m) (u v : ℕ) :=
  List.replicate u (hi hm) ++ List.replicate (2*v) (lo hm)

theorem act_adjust (hm : 2 ≤ m) (hk : admissibleK m K) (u v : ℕ) (t : ℝ) :
    let a := (m:ℝ)*K
    let b := (m:ℝ)/K
    act K (adjustWord hm u v) t = b^(2*v) * a^u * t + b^(2*v)*(a^u-1)/(a-1) := by
  dsimp only [adjustWord]
  rw [act_append,act_low_pow,act_high_pow hm hk,(even_two_mul v).neg_pow]
  ring

theorem act_continuous (K : ℕ) (w : Word m) : Continuous (act K w) := by
  rw [show act K w = fun t => multiplier K w * t + act K w 0 from funext (act_formula K w)]
  fun_prop

theorem from_zero_pos (hm : 2 ≤ m) (hk : admissibleK m K) (pz : 0 < z) (pe : 0 < ε) :
    ∃ w : Word m, twoLetters w ∧ |act K w 0 - z| < ε := by
  obtain ⟨-,_,ha,pb,hb⟩ := affine_params hm hk
  let a := (m:ℝ)*K
  let b := (m:ℝ)/K
  have pa : 0 < a-1 := sub_pos.mpr ha
  have e2 := half_pos pe
  have lim : Tendsto (fun n : ℕ => b^(2*n)/(a-1)) atTop (𝓝 0) := by
    simpa only [← pow_mul,zero_div] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg b)
        (pow_lt_one₀ pb.le hb (by decide : (2:ℕ) ≠ 0))).div_const (a-1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_lt_const e2)
  obtain ⟨u,v,le,h⟩ := scale_dense ha pb hb (slope_irrat hm hk) (inv_pos.mpr pa) pz e2 N
  refine ⟨adjustWord hm u v,two_append (two_high hm u) (two_low hm _),?_⟩
  rw [act_adjust hm hk,mul_zero,zero_add]
  have e : b^(2*v)*(a^u-1)/(a-1) = (a-1)⁻¹*b^(2*v)*a^u - b^(2*v)/(a-1) := by ring
  rw [e,abs_lt]
  change |(a-1)⁻¹*b^(2*v)*a^u-z| < ε/2 at h
  constructor <;> linarith [abs_lt.mp h,hN v le,div_nonneg (pow_nonneg pb.le (2*v)) pa.le]


theorem from_zero (hm : 2 ≤ m) (hk : admissibleK m K) (pe : 0 < ε) (z : ℝ) :
    ∃ w : Word m, twoLetters w ∧ |act K w 0 - z| < ε := by
  rcases lt_trichotomy 0 z with p|e|p
  · exact from_zero_pos hm hk p pe
  · exact ⟨[],⟨by simp [twoLetters],by simpa [← e] using pe⟩⟩
  let b := (m:ℝ)/K
  have pb : 0 < b := (affine_params hm hk).2.2.2.1
  obtain ⟨w,hw,h⟩ := from_zero_pos hm hk (div_pos (neg_pos.mpr p) pb) (div_pos pe pb)
  refine ⟨w ++ [lo hm],two_append hw (two_low hm 1),?_⟩
  rw [act_append,act_low,act_nil]
  rw [lt_div_iff₀ pb] at h
  have e : -b * act K w 0 - z = -((act K w 0 - -z / b)*b) := by field_simp; ring
  rwa [e,abs_neg,abs_mul,abs_of_pos pb]

theorem reach_target (hm : 2 ≤ m) (hk : admissibleK m K) (pe : 0 < ε) (t z : ℝ) :
    ∃ w : Word m, twoLetters w ∧ |act K w t - z| < ε := by
  obtain ⟨w,hw,h⟩ := from_zero hm hk pe z
  obtain ⟨_,_,_,pb,hb⟩ := affine_params hm hk
  have lim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |-((m:ℝ)/K)| < 1 by rwa [abs_neg,abs_of_pos pb])).mul_const t
  rw [zero_mul] at lim
  obtain ⟨n,en⟩ := (((((act_continuous K w).tendsto 0).comp lim).sub_const z).abs.eventually_lt_const h).exists
  exact ⟨List.replicate n (lo hm) ++ w,two_append (two_low hm _) hw,by
    rw [act_append,act_low_pow]; exact en⟩

theorem reach_uniform (hm : 2 ≤ m) (hk : admissibleK m K) (pe : 0 < ε) (D : ℝ) :
    ∃ C : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-D) D,
      ∃ w : Word m, twoLetters w ∧ w.length ≤ C ∧ |act K w t-z| < ε := by
  let I := {w : Word m // twoLetters w}
  let U (w : I) := {p : ℝ × ℝ | |act K w.1 p.1 - p.2| < ε}
  have op (w : I) : IsOpen (U w) := isOpen_lt
    (((act_continuous _ _).comp continuous_fst).sub continuous_snd).abs continuous_const
  have all (p : ℝ × ℝ) (_ : p ∈ Icc (-1) 1 ×ˢ Icc (-D) D) : ∃ w, p ∈ U w := by
    obtain ⟨w,h,b⟩ := reach_target hm hk pe p.1 p.2
    exact ⟨⟨w,h⟩,b⟩
  obtain ⟨C,hC⟩ := compact_cost (isCompact_Icc.prod isCompact_Icc) (fun w => w.val.length) U op all
  refine ⟨C,fun x hx z hz => ?_⟩
  obtain ⟨w,l,e⟩ := hC (x,z) ⟨hx,hz⟩
  exact ⟨w.1,w.2,l,e⟩

theorem prove_adjustment :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K →
    let a := (m : ℝ) * K
    let b := (m : ℝ) / K
    (∀ D ε : ℝ, 1 < D → 0 < ε → ∃ C > (0 : ℝ), ∀ H₀ σ z : ℝ, 1 ≤ H₀ →
      σ ∈ Icc (1 / (D*H₀)) (D/H₀) → z ∈ Icc (1/D) D →
        ∃ u v : ℕ, |σ * b^(2*v) * a^u - z| < ε ∧
          |σ * b^(2*v) * (a^u - 1) / (a-1)| ≤ C ∧ (u : ℝ) + 2*v ≤ Real.log H₀ / Real.log a + C) ∧
    (∀ D ε : ℝ, 0 < D → 0 < ε → ∃ C : ℕ, ∀ t ∈ Icc (-1 : ℝ) 1,
      ∀ z ∈ Icc (-D) D, ∃ w : Word m, (∀ i ∈ w, i.val < 2) ∧ w.length ≤ C ∧ |act K w t - z| < ε) := by
  intro m K hm hk
  obtain ⟨_,_,ha,pb,hb⟩ := affine_params hm hk
  exact ⟨fun _ _ hD pe => uniform_adjust ha pb hb (slope_irrat hm hk) hD pe,
    fun D _ _ pe => reach_uniform hm hk pe D⟩

end FeedbackProof
end
