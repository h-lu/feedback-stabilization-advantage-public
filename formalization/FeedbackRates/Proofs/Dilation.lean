module

public import FeedbackRates.Proofs.Growth
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Dense semigroups of positive dilations and their logarithmic cost

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K N : ℕ} {a b ε : ℝ}

theorem log_irrational {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (h : ∀ u v : ℕ, 0 < v → x^v ≠ y^u) : Irrational (Real.log x / Real.log y) := by
  rintro ⟨r,hr⟩
  have p := Real.log_pos hx
  have q := Real.log_pos hy
  have pr : 0 < r := by exact_mod_cast (hr.symm ▸ div_pos p q : (0:ℝ) < r)
  have e : (r.num.toNat:ℝ) = r.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr pr).le
  apply h r.num.toNat r.den r.den_pos
  apply Real.log_injOn_pos (pow_pos (zero_lt_one.trans hx) _) (pow_pos (zero_lt_one.trans hy) _)
  rw [Real.log_pow,Real.log_pow,e]
  rw [Rat.cast_def,div_eq_div_iff (by exact_mod_cast r.den_ne_zero) q.ne'] at hr
  linarith

theorem slope_irrat (hm : 2 ≤ m) (hk : admissibleK m K) :
    Irrational (Real.log (1 / ((m:ℝ)/K)^2) / Real.log ((m:ℝ)*K)) := by
  obtain ⟨p,k,a,b,c⟩ := affine_params hm hk
  rw [one_div,← inv_pow,inv_div]
  apply log_irrational (one_lt_pow₀ ((one_lt_div (zero_lt_one.trans p)).mpr k) (by decide)) a
  intro u v pv e
  rw [← pow_mul,div_pow,div_eq_iff (by positivity)] at e
  have f : K^(2*v) = (m*K)^u * m^(2*v) := by exact_mod_cast e
  have cp := hk.2.symm.pow (2*v) (2*v)
  have eq := cp.eq_one_of_dvd (by rw [f]; exact dvd_mul_left _ _)
  exact (one_lt_pow₀ (show 1 < m from hm) (by positivity : 2*v ≠ 0)).ne' eq

theorem dense_steps (pa : 0 < a) (pb : 0 < b) (irr : Irrational (b/a))
    (x : ℝ) (pe : 0 < ε) (n : ℕ) :
    ∃ u v : ℕ, n ≤ v ∧ |(u:ℝ)*a - v*b - x| < ε := by
  let : Fact (0 < a) := ⟨pa⟩
  have dense : DenseRange (fun k : ℕ => k • (b : AddCircle a)) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr irr)
  have lift : Dense {t : ℝ | ∃ k : ℕ, k • (b : AddCircle a) = (t : AddCircle a)} :=
    (QuotientAddGroup.dense_preimage_mk (N := AddSubgroup.zmultiples a)).mpr dense
  obtain ⟨N,le,hN⟩ := ((eventually_ge_atTop n).and
    ((tendsto_natCast_atTop_atTop.atTop_mul_const pb).eventually (eventually_gt_atTop (ε-x)))).exists
  obtain ⟨t,dist,k,hk⟩ := Metric.dense_iff.mp lift (-x - N*b) ε pe
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at dist
  have eq : ((↑(k • b - t) : AddCircle a)) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_nsmul,hk,sub_self]
  obtain ⟨u,hu⟩ := (AddCircle.coe_eq_zero_iff a).mp eq
  rw [zsmul_eq_mul,nsmul_eq_mul] at hu
  have up : 0 ≤ u := by
    have h : 0 ≤ (u:ℝ)*a := by rw [hu]; linarith [mul_nonneg (Nat.cast_nonneg k) pb.le]
    exact_mod_cast (nonneg_of_mul_nonneg_left h pa)
  refine ⟨u.toNat,N+k,by omega,?_⟩
  rw [Nat.cast_add,show (u.toNat:ℝ) = u by exact_mod_cast Int.toNat_of_nonneg up,hu,abs_lt]
  constructor <;> linarith

theorem scale_dense (ha : 1 < a) (pb : 0 < b) (hb : b < 1)
    (irr : Irrational (Real.log (1/b^2) / Real.log a)) {σ z : ℝ} (ps : 0 < σ)
    (pz : 0 < z) (pe : 0 < ε) (N : ℕ) :
    ∃ u v : ℕ, N ≤ v ∧ |σ*b^(2*v)*a^u-z| < ε := by
  have pa := zero_lt_one.trans ha
  have h := Real.log_pos ((one_lt_div (pow_pos pb 2)).mpr (pow_lt_one₀ pb.le hb (by decide)))
  obtain ⟨δ,pd,bd⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt
    (x := Real.log z)) ε pe
  obtain ⟨u,v,n,le⟩ := dense_steps (Real.log_pos ha) h irr (Real.log z - Real.log σ) pd N
  refine ⟨u,v,n,?_⟩
  rw [← Real.dist_eq,← Real.exp_log (show 0 < σ*b^(2*v)*a^u by positivity),
    ← Real.exp_log pz]
  apply bd
  rw [Real.dist_eq,Real.log_mul (by positivity) (by positivity),
    Real.log_mul ps.ne' (by positivity),pow_mul,Real.log_pow,Real.log_pow a u]
  rw [one_div,Real.log_inv] at le
  rw [show Real.log σ + v * Real.log (b^2) + u * Real.log a - Real.log z =
    u * Real.log a - v * -Real.log (b^2) - (Real.log z - Real.log σ) by ring]
  exact le


theorem compact_cost {X I : Type*} [TopologicalSpace X] {S : Set X} (hs : IsCompact S)
    (cost : I → ℕ) (U : I → Set X) (op : ∀ i, IsOpen (U i))
    (all : ∀ x ∈ S, ∃ i, x ∈ U i) : ∃ C : ℕ, ∀ x ∈ S, ∃ i, cost i ≤ C ∧ x ∈ U i := by
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover U op (fun x hx => mem_iUnion.mpr (all x hx))
  exact ⟨t.sup cost,fun x hx => by
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (ht hx)
    exact ⟨i,Finset.le_sup hi,h⟩⟩

theorem uniform_scale (ha : 1 < a) (pb : 0 < b) (hb : b < 1)
    (irr : Irrational (Real.log (1/b^2) / Real.log a)) {D : ℝ} (pD : 1 < D)
    (pe : 0 < ε) :
    ∃ C : ℕ, ∀ σ ∈ Icc (1/(D*a)) D, ∀ z ∈ Icc (1/D) D,
      ∃ u v : ℕ, u + 2*v ≤ C ∧ |σ*b^(2*v)*a^u-z| < ε := by
  let S := Icc (1/(D*a)) D ×ˢ Icc (1/D) D
  let U (i : ℕ × ℕ) := {x : ℝ × ℝ | |x.1*b^(2*i.2)*a^i.1-x.2| < ε}
  have e : ∀ x ∈ S, ∃ i, x ∈ U i := by
    rintro ⟨σ,z⟩ ⟨hs,hz⟩
    obtain ⟨u,v,_,h⟩ := scale_dense ha pb hb irr
      (show 0 < σ from lt_of_lt_of_le (by positivity) hs.1)
      (show 0 < z from lt_of_lt_of_le (by positivity) hz.1) pe 0
    exact ⟨(u,v),h⟩
  obtain ⟨C,hC⟩ := compact_cost (isCompact_Icc.prod isCompact_Icc)
    (fun i => i.1+2*i.2) U (fun i => isOpen_lt (by fun_prop) continuous_const) e
  refine ⟨C,fun σ hs z hz => ?_⟩
  obtain ⟨⟨u,v⟩,l,f⟩ := hC (σ,z) ⟨hs,hz⟩
  exact ⟨u,v,l,f⟩

theorem uniform_adjust (ha : 1 < a) (pb : 0 < b) (hb : b < 1)
    (irr : Irrational (Real.log (1/b^2) / Real.log a)) {D : ℝ} (pD : 1 < D)
    (pe : 0 < ε) :
    ∃ C > (0:ℝ), ∀ H₀ σ z : ℝ, 1 ≤ H₀ →
      σ ∈ Icc (1 / (D*H₀)) (D/H₀) → z ∈ Icc (1/D) D →
        ∃ u v : ℕ, |σ * b^(2*v) * a^u - z| < ε ∧
          |σ * b^(2*v) * (a^u - 1) / (a-1)| ≤ C ∧
          (u : ℝ) + 2*v ≤ Real.log H₀ / Real.log a + C := by
  obtain ⟨B,good⟩ := uniform_scale ha pb hb irr pD pe
  have p := zero_lt_one.trans ha
  have d := zero_lt_one.trans pD
  have h := sub_pos.mpr ha
  let C := max (B:ℝ) ((D+ε)/(a-1))
  refine ⟨C,lt_max_of_lt_right (by positivity),?_⟩
  intro H σ z hH hs hz
  have ph := zero_lt_one.trans_le hH
  have ps := lt_of_lt_of_le (by positivity) hs.1
  obtain ⟨n,hn,hlt⟩ := exists_nat_pow_near hH ha
  have lo : 1/(D*a) ≤ σ*a^n := by
    rw [div_le_iff₀ (by positivity)]
    have u := (div_le_iff₀ (by positivity)).mp hs.1
    rw [pow_succ] at hlt
    linarith [mul_le_mul_of_nonneg_left hlt.le (mul_pos ps d).le]
  have hi : σ*a^n ≤ D := (mul_le_mul_of_nonneg_left hn ps.le).trans
    ((le_div_iff₀ ph).mp hs.2)
  obtain ⟨u,v,len,e⟩ := good _ ⟨lo,hi⟩ z hz
  have close : |σ * b^(2*v) * a^(n+u) - z| < ε := by
    rw [pow_add,show σ * b^(2*v) * (a^n * a^u) = σ * a^n * b^(2*v) * a^u by ring]
    exact e
  refine ⟨n+u,v,close,?_,?_⟩
  · apply le_trans _ (le_max_right _ _)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (one_le_pow₀ ha.le))) h.le)]
    apply div_le_div_of_nonneg_right _ h.le
    linarith [(abs_lt.mp close).2,hz.2,show 0 < σ*b^(2*v) by positivity]
  have dn : (n:ℝ) ≤ Real.log H / Real.log a := by
    rw [le_div_iff₀ (Real.log_pos ha),← Real.log_pow]
    exact Real.log_le_log (pow_pos p n) hn
  have dl : (u:ℝ) + 2*v ≤ C := le_trans (by exact_mod_cast len) (le_max_left (B:ℝ) _)
  rw [Nat.cast_add]
  linarith

end FeedbackProof
end
