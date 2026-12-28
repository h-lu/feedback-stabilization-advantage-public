module

public import FeedbackRates.Proofs.ConeTranscendence

/-!
# The dominant exponential term is stable under finite truncation and changes of slope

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

variable {α θ : ℝ} {P : Pattern D}

theorem eventually_initial (a : 0 < α) (u : Irrational α) (b : 0 < θ) (v : Irrational θ)
    (h : P ≠ 0) :
    ∃ i : Point, ∀ᶠ n in atTop, Initial (wt 1 θ) (expand P (sectionP α n)) i := by
  obtain ⟨j,M,g⟩ := never_zero a u h
  let w := wt 1 θ
  have cap : ∃ N : ℕ, M ≤ N ∧ ∀ i, w i ≤ w j → i ≤ (N,N) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (w j)
    obtain ⟨l,hl⟩ := exists_nat_gt (w j / θ)
    rw [div_lt_iff₀ b] at hl
    refine ⟨M+k+l,by omega,fun i hi => ?_⟩
    change i.1*(1:ℝ)+i.2*θ ≤ w j at hi
    have z : (i.1:ℝ) < k := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.2) b.le]
    have t : (i.2:ℝ) < l := lt_of_mul_lt_mul_right
      (show (i.2:ℝ)*θ < l*θ by linarith [(Nat.cast_nonneg (α := ℝ) i.1)]) b.le
    exact ⟨(Nat.cast_lt.mp z).le.trans (by dsimp; omega),
      (Nat.cast_lt.mp t).le.trans (by dsimp; omega)⟩
  obtain ⟨N,e,k⟩ := cap
  let f (n) := expand P (sectionP α n)
  have p : j ∈ (f N).coeff.support := Finsupp.mem_support_iff.mpr (g _ e)
  obtain ⟨i,m,t⟩ := (f N).coeff.support.exists_min_image w ⟨j,p⟩
  refine ⟨i,?_⟩
  filter_upwards [eventually_ge_atTop N] with n l
  have eq := (sect_agree α l).expand P
  change Initial w (f n) i
  have q := t j p
  constructor
  · exact Finsupp.mem_support_iff.mpr ((eq i (k i q)).trans_ne (Finsupp.mem_support_iff.mp m))
  intro y hy ne
  by_contra! r
  have s : y ∈ (f N).coeff.support := Finsupp.mem_support_iff.mpr
    ((eq y (k y (r.trans q))).symm.trans_ne (Finsupp.mem_support_iff.mp hy))
  exact ne (wt_inj' v (r.antisymm (t y s)))

theorem stable_initial {p : Ring2 R} (h : Initial (wt 1 θ) p i) :
    ∀ᶠ t in 𝓝 θ, Initial (wt 1 t) p i := by
  have g (k : Point) : Continuous (fun t => wt 1 t k) := by simp only [wt_formula]; fun_prop
  have z : ∀ᶠ t in 𝓝 θ, ∀ j ∈ p.coeff.support, j ≠ i → wt 1 t i < wt 1 t j := by
    apply (eventually_all_finset _).mpr
    intro j m
    by_cases e : j = i
    · exact Eventually.of_forall fun _ n => (n e).elim
    filter_upwards [(g i).continuousAt.eventually_lt (g j).continuousAt (h.lt j m e)] with _ t
    exact fun _ => t
  exact z.mono fun _ b => ⟨h.mem,b⟩

theorem stable_points (u : Irrational α) (n : ℕ) :
    ∀ᶠ t in 𝓝 α, points t n = points α n := by
  have h : ∀ᶠ t in 𝓝 α, ∀ i ∈ Finset.Iic ((n,n) : Point), insideCone t i ↔ insideCone α i := by
    apply (eventually_all_finset _).mpr
    intro i _
    by_cases a : 0 < i.2
    · have g : (i.1:ℝ)*α ≠ i.2 := by
        intro e
        have b : wt α (-1) i = wt α (-1) 0 := by simp [wt_formula,e]
        exact a.ne (congrArg Prod.snd (wt_inj u b).symm)
      have c : Continuous (fun x : ℝ => i.1*x) := by fun_prop
      rcases g.lt_or_gt with y|y
      · filter_upwards [(c.tendsto _).eventually (gt_mem_nhds y)] with t ht
        simp [insideCone,y.not_gt,(show (i.1:ℝ)*t < i.2 from ht).not_gt]
      filter_upwards [(c.tendsto _).eventually (lt_mem_nhds y)] with t ht
      simp [insideCone,y,(show (i.2:ℝ) < i.1*t from ht)]
    exact Eventually.of_forall fun t => by simp [insideCone,a]
  filter_upwards [h] with t ht
  classical
  exact Finset.filter_congr ht

theorem stable_section (u : Irrational α) (n : ℕ) :
    ∀ᶠ t in 𝓝 α, sectionP t n = sectionP α n := by
  filter_upwards [stable_points u n] with t ht
  rw [sectionP,sectionP,ht]

end Cone
end FeedbackProof
end
