module

public import FeedbackRates.Proofs.Repair

/-!
# The first transition on a nonnegative ray

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

theorem tau_gt (p : 0 ≤ t) :
    (t:EReal) < tau B c h x ↔ ∃ w, lowers B (fun i => t*c i) (t*h) x w := by
  rw [tau,lt_sSup_iff]
  constructor
  · rintro ⟨_,⟨w,n,d,rfl⟩,e⟩
    refine ⟨w,n,d,?_⟩
    rw [cost_mul]
    split at e
    · rename_i b
      linarith [(lt_div_iff₀ (sub_pos.mpr b)).mp (EReal.coe_lt_coe_iff.mp e)]
    rename_i b
    linarith [mul_le_mul_of_nonneg_left (le_of_not_gt b) p]
  rintro ⟨w,n,d,e⟩
  rw [cost_mul] at e
  refine ⟨_,⟨w,n,d,rfl⟩,?_⟩
  split
  · rename_i b
    exact EReal.coe_lt_coe ((lt_div_iff₀ (sub_pos.mpr b)).mpr (by linarith))
  exact EReal.coe_lt_top _

variable [NeZero m]

theorem tau_pos (g : unimod B) (f : F B < 1) (c : Vec m) (h : ℝ) (hx : eucl x = 1) :
    0 < tau B c h x := by
  rw [← EReal.coe_zero,tau_gt le_rfl]
  obtain ⟨w,n,d⟩ := F_contract eucl_norm f x hx
  rw [one_pow] at d
  have b : directional B x w < 0 := (Real.log_neg_iff (dir_pos g hx w)).mpr d
  exact ⟨w,n,b,by rwa [cost_mul,zero_mul,zero_add,zero_mul,zero_mul]⟩

theorem tau_min (g : unimod B) (f : F B < 1) (c : Vec m) (h : ℝ) :
    ∃ T > (0:EReal), IsLeast (tau B c h '' {x | eucl x = 1}) T := by
  have l : LowerSemicontinuousOn (tau B c h) {x | eucl x = 1} := by
    intro x hx a b
    rcases lt_or_ge a 0 with y|y
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact y.trans (tau_pos g f c h hx)
    obtain ⟨t,u,v⟩ := EReal.exists_between_coe_real b
    have p : 0 ≤ t := EReal.coe_le_coe_iff.mp (by simpa using y.trans u.le)
    obtain ⟨w,e⟩ := (tau_gt p).mp v
    filter_upwards [(lowers_open g hx e).filter_mono nhdsWithin_le_nhds] with z hz
    exact u.trans ((tau_gt p).mpr ⟨w,hz⟩)
  obtain ⟨x,hx,b⟩ := l.exists_isMinOn eucl_norm.sphere_ne eucl_norm.sphere_compact
  refine ⟨_,tau_pos g f c h hx,⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact b hy

theorem gap_tau (g : unimod B) (p : 0 ≤ t) (b : H B c = ↑h) :
    0 < gap B c t ↔ ∀ x, eucl x = 1 → (t:EReal) < tau B c h x := by
  rw [(ray_positive g c t).2.2,ray,strict_iff g,H_hom b p,K_lt g]
  simp only [tau_gt p]

omit [NeZero m] in
theorem tau_lt {T : EReal} (a : IsLeast (tau B c h '' {x | eucl x = 1}) T) :
    (t:EReal) < T ↔ ∀ x, eucl x = 1 → (t:EReal) < tau B c h x := by
  obtain ⟨x,hx,rfl⟩ := a.1
  exact ⟨fun lt y hy => lt.trans_le (a.2 ⟨y,hy,rfl⟩),fun e => e x hx⟩

theorem gap_earlier (g : unimod B) (ps : 0 ≤ s) (st : s ≤ t) (gt : 0 < gap B c t) :
    0 < gap B c s := by
  have f := (exists_strict g).mp ⟨_,(ray_positive g c t).2.2.mp gt⟩
  obtain ⟨h,e⟩ := H_finite g f c
  apply (gap_tau g ps e).mpr
  intro x hx
  exact (EReal.coe_le_coe st).trans_lt ((gap_tau g (ps.trans st) e).mp gt x hx)

theorem ray_linear (g : unimod B) (ps : 0 ≤ s) (st : s ≤ t) (pt : 0 < t) (gt : 0 < gap B c t) :
    ell B c s = s/t * ell B c t := by
  have f := (exists_strict g).mp ⟨_,(ray_positive g c t).2.2.mp gt⟩
  obtain ⟨h,e⟩ := H_finite g f c
  have b (u : ℝ) (p : 0 ≤ u) (v : 0 < gap B c u) : ell B c u = u*h :=
    EReal.coe_eq_coe_iff.mp
      ((strict_H g ((ray_positive g c u).2.2.mp v)).symm.trans (H_hom e p))
  rw [b s ps (gap_earlier g ps st gt),b t pt.le gt]
  field_simp


theorem gap_sub (g : unimod B) (c : Vec m) (s : ℝ) :
    gap B c s = ell B c s - log (F (ray B c s)) := by
  obtain ⟨f,l,_⟩ := ray_positive g c s
  exact Real.log_div l.ne' f.ne'

end Plane

open Plane

theorem prove_transition :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B → ∀ c : Fin m → ℝ,
    (∀ t : ℝ, 0 < F (ray B c t) ∧ 0 < L (ray B c t) ∧
      (0 < gap B c t ↔ F (ray B c t) < L (ray B c t))) ∧
    (1 ≤ F B → ∀ t : ℝ, F (ray B c t) = L (ray B c t)) ∧
    (F B < 1 → ∃ (h : ℝ) (T : EReal), H B c = ↑h ∧ 0 < T ∧
      IsLeast (tau B c h '' {x | eucl x = 1}) T ∧
      (∀ t : ℝ, 0 ≤ t → H B (fun i => t * c i) = ↑(t*h)) ∧
      ∀ t : ℝ, 0 ≤ t →
        (0 < gap B c t ↔ (t : EReal) < T) ∧
        (T ≤ (t : EReal) → F (ray B c t) = L (ray B c t)) ∧
        (0 < gap B c t ↔ ∀ x, eucl x = 1 → ∃ w : Word m,
          w ≠ [] ∧ directional B x w < 0 ∧
          directional B x w + t * (cost c w - (w.length : ℝ) * h) < 0)) := by
  intro m hm B g c
  let : NeZero m := ⟨hm.ne'⟩
  refine ⟨ray_positive g c,?_,?_⟩
  · intro h t
    exact (F_le_L _).eq_or_lt.resolve_right (fun f =>
      h.not_gt ((exists_strict g).mp ⟨_,f⟩))
  intro f
  obtain ⟨h,e⟩ := H_finite g f c
  obtain ⟨T,p,a⟩ := tau_min g f c h
  refine ⟨h,T,e,p,a,fun _ => H_hom e,fun t pt => ?_⟩
  have b := (gap_tau g pt e).trans (tau_lt a).symm
  refine ⟨b,fun le => (F_le_L _).eq_or_lt.resolve_right (fun l =>
    le.not_gt (b.mp ((ray_positive g c t).2.2.mpr l))),?_⟩
  rw [gap_tau g pt e]
  simp only [tau_gt pt,lowers,cost_mul]
  congr! 6
  constructor <;> intro h <;> linarith

theorem prove_rayBound :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (c : Fin m → ℝ) (s t : ℝ), 0 ≤ s → s ≤ t → 0 < t → 0 < gap B c t →
      ell B c s = s / t * ell B c t ∧
      (1 + s / t) / 2 * gap B c t ≤ gap B c s := by
  intro m hm B g c s t ps st pt gt
  let : NeZero m := ⟨hm.ne'⟩
  have l := ray_linear g ps st pt gt
  refine ⟨l,?_⟩
  rw [gap_sub g,gap_sub g,l]
  linarith [ray_feedback g ps st pt gt]

end FeedbackProof
end
