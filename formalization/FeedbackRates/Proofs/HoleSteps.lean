module

public import FeedbackRates.Proofs.Hole

/-!
# Iterating independent shifts and turning a length bound into a net

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
namespace Net
open MeasureTheory
variable {n k : ℕ} {X Y : Set ℝ} {M γ R η ρ : ℝ}

variable {a b c d w l h : ℝ} {Z H : Set ℝ}

def next (Z Y : Set ℝ) (w : ℝ) :=
  {t | ∃ z ∈ Z, ∃ y ∈ Y, t = z-w*y}

theorem sum_zero (Z Y : Set ℝ) (α : Vec 0) : sumDigits Z Y α = Z := by
  ext z
  constructor
  · rintro ⟨x,hx,y,_,rfl⟩
    simpa using hx
  intro h
  exact ⟨z,h,Fin.elim0,fun i => Fin.elim0 i,by simp⟩

theorem sum_cons (Z Y : Set ℝ) (α : Vec (n+1)) :
    sumDigits Z Y α = sumDigits (next Z Y (α 0)) Y (fun i => α i.succ) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨_,⟨x,hx,y 0,hy _,rfl⟩,fun j => y j.succ,fun j => hy _,?_⟩
    rw [Fin.sum_univ_succ,sub_add_eq_sub_sub]
  rintro ⟨_,⟨x,hx,t,ht,rfl⟩,y,hy,rfl⟩
  refine ⟨x,hx,Fin.cons t y,?_,?_⟩
  · simp [Fin.forall_fin_succ,ht,hy]
  rw [Fin.sum_univ_succ,sub_add_eq_sub_sub]
  simp

def covers (Z : Set ℝ) (a b c ρ : ℝ) (H : Set ℝ) :=
  ∀ t ∈ Icc a b, t ∉ H → ∃ z ∈ Z, |z-(t+c)| ≤ ρ

theorem covers.shift {u : ℝ} (hu : u ∈ U) (cov : covers Z a b c ρ H)
    (lo : l ∈ Y) (hi : h ∈ Y) (neg : d < 0) (eq : d = w*(l-h)) :
    covers (next Z Y ((1+u)*w)) (a+2*|d|) b (c-(1+u)*w*h) ρ (holes H d u) := by
  intro t ht hn
  by_cases f : t ∈ H
  · have g : t + (1+u)*d ∉ H := fun p => hn ⟨f,p⟩
    have e : t + (1+u)*d ∈ Icc a b := by
      rw [abs_of_neg neg] at ht
      constructor <;> nlinarith [ht.1,ht.2,hu.1,hu.2]
    obtain ⟨z,hz,bz⟩ := cov _ e g
    refine ⟨_,⟨z,hz,l,lo,rfl⟩,?_⟩
    rw [show z - (1+u)*w*l - (t+(c-(1+u)*w*h)) = z-(t+(1+u)*d+c) by rw [eq]; ring]
    exact bz
  obtain ⟨z,hz,bz⟩ := cov t ⟨by linarith [ht.1,abs_nonneg d],ht.2⟩ f
  exact ⟨_,⟨z,hz,h,hi,rfl⟩,by
    rw [show z - (1+u)*w*h - (t+(c-(1+u)*w*h)) = z-(t+c) by ring]; exact bz⟩

theorem covers.finish (cov : covers Z a b c ρ H) (fin : volume H ≠ ⊤)
    (room : η ≤ b-a) (tiny : volume.real H < ρ) (pρ : ρ ≤ η/2)
    (final : 2*ρ ≤ η/(50*R)) : net Z η R := by
  refine ⟨a+c,fun x hx => ?_⟩
  have pr := (show 0 ≤ volume.real H from ENNReal.toReal_nonneg).trans_lt tiny
  have hole : ¬ Icc (x-c) (x-c+ρ) ⊆ H := by
    intro e
    have v := measureReal_mono e fin
    rw [measureReal_def,Real.volume_Icc,add_sub_cancel_left,ENNReal.toReal_ofReal pr.le] at v
    exact tiny.not_ge v
  obtain ⟨t,ht,g⟩ := Set.not_subset.mp hole
  obtain ⟨z,hz,bz⟩ := cov t ⟨by linarith [ht.1,hx.1],by linarith [ht.2,hx.2]⟩ g
  exact ⟨z,hz,le_trans (by
    rw [abs_le] at bz ⊢
    constructor <;> linarith [ht.1,ht.2,bz.1,bz.2]) final⟩

def accepts (E : Set (Vec n)) (Z Y : Set ℝ) (η R w : ℝ) :=
  ∀ u ∈ unitBox n, net (sumDigits Z Y (fun i => (1+u i)*w)) η R → u ∈ E

theorem accepts.slice {E : Set (Vec (n+1))} (acc : accepts E Z Y η R w) {u : ℝ} (hu : u ∈ U) :
    accepts (Net.slice E u) (next Z Y ((1+u)*w)) Y η R w := by
  intro v hv h
  apply acc (Fin.cons u v) (box_cons.mpr ⟨hu,hv⟩)
  rw [sum_cons]
  simpa only [Fin.cons_zero,Fin.cons_succ] using h


theorem shifts (lo : l ∈ Y) (hi : h ∈ Y) (neg : d < 0) (eq : d = w*(l-h))
    (pρ : ρ ≤ η/2) (final : 2*ρ ≤ η/(50*R))
    (r : ℕ → ℝ) (rp : ∀ i, 0 < r i) {C : ℝ} (pc : 0 ≤ C)
    (sq : ∀ i, (r i)^2 / |d| ≤ C*r (i+1)) (i n : ℕ)
    (last : r (i+n) < ρ)
    {E : Set (Vec n)} (me : MeasurableSet E) (acc : accepts E Z Y η R w)
    (mH : MeasurableSet H) (fin : volume H ≠ ⊤)
    (vol : volume.real H ≤ r i) (cov : covers Z a b c ρ H)
    (room : η + n*(2*|d|) ≤ b-a) : 1 - n*C ≤ prob E := by
  induction n generalizing Z i H a c with
  | zero =>
    rw [prob_full,Nat.cast_zero,zero_mul,sub_zero]
    intro u h
    apply acc _ h
    rw [sum_zero]
    exact cov.finish fin (by simpa using room) (vol.trans_lt last) pρ final
  | succ n ih =>
    obtain ⟨fi,up⟩ := holes_avg mH fin neg.ne
    have step (u : ℝ) (hu : u ∈ U) :
        (1-(n:ℝ)*C) - volume.real (holes H d u) / r (i+1) ≤ prob (slice E u) := by
      by_cases e : volume.real (holes H d u) ≤ r (i+1)
      · apply le_trans (sub_le_self _ (div_nonneg ENNReal.toReal_nonneg (rp _).le))
        have tail : r (i+1+n) < ρ := by rw [show i+1+n = i+(n+1) by omega]; exact last
        apply ih _ tail (slice_ms me u) (acc.slice hu) (holes_ms mH _ _)
          (measure_ne_top_of_subset inter_subset_left fin) e (cov.shift hu lo hi neg eq)
        push_cast at room
        linarith
      have one := (one_le_div (rp (i+1))).mpr (le_of_not_ge e)
      apply le_trans _ (prob_nn _)
      linarith [mul_nonneg (Nat.cast_nonneg n) pc]
    have int := prob_by_slices me ((unit_const _).sub (fi.div_const (r (i+1)))) step
    simp only [Pi.sub_apply] at int
    rw [integral_sub (unit_const _) (fi.div_const _),unit_int,integral_div] at int
    have bnd : (∫ u in U, volume.real (holes H d u)) / r (i+1) ≤ C := by
      rw [div_le_iff₀ (rp _)]
      exact up.trans ((div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg vol 2)
        (abs_nonneg _)).trans (sq i))
    push_cast
    linarith

end Net
end FeedbackProof
end
