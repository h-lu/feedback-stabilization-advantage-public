module

public import FeedbackRates.Proofs.Prefix

/-!
# Uniformly centered nets and propagation of rounding errors

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Steer
open Net
variable {K N h n : ℕ} {R M C B D η ε L l s a b : ℝ}

def differences (X Y Z : Set ℝ) (β : Vec k) :=
  {v : ℝ | ∃ x ∈ X, ∃ z ∈ Z, ∃ y : Vec k,
    (∀ i, y i ∈ Y) ∧ v = x - (z+∑ i, β i*y i)}

def approximates (V : Set ℝ) (a η R : ℝ) :=
  ∀ t : ℝ, |t-a| ≤ η/8 → ∃ v ∈ V, |t-v| ≤ η/(8*R)

theorem weighted_net {X Y Z : Set ℝ} {α β : Vec k} (r : 2 ≤ R) (e : η ≤ 1) (pe : 0 < η)
    (x : X.Nonempty) (y : Y.Nonempty) (u : X ⊆ Icc (-M) M)
    (v : Y ⊆ Icc (-M) M) (w : Z ⊆ Icc (-C) C)
    (b : ∀ i, |β i| ≤ 3) (tolerance : ∀ i, |β i-α i| ≤ ε) (err : k*ε*M ≤ η/(100*R))
    (choice : (Z = {0} ∧ net (sumDigits X Y α) η R) ∨ net Z η R) :
    ∃ a : ℝ, |a| ≤ M+C+k*3*M+1 ∧ approximates (differences X Y Z β) a η R := by
  have pr : 0 < R := by linarith
  have frac : η/(50*R) + η/(100*R) ≤ η/(8*R) := by field_simp; linarith
  have ap : ∃ a, approximates (differences X Y Z β) a η R := by
    rcases choice with ⟨hz,f,hf⟩|⟨f,hf⟩
    · refine ⟨f+η/4,fun t ht => ?_⟩
      rw [abs_le] at ht
      obtain ⟨_,⟨x,hx,y,hy,rfl⟩,le⟩ := hf t ⟨by linarith,by linarith⟩
      refine ⟨_,⟨x,hx,0,by simp [hz],y,hy,rfl⟩,?_⟩
      have disp : |∑ i, (β i-α i)*y i| ≤ k*ε*M := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply le_trans (b := ∑ _ : Fin k, ε*M)
        · refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (tolerance i) (abs_le.mpr (v (hy i))) (abs_nonneg _) ((abs_nonneg _).trans (tolerance i))
        simp [mul_assoc]
      simp only [sub_mul,Finset.sum_sub_distrib] at disp
      rw [abs_le] at le disp ⊢
      constructor <;> linarith
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,hy⟩ := y
    let d := x - ∑ i, β i*y
    refine ⟨d-(f+η/4),fun t ht => ?_⟩
    rw [abs_le] at ht
    obtain ⟨z,hz,le⟩ := hf (d-t) ⟨by linarith,by linarith⟩
    refine ⟨_,⟨x,hx,z,hz,fun _ => y,fun _ => hy,rfl⟩,?_⟩
    unfold d at le
    rw [abs_le] at le ⊢
    have pos : 0 < η/(100*R) := by positivity
    constructor <;> linarith
  obtain ⟨a,ha⟩ := ap
  refine ⟨a,?_,ha⟩
  obtain ⟨_,⟨x,hx,z,hz,y,hy,rfl⟩,le⟩ := ha a (by simpa using (show 0 ≤ η/8 by positivity))
  have one : η/(8*R) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have bsum : |∑ i, β i*y i| ≤ k*3*M := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _ : Fin k, (3:ℝ)*M)
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (b i) (abs_le.mpr (v (hy i))) (abs_nonneg _) (by norm_num)
    simp [mul_assoc]
  rw [abs_le] at le bsum ⊢
  obtain ⟨_,_⟩ := u hx
  obtain ⟨_,_⟩ := w hz
  constructor <;> linarith

theorem pay_cons (x : Vec (N+1)) :
    pay R x = x 0 + R⁻¹*pay R (fun j : Fin N => x j.succ) := by
  unfold pay
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp [pow_succ,mul_comm,mul_left_comm]

theorem pay_bound (r : 2 ≤ R) (p : 0 ≤ B) (x : Vec N) (h : ∀ i, |x i| ≤ B) :
    |pay R x| ≤ 2*B := by
  have pr : 0 < R := by linarith
  induction N with
  | zero => simpa [pay] using p
  | succ N ih =>
    rw [pay_cons]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (inv_pos.mpr pr)]
    apply (add_le_add (h 0) (mul_le_mul_of_nonneg_left (ih _ (fun j => h j.succ))
      (inv_pos.mpr pr).le)).trans
    rw [← div_eq_inv_mul]
    field_simp
    nlinarith

theorem round_all (r : 2 ≤ R) (e : 0 < η) (V : Fin N → Set ℝ) (a : Vec N)
    (h : ∀ i, approximates (V i) (a i) η R) (t : ℝ) (ht : |t-pay R a| ≤ η/8) :
    ∃ v : Vec N, (∀ i, v i ∈ V i) ∧ |R^N * (t-pay R v)| ≤ η/8 := by
  have pr : 0 < R := by linarith
  induction N generalizing t with
  | zero =>
    exact ⟨a,fun i => Fin.elim0 i,by simpa using ht⟩
  | succ N ih =>
    let b : Vec N := fun j => a j.succ
    rw [pay_cons a] at ht
    obtain ⟨x,hx,bx⟩ := h 0 (t-R⁻¹*pay R b) (by unfold b; rw [← sub_add_eq_sub_sub,add_comm (R⁻¹*_)]; exact ht)
    have h' : |R*(t-x)-pay R b| ≤ η/8 := by
      rw [show R*(t-x)-pay R b = R*(t-R⁻¹*pay R b-x) by field_simp; ring,abs_mul,abs_of_pos pr]
      exact (mul_le_mul_of_nonneg_left bx pr.le).trans_eq (by field_simp)
    obtain ⟨v,hv,bv⟩ := ih (fun j => V j.succ) b (fun j => h j.succ) _ h'
    refine ⟨Fin.cons x v,by simpa [Fin.forall_fin_succ] using And.intro hx hv,?_⟩
    rw [pay_cons,pow_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    convert bv using 2
    field_simp
    ring

end Steer
end FeedbackProof
end
