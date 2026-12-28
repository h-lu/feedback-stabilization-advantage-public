module

public import FeedbackRates.Proofs.Correction

/-!
# Reduction to bounded distortion at a controlled cost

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

theorem repair (g : unimod B) (p : 0 ≤ δ) (e : δ < 1)
    (h : shortens B c t δ k) :
    ∃ D : ℝ, ∀ w, ∃ v : Word m, distortion B (w ++ v) ≤ D ∧
      (1-δ)/2*v.length ≤ k*distortion B w ∧
      cost c v + distortion B (w ++ v) ≤ t*v.length + distortion B w := by
  obtain ⟨D,b⟩ := shortens_step g p e h
  have ph : 0 < (1-δ)/2 := by linarith
  refine ⟨D,fun w => ?_⟩
  obtain ⟨n,h'⟩ := exists_nat_gt (distortion B w / ((1-δ)/2))
  have lt := (div_lt_iff₀ ph).mp h'
  clear h'
  induction n generalizing w with
  | zero => simp only [Nat.cast_zero,zero_mul] at lt; exact (lt.not_ge (d_nn g w)).elim
  | succ n ih =>
    rcases le_or_gt (distortion B w) D with l|l
    · exact ⟨[],by simpa using l,by simpa using mul_nonneg (Nat.cast_nonneg k) (d_nn g w),by simp [cost]⟩
    obtain ⟨v,lv,d,f⟩ := b w l
    push_cast at lt
    obtain ⟨z,hz,u,y⟩ := ih (w ++ v) (by linarith)
    refine ⟨v ++ z,by rwa [← List.append_assoc],?_,?_⟩
    · rw [List.length_append,Nat.cast_add]
      have vb := mul_le_mul_of_nonneg_left (show (v.length:ℝ) ≤ k from by exact_mod_cast lv) ph.le
      linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) k)]
    rw [cost_append,List.length_append,Nat.cast_add,← List.append_assoc]
    linarith

theorem large_rep (D : ℝ) (p : 0 < ε) (n : w ≠ []) :
    ∃ j : ℕ, 0 < j ∧ D ≤ ε*(repeatWord w j).length := by
  obtain ⟨j,h⟩ := exists_nat_gt (max 0 (D/(ε*w.length)))
  obtain ⟨a,b⟩ := max_lt_iff.mp h
  refine ⟨j,by exact_mod_cast a,?_⟩
  rw [repeat_length,Nat.cast_mul]
  linarith [(div_lt_iff₀ (mul_pos p (length_pos n))).mp b]

theorem H_of_word (g : unimod B) (p : 0 ≤ δ) (e : δ < 1)
    (h : shortens B c t δ k) (n : w ≠ [])
    (u : cost c w + distortion B w < t*w.length) :
    H B c ≤ (t:EReal) := by
  obtain ⟨D,r⟩ := repair g p e h
  apply H_le.mpr
  intro ε pe b lt
  obtain ⟨j,pj,q⟩ := large_rep D pe n
  obtain ⟨v,d,_,ub⟩ := r (repeatWord w j)
  have p' : 0 < (repeatWord w j).length := by
    rw [repeat_length]; exact Nat.mul_pos (List.length_pos_iff.mpr n) pj
  have pl : (repeatWord w j).length ≤ (repeatWord w j ++ v).length := by simp
  have ln := p'.trans_le pl
  refine ⟨_,List.length_pos_iff.mp ln,d.trans (q.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast pl) pe.le)),?_⟩
  apply lt_trans _ (mul_lt_mul_of_pos_right lt (by exact_mod_cast ln))
  rw [cost_append,cost_rep,List.length_append,Nat.cast_add,repeat_length,Nat.cast_mul]
  linarith [d_rep g w j,mul_lt_mul_of_pos_left u (show 0 < (j:ℝ) by positivity),
    d_nn g (repeatWord w j ++ v)]

variable [NeZero m]

theorem H_forced (g : unimod B) (b : K B c < H B c) :
    H B c = ↑(log (L (scale B c))) := by
  apply (L_le_H g c).eq_or_lt.elim Eq.symm
  intro l
  obtain ⟨t,u,v⟩ := EReal.exists_between_coe_real (max_lt b l)
  obtain ⟨k,p⟩ := max_lt_iff.mp u
  obtain ⟨n,δ,a,d,h⟩ := shortens_of_K g k
  have f := (Real.log_lt_iff_lt_exp (L_pos g c)).mp (EReal.coe_lt_coe_iff.mp p)
  obtain ⟨w,ne,e⟩ := (L_iff eucl_norm (Real.exp_pos _)).mp f
  rw [scaled_op g,← Real.exp_nat_mul,mul_comm (w.length:ℝ),Real.exp_lt_exp] at e
  exact (v.not_ge (H_of_word g a d h ne e)).elim

theorem strict_iff (g : unimod B) (c : Vec m) :
    F (scale B c) < L (scale B c) ↔ K B c < H B c := by
  constructor
  · intro f
    rw [strict_K g f,strict_H g f]
    exact EReal.coe_lt_coe (Real.log_lt_log (F_pos g c) f)
  intro b
  have a := (F_le_K g c).trans_lt b
  rw [H_forced g b] at a
  exact (Real.log_lt_log_iff (F_pos g c) (L_pos g c)).mp (EReal.coe_lt_coe_iff.mp a)

theorem exists_strict (g : unimod B) : (∃ c, F (scale B c) < L (scale B c)) ↔ F B < 1 := by
  constructor
  · rintro ⟨c,b⟩
    obtain ⟨t,u,_⟩ := EReal.exists_between_coe_real ((strict_iff g c).mp b)
    exact contracts_of_K g u
  intro f
  refine ⟨fun _ => 0,?_⟩
  have e : scale B (fun _ => 0) = B := by ext1; simp [scale]
  rw [e]
  exact f.trans_le (unimod_L g)

end Plane

theorem prove_costCriterion :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ((∃ c, F (scale B c) < L (scale B c)) ↔ F B < 1) ∧
    ∀ c : Fin m → ℝ,
      IsGreatest (Kdir B c '' {x | eucl x = 1}) (K B c) ∧
      (F (scale B c) < L (scale B c) ↔ K B c < H B c) ∧
      (F (scale B c) < L (scale B c) →
        K B c = ↑(Real.log (F (scale B c))) ∧ H B c = ↑(Real.log (L (scale B c)))) := by
  intro m hm B g
  let : NeZero m := ⟨hm.ne'⟩
  exact ⟨Plane.exists_strict g,fun c => ⟨Plane.K_max g c,Plane.strict_iff g c,
    fun s => ⟨Plane.strict_K g s,Plane.strict_H g s⟩⟩⟩

end FeedbackProof
end
