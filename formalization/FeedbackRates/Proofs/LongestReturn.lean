module

public import FeedbackRates.Proofs.TileGrowth

/-!
# The longest matching word gives the exact open-loop rate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Kit
variable (K : Kit k)

def unboundedLengths (e : ℕ) := ∀ n, ∃ w ∈ K.sol e, n ≤ w.length

theorem unbounded {P : ℕ → ℕ → Prop} (h : K.represents P) {e : ℕ} (a : ∀ n, P e n) :
    K.unboundedLengths e := by
  obtain ⟨f,b,l⟩ := h e
  intro n
  obtain ⟨w,g,rfl⟩ := b.surjOn (a n)
  exact ⟨w,g,l w⟩

theorem cap {e n : ℕ} (b : n ∈ insert 1 (List.length '' K.sol e)) :
    L (K.A e) ≤ root (n+1) 2 := by
  obtain ⟨w,rfl,h⟩ := K.realizing _ b
  simpa [h,A,system] using Meter.upper_bound (plus (K.M e)) K.f K.g w

theorem longest {e n : ℕ} (h : IsGreatest (insert 1 (List.length '' K.sol e)) n) :
    L (K.A e) = root (n+1) 2 := by
  have hn : 1 ≤ n := h.2 (mem_insert _ _)
  exact le_antisymm (K.cap h.1)
    ((prove_returnBounds _ _ _ _ (integral_plus (K.integral_M e)) K.int_f K.int_g K.fg).2.2
      n hn (K.bound e n hn (fun w a => h.2 (Or.inr ⟨w,a,rfl⟩))))

theorem one {e : ℕ} (p : K.unboundedLengths e) : L (K.A e) = 1 := by
  apply le_antisymm _ ((K.feedback e).ge.trans (F_le_L _))
  by_contra! b
  obtain ⟨n,t⟩ := pow_unbounded_of_one_lt (2:ℝ) b
  obtain ⟨w,g,l⟩ := p n
  have a := K.cap (e := e) (n := w.length) (Or.inr ⟨w,g,rfl⟩)
  have u := (root_lt (by norm_num : (0:ℝ) ≤ 2) (L_nn (K.A e))
    (Nat.succ_pos w.length)).mpr (t.trans_le (pow_le_pow_right₀ b.le (l.trans (Nat.le_succ _))))
  exact u.not_ge a

theorem finite {e : ℕ} (h : K.represents accepts) (b : ¬ total e) :
    ∃ n, IsGreatest (insert 1 (List.length '' K.sol e)) n := by
  unfold total at b
  push Not at b
  obtain ⟨l,p⟩ := b
  obtain ⟨f,g,_⟩ := h e
  have a : (K.sol e).Finite := Set.Finite.of_injOn
    (t := Iic l) (fun w hw => show f w ≤ l from le_of_not_gt (fun lt => p (g.mapsTo hw l lt)))
    g.injOn (finite_Iic l)
  obtain ⟨n,i,s⟩ := ((a.image List.length).insert 1).exists_maximal ⟨1,mem_insert _ _⟩
  exact ⟨n,i,fun j hj => (le_total j n).elim id (s hj)⟩

theorem total_lengths (h : K.represents accepts) (e : ℕ) :
    total e ↔ K.unboundedLengths e := by
  refine ⟨fun t => K.unbounded h (fun _ l _ => t l),fun u => ?_⟩
  by_contra p
  obtain ⟨n,g⟩ := K.finite h p
  obtain ⟨w,a,l⟩ := u (n+1)
  exact (Nat.not_succ_le_self n) (l.trans (g.2 (Or.inr ⟨w,a,rfl⟩)))

theorem total_iff (h : K.represents accepts) (e : ℕ) :
    total e ↔ L (K.A e) = 1 := by
  refine ⟨fun p => K.one ((K.total_lengths h e).mp p),fun p => ?_⟩
  by_contra b
  obtain ⟨n,g⟩ := K.finite h b
  have a := pow_root (a := (2:ℝ)) (by norm_num) (Nat.succ_pos n)
  rw [← K.longest g,p,one_pow] at a
  norm_num at a

theorem halts (h : K.represents (fun e _ => halt e)) (e : ℕ) :
    (halt e → L (K.A e) = 1) ∧ (¬ halt e → L (K.A e) = Real.sqrt 2) := by
  refine ⟨fun p => K.one (K.unbounded h (fun _ => p)),fun b => ?_⟩
  obtain ⟨f,g,_⟩ := h e
  have a : K.sol e = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h' => b (g.mapsTo h')
  have l : IsGreatest (insert 1 (List.length '' K.sol e)) 1 := by
    rw [a,image_empty,insert_empty_eq]
    exact isGreatest_singleton
  rw [K.longest l,root,Real.sqrt_eq_rpow]
  norm_num

end Kit

end Hist
end FeedbackProof
end
