module

public import FeedbackRates.Proofs.ReturnPlane

/-!
# The two-critical-coordinate coupling criterion

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

variable [NeZero d]

theorem gain (c : Meet A a b p) (z : Data A a b X Y l x)
    (g : bothSigns (signs A a b l x)) : F A < L A := by
  by_contra! bnd
  obtain ⟨u,v,f⟩ := returns c z
  have h (j : ℕ) : 1 ≤ F (family A a b X u j) := by
    have e := (cancel a (pow_pos (zero_lt_one.trans z.high) (u j))).1
    exact (system_no_gap c.reg c.tri a b bnd).trans_eq (rates_change _ e).symm
  obtain ⟨M,⟨w,m⟩,cl,lb,stable⟩ := orbit h
  obtain ⟨y,ya,yb,t⟩ := pure z f cl stable
  have step (W : Word 2) := stable _ (fixed_realized z f.left W)
  have iterate (W : Word 2) (q : Vec d) (v : q ∈ M) (n : ℕ) :
      ((diagonalPart A a b W)^n).mulVec q ∈ M := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec]
      exact step W ih
  have nonzero (q) (v : q ∈ M) : q b ≠ 0 := by
    intro k
    have l := t [] q v
    rw [k,mul_zero,add_zero,zero_smul,add_zero] at l
    have p := mul_pos (scale_pos c.reg c.tri b Y) z.pos
    have a' := (tendsto_pow_atTop_nhds_zero_of_lt_one p.le (c.up z.pos z.low)).smul_const
      (q a • axis a)
    rw [zero_smul] at a'
    have b' : 1 ≤ ‖(0:Vec d)‖ := by
      apply ge_of_tendsto a'.norm
      exact Eventually.of_forall fun n => by
        have u := lb _ (iterate Y _ l n)
        rwa [Matrix.mulVec_smul,col_pow (project_first c.tri a b Y),smul_comm] at u
    simp at b'
    exact zero_lt_one.not_ge b'
  rw [z.sign_set] at g
  obtain ⟨⟨_,⟨N,rfl⟩,ng⟩,⟨_,⟨P,rfl⟩,pg⟩⟩ := g
  let C := max (pairing A a b l x P) (-pairing A a b l x N)*‖axis a‖ + ‖y‖
  have u' (n : ℕ) :
      ((diagonalPart A a b X)^n).mulVec w b = factor A b X ^ n * w b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,project_last c.reg c.tri z.lt,ih,pow_succ',mul_assoc]
  have sm := ((tendsto_pow_atTop_nhds_zero_of_lt_one (scale_pos c.reg c.tri b X).le
    (c.down z.high)).mul_const (w b)).abs.mul_const C
  rw [zero_mul,abs_zero,zero_mul] at sm
  obtain ⟨n,e⟩ := (sm.eventually (gt_mem_nhds zero_lt_one)).exists
  have a' := iterate X _ m n
  obtain ⟨r,k,d⟩ := reduce z.lt ya yb pg ng (by
    rintro s (rfl|rfl)
    · exact t P
    exact t N) a' (nonzero _ a')
  rw [u'] at d
  exact (d.trans_lt e).not_ge (lb _ k)

end Couple

theorem prove_coupling :
  ∀ (d : ℕ) (A : Family 2 d) (a b : Fin d), critical A a b →
    (∃ X Y l v, signData A a b X Y l v) ∧
    ∀ X Y l v, signData A a b X Y l v →
      (F A < L A ↔ bothSigns (signs A a b l v)) ∧
      ((∃ i, A i a a / A i b b < 0) →
        (F A < L A ↔ ∃ t ∈ signs A a b l v, t ≠ 0)) := by
  intro d A a b z
  let : NeZero d := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt)⟩
  obtain ⟨p,c⟩ := Couple.meet z
  refine ⟨c.existence,?_⟩
  intro X Y l v s
  have y := Couple.given c.reg c.tri c.lt s
  have e := Iff.intro (Couple.needs_sign c y) (Couple.gain c y)
  exact ⟨e,fun h => e.trans (y.negative h)⟩

end FeedbackProof
end
