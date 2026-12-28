module

public import FeedbackRates.Proofs.HistoryCompiler
public import FeedbackRates.Proofs.BinaryRecord

/-!
# Fixed integer slices and the binary recoding of their varying entry

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Eff Hist

structure Slice (m d : ℕ) where
  A : Family m d
  u : Slot m d
  amount : ℕ → ℕ
  comp : Computable amount
  entries : integral A
  uniform : ∀ t : ℝ, Function.Injective (put A u t) ∧ F (put A u t) = 1

namespace Slice
variable (J : Slice m d)

def B (e : ℕ) := put J.A J.u (J.amount e)

def code (e : ℕ) := posInt (J.amount e)

theorem ccode : Computable J.code := cposInt.comp J.comp

theorem int_eq (e : ℕ) : put J.A J.u (integer (J.code e)) = J.B e := by
  simp [B,code]

theorem int_B (e : ℕ) : integral (J.B e) := integral_put J.entries _ (Zval.nat _)

theorem feedback (e : ℕ) : F (J.B e) = 1 := (J.uniform _).2

include J in
theorem pos_m : 0 < m := Nat.zero_lt_of_lt J.u.1.isLt

include J in
theorem pos_d : 0 < d := Nat.zero_lt_of_lt J.u.2.1.isLt

theorem records :
    ∃ f : ℕ → Input, Computable f ∧ ∀ e, presents (J.B e) (f e) := by
  obtain ⟨f,c,p⟩ := entry_record J.pos_m J.pos_d (int_rat J.entries) J.u (Exact.nat J.comp)
  exact ⟨f,c,fun e => p e (J.uniform _).1⟩

theorem integer_one {e : ℕ} {z} (h : presents (J.B e) z) : integerOne m d z :=
  ⟨same_shape h,same_integral h (J.int_B _),(same_rates h).1.trans (J.feedback _)⟩

theorem on_slice {e : ℕ} {z} (h : presents (J.B e) z) : intSlice J.A J.u z :=
  ⟨integer (J.code e),by rwa [J.int_eq]⟩

section
variable (I : Slice (k+2) d) (q : Fin (k+1)) (hq : I.u.1 = q.castSucc)

include hq in
theorem bit_put (t : ℝ) : prefixPair (put I.A I.u t) =
    put (prefixPair I.A) (leafSlot q I.u.2.1 I.u.2.2) t := by
  have e : I.u = (q.castSucc,I.u.2.1,I.u.2.2) := by rw [← hq]
  exact (congrArg (fun u => prefixPair (put I.A u t)) e).trans (Bits.leaf _ _ _ _ _)

def binary (hk : 0 < k) (h : I.u.1 = q.castSucc) : Slice 2 ((k+1)*d) where
  A := prefixPair I.A
  u := leafSlot q I.u.2.1 I.u.2.2
  amount := I.amount
  comp := I.comp
  entries := Bits.integral_pair I.entries
  uniform t := by
    let : NeZero d := ⟨I.pos_d.ne'⟩
    rw [← I.bit_put q h]
    exact ⟨Bits.inject hk I.pos_d _,Bits.feedback (I.uniform _).2⟩

theorem binary_B (hk : 0 < k) (h : I.u.1 = q.castSucc) (e : ℕ) :
    (I.binary q hk h).B e = prefixPair (I.B e) := (I.bit_put q h _).symm

theorem binary_L (hk : 0 < k) (h : I.u.1 = q.castSucc) (e : ℕ) :
    root (k+1) (L (I.B e)) ≤ L ((I.binary q hk h).B e) ∧
    (L (I.B e) = 1 ↔ L ((I.binary q hk h).B e) = 1) := by
  let : NeZero d := ⟨I.pos_d.ne'⟩
  rw [I.binary_B q hk h]
  exact (Bits.rates (I.feedback e)).2

end

end Slice

namespace Hist.Kit
variable (K : Kit k)

def slice : Slice (k+1+3) 5 where
  A := K.A 0
  u := K.ia
  amount := K.amount
  comp := K.camount
  entries := K.integral_A _
  uniform := K.vary_any

def branch : Fin (k+2+1) := Fin.castAdd 2 (Fin.castAdd 1 K.r)

def binary : Slice 2 ((k+2+1)*5) :=
  Slice.binary (k := k+2) K.slice K.branch (by omega) rfl

theorem given (e : ℕ) : K.slice.B e = K.A e := (K.set_amount _).symm

theorem lower (e : ℕ) :
    root (k+2+1) (L (K.A e)) ≤ L (K.binary.B e) ∧
    (L (K.A e) = 1 ↔ L (K.binary.B e) = 1) := by
  rw [← K.given]
  exact Slice.binary_L (k := k+2) K.slice K.branch (by omega) rfl e

end Hist.Kit

end FeedbackProof
end
