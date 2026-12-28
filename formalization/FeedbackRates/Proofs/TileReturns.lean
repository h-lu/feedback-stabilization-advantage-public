module

public import FeedbackRates.Proofs.MeterEntries
public import FeedbackRates.Proofs.TileScalar

/-!
# The one free entry in the order-five return family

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

def f : Vec 4 := Fin.append K.u ![1]
def g : Vec 4 := Fin.append K.v ![2]

def ordinary (M : Family k 3) :=
  extend (fun i => (4 : ℝ) • M i) (fun _ (_ : Fin 1) => 1)
def double (_ : Fin 1) := (2 : ℝ) • (1 : Mat 4)
def plus (M : Family k 3) := Fin.append (ordinary M) double
def system (M : Family k 3) := meter (plus M) K.f K.g
def A (e : ℕ) := K.system (K.M e)

theorem fg : dotProduct K.g K.f = 1 := by
  change ∑ i : Fin (3+1), Fin.append K.v ![2] i * Fin.append K.u ![1] i = (1 : ℝ)
  rw [Fin.sum_univ_add]
  simpa [dotProduct] using (show dotProduct K.v K.u + 2*1 = 1 by rw [K.dot]; norm_num)

theorem iu : lattice K.u := by
  intro i
  change Zval _
  fin_cases i <;> simp [u]

theorem iv : lattice K.v := by
  intro i
  change Zval _
  fin_cases i <;> simp [v]

theorem int_f : lattice K.f := by
  intro i
  change Fin (3+1) at i
  induction i using Fin.addCases with
  | left i => simpa [f] using K.iu i
  | right i => simpa [f,Zval] using Zval.one

theorem int_g : lattice K.g := by
  intro i
  change Fin (3+1) at i
  induction i using Fin.addCases with
  | left i => simpa [g] using K.iv i
  | right i => simpa [g,Zval] using Zval.two

theorem integral_M (e : ℕ) : integral (K.M e) := by
  intro i j l
  change Zval _
  fin_cases j <;> fin_cases l <;> simp [M,tileMatrices]

theorem integral_plus {M : Family k 3} (h : integral M) : integral (plus M) := by
  apply integral_append (integral_extend (integral_smul h Zval.four) (fun _ _ => Zval.one))
  intro i j l
  change Zval _
  simp [double,Matrix.one_apply]

theorem integral_A (e : ℕ) : integral (K.A e) :=
  Meter.integer_meter (integral_plus (K.integral_M e)) K.int_f K.int_g

theorem inj_plus {M : Family k 3} (h : Function.Injective M) :
    Function.Injective (plus M) := by
  apply append_inj
  · apply Block.injective_extend
    intro i j p
    apply h
    ext u v
    simpa using congrArg (fun P : Mat 3 => P u v) p
  · exact Function.injective_of_subsingleton _
  intro i j a
  have p := congrArg (fun P : Mat 4 => P 3 3) a
  change (1:ℝ) = 2 * (1 : Mat 4) 3 3 at p
  norm_num at p

theorem injective_system {M : Family k 3} (h : Function.Injective M) :
    Function.Injective (K.system M) := Meter.injective_meter (inj_plus h) (by rfl) _

theorem injective_A (e : ℕ) : Function.Injective (K.A e) :=
  K.injective_system (K.injM e)

theorem feedback (e : ℕ) : F (K.A e) = 1 := Meter.feedback _ K.fg

def ia : Slot (k+1+3) 5 :=
  (Fin.castAdd 3 (Fin.castAdd 1 K.r),1,2)

theorem fill_system (t : ℝ) : K.system (K.varying t) = put (K.A 0) K.ia (4*t) := by
  unfold system varying plus ordinary meter
  rw [put_smul,put_extend,put_append,put_extend,put_append]
  rfl

theorem vary_any (t : ℝ) :
    Function.Injective (put (K.A 0) K.ia t) ∧ F (put (K.A 0) K.ia t) = 1 := by
  have p := K.fill_system (t/4)
  rw [show 4*(t/4) = t by ring] at p
  rw [← p]
  exact ⟨K.injective_system (K.distinct _),Meter.feedback _ K.fg⟩

def amount (e : ℕ) := 4*K.initial e

theorem camount : Computable K.amount := Eff.natMul (Computable.const _) K.cinit

theorem set_amount (e : ℕ) :
    K.A e = put (K.A 0) K.ia (K.amount e) := by
  rw [A,K.set_initial,K.fill_system,amount,Nat.cast_mul,Nat.cast_ofNat]

end Kit

end Hist
end FeedbackProof
end
