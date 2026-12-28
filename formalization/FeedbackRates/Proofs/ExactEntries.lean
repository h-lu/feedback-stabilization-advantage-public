module

public import FeedbackRates.Proofs.ComputableLog
public import FeedbackRates.Proofs.Records

/-!
# Real-valued matrix expressions computed exactly by rationals

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

def Exact (v : X → ℝ) := ∃ a : X → ℚ, Computable a ∧ ∀ x, (a x:ℝ) = v x
def Entries (P : X → Mat 2) := ∀ i j, Exact fun x => P x i j

theorem Exact.const (q : ℚ) : Exact (fun _ : X => (q:ℝ)) := ⟨_,Computable.const q,fun _ => rfl⟩

theorem Exact.zero : Exact (fun _ : X => 0) := by simpa using Exact.const (X := X) 0
theorem Exact.one : Exact (fun _ : X => 1) := by simpa using Exact.const (X := X) 1
theorem Exact.two : Exact (fun _ : X => 2) := by simpa using Exact.const (X := X) 2

theorem Exact.rat (ha : Computable a) : Exact fun x => (a x:ℝ) := ⟨a,ha,fun _ => rfl⟩

theorem Exact.both (h : Exact v) : Both D v := by
  obtain ⟨a,ha,e⟩ := h
  rw [← show (fun x => (a x:ℝ)) = v from funext e]
  exact rational_both ha

theorem Exact.add (h : Exact v) (k : Exact w) : Exact fun x => v x + w x := by
  obtain ⟨a,c,e⟩ := h
  obtain ⟨b,d,f⟩ := k
  exact ⟨_,qAdd c d,fun _ => by simp [e,f]⟩

theorem Exact.mul (h : Exact v) (k : Exact w) : Exact fun x => v x * w x := by
  obtain ⟨a,c,e⟩ := h
  obtain ⟨b,d,f⟩ := k
  exact ⟨_,qMul c d,fun _ => by simp [e,f]⟩

theorem Exact.sq (h : Exact v) : Exact fun x => v x ^ 2 := by
  simp only [_root_.sq]
  exact h.mul h

theorem Exact.div (h : Exact v) (k : Exact w) : Exact fun x => v x / w x := by
  obtain ⟨a,c,e⟩ := h
  obtain ⟨b,d,f⟩ := k
  exact ⟨_,qDiv c d,fun _ => by simp [e,f]⟩

theorem Exact.sub (h : Exact v) (k : Exact w) : Exact fun x => v x - w x := by
  obtain ⟨a,c,e⟩ := h
  obtain ⟨b,d,f⟩ := k
  exact ⟨_,qSub c d,fun _ => by simp [e,f]⟩

theorem Exact.neg (h : Exact v) : Exact fun x => -v x := by
  obtain ⟨a,c,e⟩ := h
  exact ⟨_,qNeg c,fun _ => by simp [e]⟩

theorem Exact.abs (h : Exact v) : Exact fun x => |v x| := by
  obtain ⟨a,c,e⟩ := h
  exact ⟨_,qAbs c,fun _ => by simp [e]⟩

theorem Exact.choose [DecidablePred p] (b : ComputablePred p) (h : Exact v) (k : Exact w) :
    Exact fun x => if p x then v x else w x := by
  obtain ⟨a,c,e⟩ := h
  obtain ⟨d,u,f⟩ := k
  exact ⟨_,Eff.choose b c u,fun _ => by simp [apply_ite Rat.cast,e,f]⟩

theorem Exact.lt (h : Exact v) (k : Exact w) : ComputablePred fun x => v x < w x := by
  obtain ⟨a,c,e⟩ := h
  obtain ⟨b,d,f⟩ := k
  exact (qLt c d).of_eq fun x => by rw [← e,← f,Rat.cast_lt]

theorem Exact.le (h : Exact v) (k : Exact w) : ComputablePred fun x => v x ≤ w x :=
  (k.lt h).not.of_eq fun _ => not_lt

theorem Exact.eq (h : Exact v) (k : Exact w) : ComputablePred fun x => v x = w x :=
  (Eff.and (h.le k) (k.le h)).of_eq fun _ => le_antisymm_iff.symm

variable {P Q : X → Mat 2}

theorem Entries.mul (h : Entries P) (k : Entries Q) : Entries fun x => P x * Q x := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((h _ _).mul (k _ _)).add ((h _ _).mul (k _ _))

theorem Entries.transpose (h : Entries P) : Entries fun x => (P x).transpose :=
  fun i j => h j i

theorem Entries.det (h : Entries P) : Exact fun x => (P x).det := by
  simp only [Matrix.det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

theorem Entries.metric (h : Entries P) : Entries fun x => ellipticMetric (P x) := by
  intro i j
  apply Exact.mul (Exact.choose ((h 1 0).lt Exact.zero) Exact.one.neg Exact.one)
  fin_cases i <;> fin_cases j
  · exact Exact.two.mul (h 1 0)
  · exact (h _ _).sub (h _ _)
  · exact (h _ _).sub (h _ _)
  exact Exact.two.neg.mul (h 0 1)

theorem read_pair {z : X → Input} (h : Computable z) (i : Fin 2) :
    Entries fun x => plane (z x) i := fun j l =>
  Exact.rat (ccell h (const i.val) (const j.val) (const l.val))

theorem plane_rational (z : Input) : rational (plane z) :=
  fun i j l => ⟨cell z i j l,rfl⟩

end Eff
end FeedbackProof
end
