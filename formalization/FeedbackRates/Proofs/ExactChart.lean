module

public import FeedbackRates.Proofs.AffineEndpoint
public import FeedbackRates.Proofs.ThreeChart

/-!
# Exact rational evaluation of the triangular normal form

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Three
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {T : X → Family 2 3}

def ExactTriple (T : X → Family 2 3) := ∀ i j k, Exact (fun x => T x i j k)

theorem exact_read : ExactTriple (pairAt 3) :=
  fun i j k => Exact.rat (ccell Computable.id (const i.val) (const j.val) (const k.val))

namespace ExactTriple

variable (c : ExactTriple T)
include c

theorem perm (σ : Equiv.Perm (Fin 2)) : ExactTriple (fun x => T x ∘ σ) :=
  fun i => c (σ i)

theorem reverse : ExactTriple (fun x => reversePair (T x)) := by
  intro i j k
  have h : (fun x => reversePair (T x) i j k) = (fun x => T x (1-i) (2-k) (2-j)) := by
    funext x
    fin_cases j <;> fin_cases k <;> rfl
  rw [h]
  exact c _ _ _

theorem orient : ExactTriple (fun x => oriented (T x)) := by
  intro i j k
  have h := Exact.choose ((c 0 1 1).eq (c 0 0 0)) (c.reverse i j k) (c i j k)
  unfold oriented
  convert h using 1
  funext x
  by_cases e : T x 0 1 1 = T x 0 0 0 <;> simp [e]

theorem cross : ComputablePred (fun x => crossing (exterior (T x))) := by
  change ComputablePred fun x => |T x 0 0 0| > max |T x 1 0 0| |T x 0 2 2| ∧
    |T x 1 2 2| > max |T x 0 2 2| |T x 1 0 0|
  simp only [gt_iff_lt,max_lt_iff]
  exact Eff.and (Eff.and ((c _ _ _).abs.lt (c _ _ _).abs) ((c _ _ _).abs.lt (c _ _ _).abs))
    (Eff.and ((c _ _ _).abs.lt (c _ _ _).abs) ((c _ _ _).abs.lt (c _ _ _).abs))

theorem norm (i j k) : Exact (fun x => normEntry (T x) i j k) :=
  (c i j k).div (c i 2 2)

theorem shear_exact : Exact (fun x => shear (T x)) :=
  (c.norm 0 0 1).div ((c.norm 0 0 0).sub (c.norm 0 1 1))

theorem translate_exact : Exact (fun x => translate (T x)) :=
  Exact.choose ((c.norm 0 1 1).eq Exact.one)
    ((c.norm 1 1 2).div ((c.norm 1 1 1).sub Exact.one))
    ((c.norm 0 1 2).div ((c.norm 0 1 1).sub Exact.one))

theorem move_exact : Exact (fun x => move (T x)) :=
  ((c.norm 0 0 2).add (c.shear_exact.mul (c.norm 0 1 2))).div ((c.norm 0 0 0).sub Exact.one)

theorem exactC : Exact (fun x => C (T x)) :=
  (c.norm 0 1 2).add ((Exact.one.sub (c.norm 0 1 1)).mul c.translate_exact)

theorem exactD : Exact (fun x => D (T x)) :=
  (c.norm 1 1 2).add ((Exact.one.sub (c.norm 1 1 1)).mul c.translate_exact)

theorem exactU : Exact (fun x => U (T x)) :=
  (c.norm 1 0 1).add (((c.norm 1 1 1).sub (c.norm 1 0 0)).mul c.shear_exact)

theorem exactV : Exact (fun x => V (T x)) :=
  (((c.norm 1 0 2).add (c.shear_exact.mul (c.norm 1 1 2))).add
    ((Exact.one.sub (c.norm 1 0 0)).mul c.move_exact)).sub (c.exactU.mul c.translate_exact)

theorem ready_test (irr : Endpoint.Irrationality) (h : ∀ x, H x → Ready (T x)) :
    decides H fun x => F (T x) < L (T x) := by
  have t := c.orient
  apply (Endpoint.chart_decision (D := H) irr (t.norm 0 0 0) (t.norm 1 0 0)
    (t.norm 0 1 1) (t.norm 1 1 1) t.exactC t.exactD t.exactU t.exactV
    (fun x hx => (h x hx).orient.good (h x hx).free)).iff
  intro x hx
  have z := h x hx
  exact (ordered_gain z (enter z.orient z.free)).symm

end ExactTriple

end Three
end FeedbackProof
end
