module

public import FeedbackRates.Proofs.QuadraticSamples

/-!
# Uniform fiber bound for quadratic sampling modulo arbitrary integers

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

variable {R : Type} [CommRing R]

namespace Shape
variable (q : Shape ι) [DecidableEq ι]

variable [NeZero n]

def carry (p : 0 < D) (x : ZMod n) : Fin D :=
  ⟨x.val*D/n,(Nat.div_lt_iff_lt_mul (NeZero.pos _)).2 (by
    rw [mul_comm D]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) p)⟩

theorem carry_inj (p : 0 < D) {x y : ZMod n}
    (h : x * D = y * D) (c : carry p x = carry p y) : x = y := by
  have r : x.val * D % n = y.val * D % n := by
    rw [← ZMod.val_natCast,← ZMod.val_natCast,Nat.cast_mul,Nat.cast_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,h]
  have d : x.val * D / n = y.val * D / n := congrArg Fin.val c
  apply ZMod.val_injective n
  apply Nat.mul_right_cancel p
  rw [← Nat.mod_add_div (x.val*D) n,← Nat.mod_add_div (y.val*D) n,r,d]

variable [Fintype ι]

def extras (p : 0 < D) (u : Coords ι (ZMod n)) : Fin (D^2) × (ι → Fin D) :=
  (carry (pow_pos p _) (u (some none)),fun i => carry p (u (some (some i))))

theorem joint_injective (p : 0 < D) {u v : Coords ι (ZMod n)}
    (l : q.table D u = q.table D v) (e : extras p u = extras p v) : u = v := by
  have b : u none = v none := by
    simpa [table,value,at_zero,quad] using congrFun l none
  have a : u (some none) = v (some none) := by
    apply carry_inj (pow_pos p 2) _ (congrArg Prod.fst e)
    simpa only [Nat.cast_pow,l] using (q.unscale D u).symm.trans
      (by rw [l]; exact q.unscale D v)
  ext i
  rcases i with _|(_|j)
  · exact b
  · exact a
  apply carry_inj p _ (congrFun (congrArg Prod.snd e) j)
  have h := congrFun l (some (some j))
  simp only [table,value,at_single,b,a,add_left_cancel_iff,add_right_cancel_iff] at h
  simpa [Pi.single_apply,mul_ite] using h

theorem fiber_bound (p : 0 < D) (S : Finset (Coords ι (ZMod n))) (v : Coords ι (ZMod n)) :
    (S.filter (fun u => q.table D u = v)).card ≤ D^(Fintype.card ι+2) := by
  refine le_trans (Finset.card_le_card_of_injOn (extras p) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ?_) ?_
  · intro u hu w hw hw'
    exact q.joint_injective p ((Finset.mem_filter.mp hu).2.trans
      (Finset.mem_filter.mp hw).2.symm) hw'
  simp [pow_add,mul_comm]

theorem projection_bound (p : 0 < D) (S : Finset (Coords ι (ZMod n))) :
    S.card ≤ D^(Fintype.card ι+2) * ∏ j, (S.image (fun u => q.table D u j)).card := by
  rw [← Fintype.card_piFinset]
  apply Finset.card_le_mul_card_image_of_maps_to (f:= q.table D)
  · exact fun u hu => Fintype.mem_piFinset.2 (fun _ => Finset.mem_image_of_mem _ hu)
  exact fun v _ => q.fiber_bound p S v

end Shape

end Kummer
end FeedbackProof
end
