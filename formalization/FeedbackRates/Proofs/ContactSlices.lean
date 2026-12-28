module

public import FeedbackRates.Proofs.ContactWindow
public import FeedbackRates.Proofs.PatchFibers

/-!
# Reconstructing the coefficient array from ordinary moments

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


theorem split {a b x y : ι → Fin T} (h : Function.Injective fun i => (a i,b i,x i,y i))
    (z : ∀ j < T, ∀ k < T, ∀ r < T, ∀ s < T,
      ∑ i, c i * (a i:ℝ)^j * (b i:ℝ)^k * (x i:ℝ)^r * (y i:ℝ)^s = 0) :
    c = 0 := by
  funext i
  let restrict (d : ι → Fin T) (v : ι → ℝ) (m : ι) := if d i = d m then v m else 0
  have zy (j) (l : j < T) (k) (u : k < T) (r) (p : r < T) :
      ∑ m, restrict y c m * (a m:ℝ)^j * (b m:ℝ)^k * (x m:ℝ)^r = 0 := by
    simpa only [restrict,ite_mul,zero_mul] using fiber_zero (a:=y)
      (c:=fun m => c m * (a m:ℝ)^j * (b m:ℝ)^k * (x m:ℝ)^r) (z j l k u r p) (y i)
  have zx (j) (l : j < T) (k) (u : k < T) :
      ∑ m, restrict x (restrict y c) m * (a m:ℝ)^j * (b m:ℝ)^k = 0 := by
    simpa only [restrict,ite_mul,zero_mul] using fiber_zero (a:=x)
      (c:=fun m => restrict y c m * (a m:ℝ)^j * (b m:ℝ)^k) (zy j l k u) (x i)
  have zb (j) (l : j < T) :
      ∑ m, restrict b (restrict x (restrict y c)) m * (a m:ℝ)^j = 0 := by
    simpa only [restrict,ite_mul,zero_mul] using fiber_zero (a:=b)
      (c:=fun m => restrict x (restrict y c) m * (a m:ℝ)^j) (zx j l) (b i)
  have za := fiber_zero (a:=a) (c:=restrict b (restrict x (restrict y c))) zb (a i)
  rw [Finset.sum_eq_single i] at za
  · simpa [restrict] using za
  · intro m _ k
    simp only [restrict]
    split_ifs with p q v w
    · exact False.elim (k (h (by simp [p,q,v,w])).symm)
    all_goals rfl
  simp

theorem all_powers {c : Point n → ℝ}
    (h : depth (lattice n) c L (side n)) (R : ℕ) :
    depth (lattice n) c L R := by
  intro e _ j x y
  let f (i : Point n) := c i * linear (lattice n i) x.val y.val ^ j.val
  have g (k) (l : k < side n) : ∑ i, f i * ((i 3).val:ℝ)^k = 0 := by
    refine Eq.trans ?_ (h k l j x y)
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f weight lattice
    ring
  have z : ∑ u : Fin (side n), (∑ i, if u = i 3 then f i else 0) * (u.val:ℝ)^e = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [fiber_zero (a:=fun i : Point n => i 3) g u, zero_mul]
  simp only [Finset.sum_mul,ite_mul,zero_mul] at z
  rw [Finset.sum_comm] at z
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at z
  refine Eq.trans ?_ z
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f weight lattice
  ring

end Contact
end LogMatrix.Patch
end FeedbackProof
end
