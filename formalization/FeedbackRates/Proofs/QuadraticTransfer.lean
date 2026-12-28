module

public import FeedbackRates.Proofs.QuadraticTables

/-!
# Ranks of phases above a prescribed coarse Kummer translation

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

open Estimate Matrix

variable [Fintype ι] {x : ι → ℝ} {n m J : ℕ}


variable {H : Subgroup G} {C Y : ℝ}

def precision (C Y : ℝ) (m : ℕ) :=
  2*(2*(Y+exp 1*(4*C)) + log (2*((m:ℝ)^2+1)))

omit [Fintype ι] [DecidableEq ι] in
theorem precision_ok (c : 0 ≤ C) (y : 0 ≤ Y) (m : ℕ) : 0 ≤ precision C Y m := by
  have h : 0 ≤ log (2*((m:ℝ)^2+1)) := Real.log_nonneg (by nlinarith)
  unfold precision
  positivity

def weightTable (r : ι → A) (m : ℕ) :=
  radicalTable r (q.weights (m:=m) (J:=m))

def priceOf (Z : Matrix (Box m) (Box m) A) (x : ι → ℝ) (r : ι → A) (g : G) :=
  phaseRank Z (m^2) x r q.weights g

theorem weighted [H.FiniteIndex] (hc : Estimate.cost x C)
    (h : q.quad x = 0) (z : x q.a ≠ 0) (p : 0 < m) (e : marked (m^2) x r)
    (l : G ⧸ H) {Z : Matrix (Box m) (Box m) A} (y : controlled Z Y)
    (b : H.index * precision C Y m < k) :
    ∃ g : G, (g : G ⧸ H) = l ∧ (Z ⊙ q.weightTable r m).rank ≤ 2*(q.priceOf Z x r g * k) := by
  have v : (Z ⊙ q.weightTable r m).rank ≤ m^2 := by
    simpa [Box,sq] using (rank_le_card_width (Z ⊙ q.weightTable r m))
  have j := Real.log_le_log (by positivity : (0:ℝ) <
    2*(((Z ⊙ q.weightTable r m).rank:ℝ)+1))
    (by gcongr; exact_mod_cast v : 2*(((Z ⊙ q.weightTable r m).rank:ℝ)+1) ≤ 2*((m:ℝ)^2+1))
  have w := mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) H.index)
  obtain ⟨g,i,u⟩ := Estimate.favorable (δ:=1/2) (σ:=1) (D:=4) l y e (by positivity)
    (q.pair_identity h z) hc (by simpa only [sq] using q.weights_le (m:=m) (J:=m))
    (by norm_num) k (by
      rw [precision] at b
      unfold weightTable at w
      push_cast
      linarith)
  refine ⟨g,i,?_⟩
  change _ * ((Z ⊙ q.weightTable r m).rank:ℝ) ≤ ↑(q.priceOf Z x r g * k) at u
  exact_mod_cast (show ((Z ⊙ q.weightTable r m).rank:ℝ) ≤ 2*↑(q.priceOf Z x r g * k) by
    linarith)

theorem unweighted [H.FiniteIndex] (hc : Estimate.cost x C)
    (h : q.quad x = 0) (j : LinearIndependent ℚ x) (p : 0 < m)
    (e : marked (m^2) x r) (l : G ⧸ H) (b : H.index * precision C 0 m < k) :
    ∃ g : G, (g : G ⧸ H) = l ∧
      m^2 ≤ 2*((twistTable (m^2) x r (q.weights (m:=m) (J:=m)) g).rank * k) := by
  let Z : Matrix (Box m) (Box m) A := Matrix.of fun _ _ => 1
  have c : controlled Z 0 := by
    refine ⟨⟨1,by decide,by simp,fun _ _ => ?_⟩,?_⟩
    · simpa [Z] using (isIntegral_natCast (R:=ℤ) (B:=A) 1)
    intro g i j
    simp [conjugate,Z]
  obtain ⟨g,w,v⟩ := q.weighted hc h (j.ne_zero _) p e l c b
  have a : Z ⊙ q.weightTable r m = q.weightTable r m := by
    ext i j
    simp [Z]
  have f : conjugate Z g ⊙ twistTable (m^2) x r (q.weights (m:=m) (J:=m)) g =
      twistTable (m^2) x r (q.weights (m:=m) (J:=m)) g := by
    ext i j
    simp [conjugate,Z]
  rw [a,weightTable,q.ranked h j (by positivity) e,min_self,priceOf,phaseRank,f] at v
  exact ⟨g,w,v⟩

end Shape

end Kummer
end FeedbackProof
end
