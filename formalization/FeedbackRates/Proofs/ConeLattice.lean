module

public import FeedbackRates.Proofs.ConeOrbit

/-!
# Unimodular coordinates for the strip between a rational ray and an irrational line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

def off (x : ℝ) (i : Point) : ℝ := (i.1:ℝ)*x-i.2

def coord (σ : ℝ) (A : Beam) (i : Point) : ℝ :=
  σ*((A.q:ℝ)*i.2 - A.p*i.1)

def wedge (x σ : ℝ) (A : Beam) (i : Point) :=
  0 < coord σ A i ∧ 0 < σ * off x i

theorem as_nat (t : Zval x) (p : 0 ≤ x) : ∃ i : ℕ, (i:ℝ) = x := by
  obtain ⟨z,rfl⟩ := t
  refine ⟨z.toNat,?_⟩
  have v : 0 ≤ z := by exact_mod_cast p
  exact_mod_cast Int.toNat_of_nonneg v

theorem coord_whole (t : Zval σ) (A : Beam) (i : Point) : Zval (coord σ A i) := by
  simp only [coord,sub_eq_add_neg]
  exact t.mul (((Zval.nat _).mul (Zval.nat _)).add ((Zval.nat _).mul (Zval.nat _)).neg)

namespace Frame
variable (h : Frame x σ A B)
include h

theorem unit : σ*σ = 1 := by rcases h.sign with e|e <;> norm_num [e]

theorem whole : Zval σ := by rcases h.sign with e|e <;> simp [e]

theorem pair_left (i : Point) : coord (-σ) B (A.mix B i) = i.1 := by
  simp only [coord,Beam.mix,Nat.cast_add,Nat.cast_mul]
  calc
    _ = σ*A.det B*i.1 := by unfold Beam.det; ring
    _ = _ := by rw [h.det,h.unit,one_mul]

theorem pair_right (i : Point) : coord σ A (A.mix B i) = i.2 := by
  simp only [coord,Beam.mix,Nat.cast_add,Nat.cast_mul]
  calc
    _ = σ*A.det B*i.2 := by unfold Beam.det; ring
    _ = _ := by rw [h.det,h.unit,one_mul]

theorem mix_inj : Function.Injective (A.mix B) := by
  intro i j e
  apply Prod.ext
  · exact Nat.cast_injective (R := ℝ) (by rw [← h.pair_left i,e,h.pair_left])
  exact Nat.cast_injective (R := ℝ) (by rw [← h.pair_right i,e,h.pair_right])

theorem recover_q (i : Point) :
    (A.q:ℝ)*coord (-σ) B i + B.q*coord σ A i = i.1 := by
  calc
    _ = σ*A.det B*i.1 := by unfold Beam.det coord; ring
    _ = _ := by rw [h.det,h.unit,one_mul]

theorem recover_p (i : Point) :
    (A.p:ℝ)*coord (-σ) B i + B.p*coord σ A i = i.2 := by
  calc
    _ = σ*A.det B*i.2 := by unfold Beam.det coord; ring
    _ = _ := by rw [h.det,h.unit,one_mul]

theorem difference (i : Point) :
    σ * off x i = coord (-σ) B i * A.magnitude x - coord σ A i * B.magnitude x := by
  rw [off,← h.recover_q i,← h.recover_p i,h.mag,h.flip.mag]
  unfold Beam.err
  ring

theorem wedge_mix (i : Point) : wedge x σ A (A.mix B i) ↔ insideCone (A.tilt B x) i := by
  rw [wedge,h.difference,h.pair_left,h.pair_right,insideCone,Beam.tilt,← mul_div_assoc,
    lt_div_iff₀ h.flip.positive,sub_pos,Nat.cast_pos]

theorem contains (w : wedge x σ A i) : i ∈ Set.range (A.mix B) := by
  have e := w.2
  rw [h.difference,sub_pos] at e
  have g := pos_of_mul_pos_left ((mul_pos w.1 h.flip.positive).trans e) h.positive.le
  obtain ⟨u,t⟩ := as_nat (coord_whole h.whole.neg B i) g.le
  obtain ⟨v,r⟩ := as_nat (coord_whole h.whole A i) w.1.le
  refine ⟨(u,v),Prod.ext (Nat.cast_injective (R := ℝ) ?_) (Nat.cast_injective (R := ℝ) ?_)⟩
  · simpa only [Beam.mix,Nat.cast_add,Nat.cast_mul,t,r] using (show
      (A.q:ℝ)*coord (-σ) B i + B.q*coord σ A i = i.1 from h.recover_q i)
  simpa only [Beam.mix,Nat.cast_add,Nat.cast_mul,t,r] using h.recover_p i

end Frame

end Cone
end FeedbackProof
end
