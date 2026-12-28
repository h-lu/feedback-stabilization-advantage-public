module

public import FeedbackRates.Proofs.RotorGrid

/-!
# An integral test with four independent shift coordinates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

def slot (q : Shape ι) : Four ι := ![q.a, q.c, q.d, q.b]

def interval (b : ℕ) := Finset.Icc (-(2:ℤ)*b) (2*b)

def shifts (b p : ℕ) : Finset (Four ℤ) :=
  (Fintype.piFinset (fun _ : Fin 4 => interval b)).filter (fun j => ¬ (p:ℤ) ∣ j 0)

def test (b p : ℕ) (x : Four ℂ) :=
  ∏ j ∈ shifts b p, translatedForm grid j x

theorem cross_ne [Fintype ι] (q : Shape ι) (u : LinearIndependent ℚ t)
    (j : Four ℤ) (v : j 0 ≠ 0) :
    grid.cross (fun s => (j s:ℝ)) (t ∘ slot q) ≠ 0 := by
  classical
  intro h
  let y : ι → ℚ := fun i =>
    (if i = q.b then (j 0:ℚ) else 0) + (if i = q.a then (j 3:ℚ) else 0)
      - (if i = q.d then (j 1:ℚ) else 0) - (if i = q.c then (j 2:ℚ) else 0)
  have a : ∑ i, y i • t i = 0 := by
    simp [y,add_smul,sub_smul,ite_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Rat.smul_def]
    simpa [Shape.cross,grid,slot] using h
  have w := Fintype.linearIndependent_iff.mp u y a q.b
  simp [y,q.ab.symm,q.bd,q.bc] at w
  exact v w

theorem shifted_ne [Fintype ι] (q : Shape ι) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) (j : Four ℤ) (v : j 0 ≠ 0) :
    translatedForm grid j (normalized (t ∘ slot q)) ≠ 0 := by
  have w : grid.quad (t ∘ slot q) = 0 := e
  have h : translatedForm grid j (normalized (t ∘ slot q)) =
      grid.quad (lifted (t ∘ slot q) (-j)) := by
    unfold translatedForm
    congr 1
    funext s
    simp [lifted,sub_eq_add_neg,add_comm]
  rw [h]
  intro a
  have d := translate_real grid w (-j)
  rw [a,Complex.zero_re,eq_comm] at d
  have f : grid.quad (-j) = 0 := by exact_mod_cast d
  have l := translate_polar grid w f
  rw [a,norm_zero,eq_div_iff (norm_ne_zero_iff.mpr theta_ne),zero_mul,
    eq_comm,abs_eq_zero] at l
  exact cross_ne q u (-j) (by simp [v]) l

theorem test_ne [Fintype ι] (q : Shape ι) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) (b p : ℕ) : test b p (normalized (t ∘ slot q)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j h
  apply shifted_ne q u e
  exact fun a => (Finset.mem_filter.mp h).2 (a.symm ▸ dvd_zero _)

theorem test_eq (q : Shape ι) (e : q.quad t = 0) (j : Four ℤ)
    (a : ∀ i, j i ∈ interval b) (h : ¬ (p:ℤ) ∣ j 0) :
    test b p (lifted (t ∘ slot q) j) = 0 := by
  refine Finset.prod_eq_zero (i:=j) (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr a,h⟩) ?_
  have v : grid.quad (t ∘ slot q) = 0 := e
  unfold translatedForm
  simp only [lifted,Pi.add_apply,add_sub_cancel_left,Shape.normalized_quad,v,
    Complex.ofReal_zero,zero_div]

def parts (P : Piece) : Four ℤ[X] := ![P.left, P.low, P.high, P.right]

theorem pieces (b p : ℕ) : ∃ (τ : Type) (_ : Fintype τ) (P : τ → Four ℤ[X]),
    ∀ x : Four ℂ, test b p x = ∑ i, ∏ s, (lift (P i s)).eval (x s) := by
  obtain ⟨τ,f,P,h⟩ := splitForm.product grid (shifts b p)
  refine ⟨τ,f,parts ∘ P,fun x => ?_⟩
  refine (h x).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.prod_univ_four,grid,parts,Sieve.value]
  ring

end Kummer.Clock.Rotor
end FeedbackProof
end
