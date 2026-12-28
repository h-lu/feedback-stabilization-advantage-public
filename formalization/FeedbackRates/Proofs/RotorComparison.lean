module

public import FeedbackRates.Proofs.RotorInverse

/-!
# High rank at the base embedding and low approximate rank at moved embeddings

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

variable [Fintype κ] {w : Four A} {x : Four ℝ} {P : κ → Four ℤ[X]}
variable {F : Four (Layout N n b d)}

structure Prepared (n N b p L : ℕ) (x : Four ℝ) (z : A) (w : Four A)
    (P : κ → Four ℤ[X]) (E δ : ℝ) : Prop where
  pn : 0 < n
  pb : 0 < b
  size : N = n*b
  root : (z:ℂ) = primitive N
  logs : marked b x w
  nz : ∀ s, x s ≠ 0
  rep : expands P b p
  ready : ∀ i s, Ready b (x s) E L (P i s)
  bounds : ∀ s, good n b (x s) E δ
  pos : 1 ≤ E
  number : (Fintype.card κ:ℝ) ≤ E

namespace Prepared

variable {H : Prepared n N b p L x z w P E δ}

include H in
theorem positive : 0 < N := H.size.symm ▸ Nat.mul_pos H.pn H.pb

theorem compare (H : Prepared n N b p L x z w P E δ) (f : tracked F x z w g)
    (t : 0 ≤ ε)
    (tail : ∀ u : ℂ, ‖u‖ ≤ radius δ → ‖regular u - partialSum k u‖ ≤ E*ε) :
    small (conjugate (probe4 N n z w P) g - stage F x P Finset.univ)
      (4*cost N d (k+L) δ) (4*(E^11*ε)) := by
  rw [start f]
  simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    stages F H.pn H.positive H.size H.bounds H.nz H.ready (zero_le_one.trans H.pos)
      t H.number tail Finset.univ

theorem lower (H : Prepared n N b p L x z w P E δ)
    (t : 0 ≤ ε)
    (tail : ∀ u : ℂ, ‖u‖ ≤ radius δ → ‖regular u - partialSum k u‖ ≤ E*ε)
    (gap : (N:ℝ)^4*((N:ℝ)^4*(E^4*(4*(E^11*ε)))) < ‖test b p (normalized x)‖) :
    N^4 ≤ (flatten (probe4 N n z w P)).rank + 4*cost N 1 (k+L) δ := by
  have f := straight_at H.pn H.size H.root H.logs
  let V (s : Fin 4) := conjugate (cyclic N z (w s)) 1
  let U (s : Fin 4) := conjugate (cyclic N z (w s)⁻¹) 1
  have l : stage (fun _ => straight N n b) x P Finset.univ =
      test b p (normalized x) • tensor V := by
    ext i j
    rw [finish f H.rep,Matrix.smul_apply,smul_eq_mul]
    simp [straight,lifted,tensor,V,show (fun _ : Fin 4 => (0:ℂ)) = 0 from rfl]
  have e := H.compare f t tail
  rw [l] at e
  have z' := zero_le_one.trans H.pos
  apply resolve e (by positivity) (U:=tensor U) _ _ gap
  · rw [tensor_mul,← tensor_one]
    congr 1
    funext s
    exact invert_at H.root H.positive (H.logs s).1.1 1
  exact tensor_bound fun s i j =>
    (inverse_bound H.positive H.root (longer H.pn H.size H.logs) 1 s i j).trans (H.bounds s).1

theorem upper (H : Prepared n N b p L x z w P E δ)
    (t : 0 ≤ ε)
    (tail : ∀ u : ℂ, ‖u‖ ≤ radius δ → ‖regular u - partialSum k u‖ ≤ E*ε)
    (q : grid.quad x = 0) (pd : 0 < d) (r : b = m*d) (ep : p ∣ m)
    (e : g z ^ d = z ^ d) (v : g (w 0 ^ (b/p)) ≠ w 0 ^ (b/p)) :
    small (conjugate (flatten (probe4 N n z w P)) g)
      (4*cost N d (k+L) δ) (4*(E^11*ε)) := by
  obtain ⟨c,s,_⟩ := label_exists H.positive H.root g
  obtain ⟨l,y⟩ := pick H.pb H.logs g
  have j : p ∣ b := by rw [r]; exact dvd_mul_of_dvd_left ep _
  obtain ⟨F,a,h⟩ := rotated H.pn H.pb H.positive H.size H.root H.logs (c:=c) s y e pd
    r ep (tag_moved H.pb j y 0 v)
  have o : stage F x P Finset.univ = 0 := by
    ext i j
    have xs : x ∘ slot grid = x := by funext s; fin_cases s <;> rfl
    have z₀ := test_eq grid (t:=x) q (fun s => (F s).offset (i s) (j s))
      (fun r => (F r).mem _ _) (h _ _)
    rw [xs] at z₀
    rw [finish a H.rep,z₀,zero_mul]
    rfl
  have z' := H.compare a t tail
  rw [o,sub_zero] at z'
  exact z'.map (enumerate N) (enumerate N)

end Prepared

end Kummer.Clock.Rotor
end FeedbackProof
end
