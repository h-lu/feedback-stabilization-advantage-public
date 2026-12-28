module

public import FeedbackRates.Proofs.ConeRealization

/-!
# Irrational endpoint from the lattice cone and an auxiliary polynomial

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

theorem obstruction (h : seriesData a b r s) (u : Irrational (nu a b))
    (d : Clears a b r s D) : False := by
  let c := rate a b r s / 4
  have t := rate_pos h
  have p : 0 < c := by unfold c; positivity
  have l : 2*c < rate a b r s := by unfold c; linarith
  let H := height (nu a b) D
  let C := cap H c
  have z := height_pos h.freq d.pos
  have m : 1 ≤ C := cap_le z p
  have pc : 0 < C := zero_lt_one.trans_le m
  have pi := inv_pos.mpr pc
  have le : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ m
  let U n := (Pairing.walk h.freq u n).lo
  let V n := (Pairing.walk h.freq u n).hi
  have f (n) : Frame (nu a b) 1 (U n) (V n) := (Pairing.walk h.freq u n).frame
  obtain ⟨g,k⟩ := Pairing.grows h.freq u
  have e₁ := eventually_decay (slope_limit (U := U) (fun n => (f n).small) g) h l
  have e₂ := eventually_decay (slope_limit (U := V) (fun n => (f n).flip.small) k) h l
  have box : ∀ᶠ n in atTop, Pairing.sequence h.freq u n ∈ Icc C⁻¹ C ×ˢ Icc C⁻¹ C := by
    filter_upwards [e₁,e₂] with n v w
    exact d.uniform h u (f n) p v w
  apply Pairing.exclusion (b := C⁻¹*c/2) (c := rate a b r s) (H := C*H) h.freq u pi box
  intro y hy φ gφ kφ
  have e := gφ.eventually box
  have j : Journey a b r s c C⁻¹ (U ∘ φ) (V ∘ φ) :=
    ⟨h,fun n => f (φ n),g.comp gφ,k.comp gφ,p,l,pi,le,e.mono fun _ q => q.2.1⟩
  exact ⟨_,j.track hy.1.1 hy.2.1 kφ.fst_nhds kφ.snd_nhds,
    j.funded d u m (e.mono fun _ q => q.2.2),fun _ => rfl⟩

/-- The exceptional endpoint of a rational chart cannot be rational when
its logarithmic frequency is irrational. The proof also covers r = 1. -/
theorem endpoint (a b r s : ℚ) (h : seriesData a b r s) (u : Irrational (nu a b)) :
    Irrational (star a b r s) := by
  by_contra bad
  obtain ⟨D,d⟩ := clear_exists a b r s bad
  exact obstruction h u d

end Cone
end FeedbackProof
end
