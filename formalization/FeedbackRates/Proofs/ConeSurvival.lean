module

public import FeedbackRates.Proofs.ConeScaling

/-!
# A nonzero leading coefficient precludes an exponentially accurate relation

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
variable {s : ℕ → Datum} {a v b c H : ℝ} {P : Pattern D} {F : Poly}

namespace Track
variable (h : Track s a v b c)
include h

theorem survives (F : Coef) (u : Irrational a) (e : F ≠ 0)
    (r : regular F a ∨ ∀ᶠ n in atTop, (s n).slope = a) :
    ¬ Fast (fun n => (s n).q) (fun n => (s n).atC F) := by
  classical
  have w : ∃ k, moment F a k ≠ 0 ∧ ∀ᶠ n in atTop, ∀ j < k, moment F (s n).slope j = 0 := by
    rcases r with ⟨k,k',t⟩|g
    · exact ⟨k,k',Eventually.of_forall (fun _ j l => t j l _)⟩
    have z := exists_moment u e
    refine ⟨Nat.find z,Nat.find_spec z,?_⟩
    filter_upwards [g] with n hn
    intro j l
    rw [hn]
    exact not_not.mp (Nat.find_min z l)
  obtain ⟨k,g,t⟩ := w
  obtain ⟨τ,p,q⟩ := h.size
  have l := scale_lim h.slope h.tiny q k t
  intro f
  exact (div_ne_zero (mul_ne_zero g (pow_ne_zero _ p.ne'))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) (tendsto_nhds_unique l (f k))

theorem no_relation (u : Irrational a) (Npos : 0 < N)
    (g : Initial (wt 1 v) (expand P (sectionP a N)) i)
    (m : c * wt 1 v i < b * N)
    (r : regular ((expand P (sectionP a N)).coeff i) a ∨ ∀ᶠ n in atTop, (s n).slope = a) :
    ¬ (∀ᶠ n in atTop, (s n).atP P = 0) := by
  intro e
  have t := Fast.weaken (a := fun _ => b * N) (b := fun n => (s n).exponent i) h.grow
    (h.replace P u Npos) ((h.rate i).eventually (ge_mem_nhds m))
  apply h.survives _ u (Finsupp.mem_support_iff.mp g.mem) r
  apply ((Fast.zero (fun n => (s n).q)).sub (t.add (h.leading g))).congr
  filter_upwards [e] with n k
  rw [k]
  ring

end Track

end Cone
end FeedbackProof
end
