module

public import FeedbackRates.Proofs.BandOrder

/-!
# Restrictions to congruence subgroups and their translates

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

abbrev Copies (ι κ : Type) := κ → Coords ι ℤ

def layer (ι κ : Type) (D n : ℕ) : AddSubgroup (Copies ι κ) where
  carrier := {u | ∀ a i, (n:ℤ) ∣ u a i * D}
  zero_mem' := by intro a i; simp
  add_mem' := by
    intro u v p h a i
    simp only [Pi.add_apply,add_mul]
    exact dvd_add (p a i) (h a i)
  neg_mem' := by
    intro u p a i
    simp only [Pi.neg_apply,neg_mul]
    exact dvd_neg.mpr (p a i)

def level (ι κ : Type) (n : ℕ) := layer ι κ 1 n

theorem level_mem (n : ℕ) (u : Copies ι κ) : u ∈ level ι κ n ↔ ∀ a i, (n:ℤ) ∣ u a i := by
  change (∀ a i, (n:ℤ) ∣ u a i * (1:ℕ)) ↔ _
  simp

theorem level_le (N : ℕ) (D : ℕ) : level ι κ N ≤ layer ι κ D N :=
  fun _ hu a i => dvd_mul_of_dvd_left ((level_mem _ _).mp hu a i) _

theorem level_mono (w : n ∣ N) : level ι κ N ≤ level ι κ n :=
  fun _ hu => (level_mem _ _).mpr fun a i =>
    dvd_trans (by exact_mod_cast w) ((level_mem _ _).mp hu a i)

namespace Shape
variable (q : Shape ι) [Fintype ι]

theorem value_add (u v : Coords ι R) (x : ι → R) :
    q.value (u+v) x = q.value u x + q.value v x := by
  simp only [value,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem value_neg (u : Coords ι R) (x : ι → R) : q.value (-u) x = -q.value u x := by
  simp [value,Finset.sum_neg_distrib]
  ring

def test (κ : Type) (h : ι → ℤ) (n : ℕ) : AddSubgroup (Copies ι κ) where
  carrier := {u | ∀ a, (n:ℤ) ∣ q.value (u a) h}
  zero_mem' := by intro a; simp [value]
  add_mem' := by
    intro u v p h' a
    rw [Pi.add_apply,q.value_add]
    exact dvd_add (p a) (h' a)
  neg_mem' := by
    intro u p a
    rw [Pi.neg_apply,q.value_neg]
    exact dvd_neg.mpr (p a)

theorem test_mono (h : ι → ℤ) (w : n ∣ N) :
    q.test κ h N ≤ q.test κ h n :=
  fun _ hu a => dvd_trans (by exact_mod_cast w) (hu a)

theorem le_test (h : ι → ℤ) (n : ℕ) : level ι κ n ≤ q.test κ h n := by
  intro u hu a
  have l := (level_mem _ _).mp hu a
  exact dvd_add (dvd_add (l _) (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (l _) _))
    (dvd_mul_of_dvd_left (l _) _)

theorem test_zero (n : ℕ) (u : Copies ι κ) : u ∈ q.test κ 0 n ↔ ∀ a, (n:ℤ) ∣ u a none := by
  change (∀ a, (n:ℤ) ∣ q.value (u a) 0) ↔ _
  simp [value,quad]

variable [DecidableEq ι]

theorem joint (D n : ℕ) :
    (⨅ j, q.test κ (q.atSample D j) n) ≤ layer ι κ (D^2) n := by
  intro u hu a i
  have l (j : Slot ι) : (n:ℤ) ∣ q.table D (u a) j := (AddSubgroup.mem_iInf.mp hu j) a
  let w : Coords ι (ZMod n) := fun j => ↑(u a j)
  have h : q.table D w = 0 := by
    ext j
    have b := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (q.table D (u a) j) n).mpr (by
      rw [sub_zero]; exact l j)
    simpa [table,value,quad,atSample,w] using b.symm
  have c := q.recover D w h i
  have e := (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (u a i * ↑(D^2:ℕ)) n).mp (by
    simpa [w] using c.symm)
  simpa using e

end Shape

end Kummer
end FeedbackProof
end
