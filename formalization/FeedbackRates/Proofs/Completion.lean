module

public import FeedbackRates.Proofs.Recurrence

/-!
# Completing fixed words without changing a limiting diagonal ratio

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

theorem single_ratio (h : upper A) (a b : Fin d) {i : Fin 2} (e : ∀ j ∈ w, j = i) :
    ratio A a b w = ratio A a b [i] ^ w.length := by
  have u : w = repeatWord [i] w.length := by
    rw [repeatWord,List.flatten_replicate_singleton,List.eq_replicate_length]
    exact e
  exact (congrArg (ratio A a b) u).trans (multiplicity h _ _ _ _).2.1

theorem occurs (z : Data A a b X Y l x) (i : Fin 2) : 0 < X.count i ∨ 0 < Y.count i := by
  rw [List.count_pos_iff,List.count_pos_iff]
  by_contra! n
  let j : Fin 2 := if i=0 then 1 else 0
  have f (k : Fin 2) (e : k ≠ i) : k = j := by unfold j; split <;> omega
  have g := single_ratio (w := X) z.tri a b (i := j) fun k m => f k (by rintro rfl; exact n.1 m)
  have u := single_ratio (w := Y) z.tri a b (i := j) fun k m => f k (by rintro rfl; exact n.2 m)
  have h := (z.high.trans_le (le_abs_self _))
  have l : |ratio A a b Y| < 1 := by rw [abs_of_pos z.pos]; exact z.low
  rw [g,abs_pow] at h
  rw [u,abs_pow] at l
  rcases le_total |ratio A a b [j]| 1 with k|k
  · exact h.not_ge (pow_le_one₀ (abs_nonneg _) k)
  exact l.not_ge (one_le_pow₀ k)

theorem permute (h : upper A) (a b : Fin d) (e : w.Perm v) :
    ratio A a b w = ratio A a b v ∧ factor A b w = factor A b v := by
  have g (i : Fin d) : prod A w i i = prod A v i i := by
    rw [diagonal_prod h,diagonal_prod h]
    exact (e.map _).prod_eq
  simp only [ratio,factor,g,e.length_eq,and_self]

theorem count_word (w : Word 2) (n : ℕ) (i) : (repeatWord w n).count i = n * w.count i := by
  simp [repeatWord,List.count_flatten,List.sum_replicate]

theorem complete_ratio {u v : ℕ → ℕ} (z : Data A a b X Y l x) (t : Times A a b X Y u v)
    (w : Word 2) :
    ∃ R : ℕ → Word 2,
    Tendsto (fun n => ratio A a b w * ratio A a b (R n)) atTop (𝓝 1) ∧
    Tendsto (fun n => factor A b w * factor A b (R n)) atTop (𝓝 1) := by
  let W (n) := repeatWord Y (v n) ++ repeatWord X (u n)
  choose R m using fun n => prescribe (fun i => (W n).count i - w.count i)
  have enough (i) : ∀ᶠ n in atTop, w.count i ≤ (W n).count i := by
    filter_upwards [t.left.eventually (eventually_ge_atTop (w.count i)),
      t.right.eventually (eventually_ge_atTop (w.count i))] with n l r
    rw [show W n = _ from rfl,List.count_append,count_word,count_word]
    rcases occurs z i with x|y
    · exact (l.trans (Nat.le_mul_of_pos_right _ x)).trans (Nat.le_add_left _ _)
    exact (r.trans (Nat.le_mul_of_pos_right _ y)).trans (Nat.le_add_right _ _)
  have eq : ∀ᶠ n in atTop, (W n).Perm (R n ++ w) := by
    filter_upwards [eventually_all.mpr enough] with n g
    rw [List.perm_iff_count]
    intro i
    conv => rhs; rw [List.count_append,m,Nat.sub_add_cancel (g i)]
  refine ⟨R,t.back.congr' ?_,t.size.congr' ?_⟩
  · filter_upwards [eq] with n h
    have e := (permute z.tri a b h).1
    rwa [show W n = _ from rfl,ratio_append z.tri,ratio_append z.tri,
      (multiplicity z.tri _ _ _ _).2.1,(multiplicity z.tri _ _ _ _).2.1] at e
  filter_upwards [eq] with n h
  have e := (permute z.tri a b h).2
  rwa [show W n = _ from rfl,factor_append z.tri,factor_append z.tri,
    (multiplicity z.tri a _ _ _).2.2,(multiplicity z.tri a _ _ _).2.2] at e

end Couple
end FeedbackProof
end
