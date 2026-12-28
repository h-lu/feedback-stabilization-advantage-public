module

public import FeedbackRates.Proofs.Approach

/-!
# Integral products and simultaneous annihilation of columns

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

def lattice (x : Vec d) := ∀ j, ∃ n : ℤ, x j = n

theorem lattice_step {M : Mat d} {x : Vec d}
    (h : ∀ j l, ∃ n : ℤ, M j l = n) (b : lattice x) : lattice (M.mulVec x) := by
  intro j
  choose f hf using h j
  unfold lattice at b
  choose g hg using b
  exact ⟨∑ i, f i * g i, by simp [Matrix.mulVec,dotProduct,hf,hg]⟩

theorem lattice_prod {A : Family m d} {x : Vec d}
    (h : integral A) (b : lattice x) (w : Word m) : lattice ((prod A w).mulVec x) := by
  induction w generalizing x with
  | nil => simpa
  | cons i w ih =>
    rw [prod_cons,← Matrix.mulVec_mulVec]
    exact ih (lattice_step (h i) b)

theorem small_lattice {x : Vec d} (b : lattice x) (s : ‖x‖ < 1) : x = 0 := by
  ext j
  have lt := (coord_pi x j).trans_lt s
  obtain ⟨n,hn⟩ := b j
  rw [hn] at lt ⊢
  have z : |n| < 1 := by exact_mod_cast lt
  rw [abs_lt] at z
  simp [show n = 0 by omega]

theorem kills [NeZero m] [NeZero d] {A : Family m d} (h : integral A) (f : F A < 1)
    {x : Vec d} (b : lattice x) : ∃ w, (prod A w).mulVec x = 0 := by
  obtain ⟨σ,lim⟩ := (F_decay pi_norm zero_lt_one).mp f x
  obtain ⟨n,hn⟩ := (Tendsto.eventually_lt_const zero_lt_one lim).exists
  exact ⟨_,small_lattice (lattice_prod h b (first σ n)) (by simpa using hn)⟩

theorem kills_set [NeZero m] [NeZero d] {A : Family m d} (h : integral A) (f : F A < 1)
    (s : Finset (Fin d)) : ∃ w, ∀ i ∈ s, (prod A w).mulVec (axis i) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w,b⟩ := ih
    have a : lattice (axis i) := fun j => ⟨if j=i then 1 else 0, by simp [axis,Pi.single_apply]⟩
    obtain ⟨v,hv⟩ := kills h f (lattice_prod h a w)
    refine ⟨w ++ v,fun j hj => ?_⟩
    rw [prod_act]
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact hv
    rw [b _ mem,Matrix.mulVec_zero]


theorem prove_integralBoundary :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, integral A →
    (F A < 1 ↔ ∃ w : Word m, w ≠ [] ∧ prod A w = 0) ∧ (L A = 1 → F A = 1) := by
  intro m d hm hd A h
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  have z (f : F A < 1) : ∃ w : Word m, w ≠ [] ∧ prod A w = 0 := by
    obtain ⟨w,b⟩ := kills_set h f Finset.univ
    have eq : prod A w = 0 := by
      ext i j
      simpa [axis,Matrix.mulVec_single_one] using congrFun (b j (Finset.mem_univ _)) i
    exact ⟨w,fun e => one_ne_zero (by rw [e,prod_nil] at eq; exact eq),eq⟩
  refine ⟨⟨z,fun hw => (zero_word hw).1.trans_lt zero_lt_one⟩,fun l => ?_⟩
  exact ((F_le_L A).trans l.le).eq_or_lt.elim id
    (fun lt => (zero_ne_one ((zero_word (z lt)).2.symm.trans l)).elim)

end FeedbackProof
end
