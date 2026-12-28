module

public import FeedbackRates.Proofs.Endpoints

/-!
# Commuting products have polynomially many scalar classes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d}

theorem prod_permute (h : ∀ i j, Commute (A i) (A j)) {v w : Word m} (e : List.Perm v w) :
    prod A v = prod A w := by
  unfold prod
  apply ((List.reverse_perm _).trans ((e.map A).trans (List.reverse_perm _).symm)).prod_eq'
  apply List.pairwise_of_forall_mem_list
  intro B hb C hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
  exact h i j

theorem commuting_classes [NeZero m] [NeZero d] (p : 0 < L A)
    (h : ∀ i j, Commute (A i) (A j)) (n : ℕ) : classes A n ≤ (n + 1)^m := by
  obtain ⟨rep,hrep⟩ := representatives p n
  let counts (S : Set (Mat d)) (i : Fin m) : Fin (n+1) := Fin.ofNat _ ((rep S).count i)
  have val (S) (hs : S ∈ classSet A n) (i) : (counts S i).val = (rep S).count i := by
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (List.count_le_length.trans (hrep S hs).1.le))
  rw [class_card,show (n+1)^m = (Finset.univ : Finset (Fin m → Fin (n+1))).card by simp]
  apply Finset.card_le_card_of_injOn counts (fun _ _ => Finset.mem_univ _)
  intro S hs T ht e
  have hp : List.Perm (rep S) (rep T) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [← val S hs,← val T ht,e]
  rw [(hrep S hs).2.1,(hrep T ht).2.1,prod_permute h hp]

theorem subexp_poly {f : ℕ → ℝ} {h : ℝ} (nneg : ∀ n, 0 ≤ f n)
    (lim : Tendsto (fun n => root n (f n)) atTop (𝓝 h))
    (b : ∀ n : ℕ, f n ≤ ((n:ℝ)+1)^m) : h ≤ 1 := by
  by_contra! gt
  obtain ⟨r,hr,rh⟩ := exists_between gt
  have pr := zero_lt_one.trans hr
  have small : Tendsto (fun n : ℕ => ((n:ℝ)+1)^m / r^n) atTop (𝓝 0) := by
    have t := ((tendsto_pow_const_div_const_pow_of_one_lt m hr).comp
      (tendsto_add_atTop_nat 1)).mul_const r
    rw [zero_mul] at t
    apply t.congr'
    filter_upwards with n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
  obtain ⟨n,u,v,w⟩ := ((lim.eventually_const_lt rh).and
    ((small.eventually_lt_const zero_lt_one).and (eventually_gt_atTop 0))).exists
  exact u.not_ge (((root_lt (nneg n) pr.le w).mpr
    ((b n).trans_lt ((div_lt_one (pow_pos pr n)).mp v))).le)

theorem commuting_rates [NeZero m] [NeZero d] (h : ∀ i j, Commute (A i) (A j)) :
    F A = L A := by
  apply (F_le_L A).eq_or_lt.elim id
  intro f
  have p := (F_nn A).trans_lt f
  have hd : 1 ≤ d := NeZero.pos d
  rcases hd.eq_or_lt with e|e
  · subst d
    exact scalar_equal _
  obtain ⟨a,_,t,_,_,_,_,_,b⟩ := prove_volumeBound m d (NeZero.pos _) e A p
  exact ((b f).2.not_ge (subexp_poly (m := m) (fun _ => Nat.cast_nonneg _) t
    (fun n => by exact_mod_cast commuting_classes p h n))).elim

end FeedbackProof
end
