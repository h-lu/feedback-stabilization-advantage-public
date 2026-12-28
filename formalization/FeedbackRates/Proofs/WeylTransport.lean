module

public import FeedbackRates.Proofs.WeylCoarse

/-!
# Full rank detection of the coarse Galois mark at every higher level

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

theorem power_transfer (g : G) (n : ℕ) (s : A) : (power n s).map g = power n (g s) := by
  simp only [power,Matrix.diagonal_map (map_zero g),map_pow]

theorem cyclic_transfer (g : G) (n : ℕ) (z w : A) :
    (cyclic n z w).map g = cyclic n (g z) (g w) := by
  apply Matrix.ext
  intro i j
  simp only [cyclic,Matrix.map_apply,of_apply,map_sum,map_div₀,map_pow,map_mul,map_inv₀,
    map_natCast]

theorem commute_transfer (g : G) (n : ℕ) (z w s : A) :
    (commute n z w s).map g = commute n (g z) (g w) (g s) := by
  simp only [commute,Matrix.map_mul,cyclic_transfer,power_transfer,map_inv₀]

theorem transported (u : IsPrimitiveRoot z N) (p : 0 < N) (e : n*k=N)
    {v : ι → A} (b : marked n t v) (a : marked N t r) (g : G) (i : ι) :
    (commute N z (r i) (z^k)).map g =
      g (v i) • carry N k (g z) (r i^N) := by
  have y := u.map_of_injective g.injective
  obtain ⟨q,hq⟩ := (a i).1.2.2
  have l : k ≤ N := Nat.le_of_dvd p ⟨n,by rw [← e,mul_comm]⟩
  rw [commute_transfer,map_pow,carry_formula y p ((map_ne_zero_iff g g.injective).mpr (a i).1.1) l,
    ← map_pow,← map_pow,hq,map_ratCast,marked_coherent p e b a]

/-- With a common cyclotomic image the two observations are equal or differ by
an invertible matrix, according to just the marks at level n. -/
theorem detects (u : IsPrimitiveRoot z N) (p : 0 < N) (e : n*k=N)
    {v : ι → A} (b : marked n t v) (a : marked N t r) {f g : G} (same : g z = f z) (i : ι) :
    ((commute N z (r i) (z^k)).map g - (commute N z (r i) (z^k)).map f).rank =
      if g (v i) = f (v i) then 0 else N := by
  rw [transported u p e b a,transported u p e b a,same,← sub_smul]
  split
  · rename_i h
    rw [h,sub_self,zero_smul,Matrix.rank_zero]
  rename_i h
  exact carry_rank (u.map_of_injective f.injective) p
    (pow_ne_zero N (a i).1.1) (sub_ne_zero.mpr h) k

theorem detects_residue (u : IsPrimitiveRoot z N) (p : 0 < N) (e : n*k=N)
    {v : ι → A} (b : marked n t v) (a : marked N t r) {f g : G} (same : g z = f z)
    {h j : ι → ℕ} (hg : sends N r h g) (hf : sends N r j f) (i : ι) :
    ((commute N z (r i) (z^k)).map g - (commute N z (r i) (z^k)).map f).rank =
      if h i % n = j i % n then 0 else N := by
  have y := (restriction p (show n ∣ N from ⟨k,e.symm⟩) b a hg).2 i
  have y' := (restriction p (show n ∣ N from ⟨k,e.symm⟩) b a hf).2 i
  have l : 0 < n := Nat.pos_of_dvd_of_pos ⟨k,e.symm⟩ p
  have z := is_primitive l
  have nz : (v i:ℂ) ≠ 0 := by rw [(b i).2]; simp
  have s : g (v i) = f (v i) ↔ h i % n = j i % n := by
    rw [← Subtype.val_inj,y,y',mul_left_inj' nz]
    have e (a : ℕ) : primitive n ^ (a%n) = primitive n ^ a := by
      simpa only [← z.eq_orderOf] using pow_mod_orderOf (primitive n) a
    rw [← e (h i),← e (j i)]
    exact ⟨z.pow_inj (Nat.mod_lt _ l) (Nat.mod_lt _ l),congrArg _⟩
  rw [detects u p e b a same,if_congr s rfl rfl]

end Weyl

end Clock

end Kummer
end FeedbackProof
end
