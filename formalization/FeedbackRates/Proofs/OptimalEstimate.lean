module

public import FeedbackRates.Proofs.FixedOpen

/-!
# A sharp absolute error bound from the fixed-rate promise

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Direct
open Block
variable {A : Family m d} {B : Family m k} {P : Mat d} {Q : Mat k} {x : Vec d} {y : Vec k} {s : ℝ}

open Eff

theorem separate {e : ℝ} (hm : 2 ≤ m) (h : e < ((m:ℝ)-1)/2) :
    ∃ c, admissible m c ∧ 1 + 2*e < 1 / (c:ℝ) := by
  have a : 1 < (m:ℝ) := by exact_mod_cast (by omega : 1 < m)
  obtain ⟨u,g,w⟩ := exists_rat_btwn (max_lt a (show 1 + 2*e < (m:ℝ) by linarith))
  have p : 1 < u := by exact_mod_cast (max_lt_iff.mp g).1
  have pu := zero_lt_one.trans p
  refine ⟨1/u,⟨one_div_lt_one_div_of_lt pu (by exact_mod_cast w),
    (div_lt_iff₀ pu).mpr (by simpa)⟩,?_⟩
  simpa using (max_lt_iff.mp g).2

theorem distinguish {e : ℝ} {c : ℚ} {g : Input →. ℕ} (hc : c < 1)
    (h : 1 + 2*e < 1 / (c:ℝ)) (a : achieves m d g e) :
    decides (fixedPromise m d c) (fast c) := by
  obtain ⟨t,u,v⟩ := exists_rat_btwn (show 1 + e < 1/(c:ℝ)-e by linarith)
  let test (q : ℕ) := decide (t < rat q)
  have ht : Computable test := (qLt (Computable.const t) comp_rat).decide
  refine ⟨_,a.1.map (g := fun _ => test) (ht.comp Computable.snd),?_⟩
  intro z b
  obtain ⟨q,j,r⟩ := a.2 z b.1 b.2.1
  refine ⟨_,Part.mem_map test j,?_⟩
  unfold test
  rw [decide_eq_true_eq,← Rat.cast_lt (K := ℝ)]
  rw [b.2.1,abs_le] at r
  rcases b.2.2 with s|s
  · rw [s] at r
    exact iff_of_true (by linarith) s
  rw [s,div_one] at r
  have w : (c:ℝ) < 1 := by exact_mod_cast hc
  exact iff_of_false (by linarith) (fun x => w.ne ((show F (read z) = c from x).symm.trans s))

theorem midpoint (hm : 2 ≤ m) (d : ℕ) :
    ∃ q, rat q = ((m:ℚ)+1)/2 ∧ achieves m d (fun _ => Part.some q) (((m:ℝ)-1)/2) := by
  let q := ((m:ℚ)+1)/2
  refine ⟨pack q,pack_spec q,Partrec.some.comp (Computable.const _),?_⟩
  intro z p r
  have b := (prove_strictEndpoint _ _ p.1.1 p.1.2.1 (read z)).2.1 (r.symm ▸ zero_lt_one)
  have w := b.2.2 (p.2.1.symm ▸ hm)
  have h : (z.1:ℝ) = m := congrArg Nat.cast p.2.1
  rw [h] at w
  refine ⟨_,Part.mem_some _,?_⟩
  rw [pack_spec,abs_le]
  dsimp only [q]
  push_cast
  constructor <;> linarith [b.2.1]

end Direct

open Direct

theorem prove_optimalError :
  ∃ D : ℕ, 0 < D ∧ ∀ (d m : ℕ), D ≤ d → 2 ≤ m →
    let E := ((m : ℝ) - 1) / 2
    IsLeast {e | ∃ g, achieves m d g e} E ∧
      ∃ q : ℕ, rat q = ((m : ℚ) + 1) / 2 ∧ achieves m d (fun _ => Part.some q) E := by
  obtain ⟨D,p,b⟩ := prove_fixedL
  refine ⟨D,p,fun d m hd hm => ?_⟩
  obtain ⟨q,r,w⟩ := midpoint hm d
  refine ⟨⟨⟨_,w⟩,?_⟩,q,r,w⟩
  rintro e ⟨g,s⟩
  by_contra! a
  obtain ⟨c,t,j⟩ := separate hm a
  exact ((b d m hd hm).2 c t).2.1 (distinguish t.2 j s)

end FeedbackProof
end
