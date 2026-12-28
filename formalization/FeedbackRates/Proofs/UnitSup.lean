module

public import FeedbackRates.Proofs.Grid

/-!
# The determinant-normalized supremum over distinct rational modes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

theorem unit_lub (hm : 2 ≤ m) {P : Family m 2 → Prop}
    (strong : ∀ A, rational A → unimod A → L A = 1 → P A)
    (weak : ∀ A, P A → unimod A) :
    IsLUB (values m 2 P) (Real.sqrt m) := by
  let : NeZero m := ⟨by omega⟩
  have sp : 0 < Real.sqrt m := by positivity
  constructor
  · rintro _ ⟨A,_,h,p,rfl⟩
    have u := weak A h
    have pf := positive_F p
    rcases (F_le_L A).eq_or_lt with e|e
    · rw [← e,div_self pf.ne']
      exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ m by omega))
    have one := unimod_strict u e
    rw [one]
    apply (one_div_le pf sp).mpr
    rw [one_div]
    exact unimod_F u
  intro t b
  by_contra! lt
  let s := max t (Real.sqrt m/2)
  have ps : 0 < s := lt_max_of_lt_right (by positivity)
  have ss : s < Real.sqrt m := max_lt lt (by linarith)
  obtain ⟨A,i,q,h,e,w⟩ := Lift.rational_unit hm (one_div_lt_one_div_of_lt ps ss)
  have p := zero_lt_one.trans_eq e.symm
  have v : L A/F A ≤ t := b ⟨A,i,strong A q h e,p,rfl⟩
  rw [e] at v
  exact ((lt_one_div ps (positive_F p)).mpr w).not_ge (v.trans (le_max_left _ _))

theorem prove_planarSup :
  ∀ m : ℕ, 2 ≤ m →
    IsLUB (values m 2 unimod) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A)) (Real.sqrt m) ∧
    IsLUB (values m 2 (fun A => rational A ∧ unimod A ∧ L A = 1)) (Real.sqrt m) := by
  intro m hm
  exact ⟨unit_lub hm (fun _ _ h _ => h) (fun _ h => h),
    unit_lub hm (fun _ q h _ => ⟨q,h⟩) (fun _ h => h.2),
    unit_lub hm (fun _ q h e => ⟨q,h,e⟩) (fun _ h => h.2.1)⟩

end FeedbackProof
end
