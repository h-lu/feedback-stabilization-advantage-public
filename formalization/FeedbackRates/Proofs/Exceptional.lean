module

public import FeedbackRates.Proofs.Special

/-!
# Independent translations at arbitrary exceptional levels

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K N : ℕ} {D R : ℝ}

/-- At each level, first choose the scale and the available set. Then realize
any independently prescribed translations by inserting words on the input side. -/
theorem assemble_levels (hr : 0 < R) (pd : 1 ≤ D)
    (Q : Fin N → Set ℝ → Prop) (L : Fin N → ℝ)
    (step : ∀ j s, s ∈ Icc 1 D → ∃ t ∈ Icc 1 D, ∃ Z, Q j Z ∧ realizes m K R s t (L j) Z) :
    ∃ (s : ℝ) (Z : Fin N → Set ℝ), R^N*s ∈ Icc 1 D ∧ (∀ j, Q j (Z j)) ∧
      ∀ z : Fin N → ℝ, (∀ j, z j ∈ Z j) →
        ∃ w : Word m, (∀ t, act K w t = s*t + ∑ j, (R^j.val)⁻¹*z j) ∧
          (w.length:ℝ) ≤ ∑ j, L j := by
  induction N with
  | zero =>
    exact ⟨1,Fin.elim0,by simpa using pd,fun j => Fin.elim0 j,fun _ _ => ⟨[],by simp⟩⟩
  | succ N ih =>
    obtain ⟨s,Z,hs,hZ,b⟩ := ih (fun j => Q j.castSucc) (fun j => L j.castSucc)
      (fun j => step j.castSucc)
    obtain ⟨t,ht,Y,hY,u⟩ := step (Fin.last N) _ hs
    refine ⟨t/R^(N+1),Fin.snoc Z Y,by rwa [mul_div_cancel₀ _ (by positivity)],?_,?_⟩
    · rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using And.intro hZ hY
    intro z hz
    rw [Fin.forall_fin_succ'] at hz
    simp only [Fin.snoc_castSucc,Fin.snoc_last] at hz
    obtain ⟨w,bw,lw⟩ := b (fun j => z j.castSucc) hz.1
    obtain ⟨v,lv,bv⟩ := u _ hz.2
    refine ⟨v ++ w,fun x => ?_,?_⟩
    · rw [act_append,bw,Fin.sum_univ_castSucc,Fin.val_last,pow_succ]
      have e : s*act K v x = (R^N)⁻¹*(t/R*x + z (Fin.last N)) := by
        rw [← bv,mul_assoc (R^N),inv_mul_cancel_left₀ (by positivity)]
      rw [e]
      simp only [Fin.val_castSucc,div_eq_mul_inv,mul_inv]
      ring
    rw [List.length_append,Nat.cast_add,Fin.sum_univ_castSucc,add_comm (v.length:ℝ)]
    exact add_le_add lw lv

theorem prove_exceptionalLevels :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    ∃ C R₀ : ℝ, 1 ≤ C ∧ 1 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ (N : ℕ) (E : Finset (Fin N)),
      ∃ (s : ℝ) (Z : Fin N → Set ℝ), 1 ≤ R^N * s ∧ R^N * s ≤ C ∧
        (∀ j, Z j ⊆ Icc (-C) C ∧ (j ∉ E → Z j = {0}) ∧
          (j ∈ E → net (Z j) (eta (exponent m K) R) R)) ∧
        ∀ z : Fin N → ℝ, (∀ j, z j ∈ Z j) →
          ∃ w : Word m, (∀ t, act K w t = s*t + ∑ j, (R^j.val)⁻¹ * z j) ∧
            (w.length : ℝ) ≤ N * (Real.log R / Real.log ((K : ℝ)/m) + C) + C * E.card * Real.log R := by
  intro m K hm hk h
  obtain ⟨D,C,pd,dc,ev⟩ := one_level hm hk (exponent_pos hm hk h) (exponent_identity hm hk h).2
  obtain ⟨R₀,e⟩ := eventually_atTop.mp (ev.and (eventually_ge_atTop 1))
  have pc := pd.trans dc
  refine ⟨C,R₀,pc,(e _ le_rfl).2,fun R r N E => ?_⟩
  obtain ⟨step,hR⟩ := e R r
  let cost := Real.log R / Real.log ((K:ℝ)/m) + C
  let L (j : Fin N) := cost + if j ∈ E then C*Real.log R else 0
  let Q (j : Fin N) (Z : Set ℝ) := Z ⊆ Icc (-C) C ∧ (j ∉ E → Z = {0}) ∧
    (j ∈ E → net Z (eta (exponent m K) R) R)
  have hstep (j : Fin N) (s : ℝ) (hs : s ∈ Icc 1 D) :
      ∃ t ∈ Icc 1 D, ∃ Z, Q j Z ∧ realizes m K R s t (L j) Z := by
    obtain ⟨t,ht,Z,sub,g,b,words⟩ := step s hs (j ∈ E)
    exact ⟨t,ht,Z,⟨sub,g,b⟩,by by_cases e : j ∈ E <;> simpa [L,cost,e] using words⟩
  obtain ⟨s,Z,hs,hZ,good⟩ := assemble_levels (zero_lt_one.trans_le hR) pd Q L hstep
  refine ⟨s,Z,hs.1,hs.2.trans dc,hZ,fun z hz => ?_⟩
  obtain ⟨w,b,c⟩ := good z hz
  refine ⟨w,b,c.trans_eq ?_⟩
  simp [L,Finset.sum_add_distrib,cost]
  ring

end FeedbackProof
end
