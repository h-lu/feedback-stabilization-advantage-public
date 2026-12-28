module

public import FeedbackRates.Proofs.Bundles
public import FeedbackRates.Proofs.Payloads

/-!
# A planar instruction family with bounded amplification and room for the event alphabet

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

/-- One bundle contains a fixed number of plane operations. The amplification
bound determines the spacing between levels using the same instructions. -/
structure Bundle (m h : ℕ) (γ : ℝ) where
  n : ℕ
  l : ℕ
  p : ℕ
  D : Family n 2
  len : 2 ≤ l
  capacity : h+1 + (2*(p+1))*n ≤ m^(l-2)
  rat : rational D
  floor : ∀ w, 1 ≤ op (fun x => ‖x‖) (prod D w)
  growth : ∀ w, op (fun x => ‖x‖) (prod D w) ≤ (γ^p)^(w.length*l)
  feedback : ∀ x, ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∃ w : Word n, w.length = j ∧
    ‖(prod D w).mulVec x‖ ≤ C * (γ⁻¹)^(j*l)

variable {γ : ℝ} {s : ℕ}

theorem chunk_feedback [NeZero n] {D : Family n 2}
    (b : F D < 1 / γ^t) (s : ℕ) (x : Vec 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∃ w : Word (n^s), w.length = j ∧
      ‖(prod (chunk D s) w).mulVec x‖ ≤ C * (γ⁻¹)^(j*(t*s)) := by
  obtain ⟨z,⟨pz,hz⟩,C,pC,f⟩ := uniform_below pi_norm b
  obtain ⟨σ,g⟩ := f x
  refine ⟨C * ‖x‖,by positivity,fun j => ?_⟩
  obtain ⟨w,hw,e⟩ := chunk_onto D (first σ (j*s)) (length_first _ _)
  refine ⟨w,hw,?_⟩
  rw [e]
  apply (g (j*s)).trans
  calc
    _ ≤ C * (1/γ^t)^(j*s) * ‖x‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pz.le hz.le _) pC.le) (norm_nonneg _)
    _ = _ := by rw [one_div,← inv_pow,← pow_mul,show t*(j*s)=j*(t*s) by ring];ring

theorem chunk_growth {D : Family n 2}
    {R : ℝ} (hr : 1 ≤ R) (e : ∀ w, op (fun x => ‖x‖) (prod D w) ≤ R^w.length)
    (b : R < (γ^t)^p) (w : Word (n^s)) :
    op (fun x => ‖x‖) (prod (chunk D s) w) ≤ (γ^p)^(w.length*(t*s)) := by
  obtain ⟨v,g,f⟩ := chunk_all D w
  rw [f]
  apply (e _).trans
  rw [g]
  rw [pow_right_comm γ t] at b
  apply le_trans (pow_le_pow_left₀ (zero_le_one.trans hr) b.le _)
  rw [← pow_mul,show t*(w.length*s) = w.length*(t*s) by ring]

theorem exists_bundle (hm : 2 ≤ m) (h : ℕ) (a : 1 < γ) (b : γ < (m : ℝ)) :
    Nonempty (Bundle m h γ) := by
  obtain ⟨t,n,pt,an,gn,bn⟩ := between_powers a b
  have : NeZero n := ⟨by omega⟩
  obtain ⟨D,_,r,_,_,l,f⟩ := Direct.choose_triangular an
    (one_div_lt_one_div_of_lt (pow_pos (zero_lt_one.trans a) t) gn)
  obtain ⟨R,u,v⟩ := global_bound D pi_norm
  obtain ⟨p,p'⟩ := pow_unbounded_of_one_lt R (one_lt_pow₀ a pt.ne')
  obtain ⟨s,ps,c⟩ := room h (2*(p+1)) pt an bn (by omega)
  refine ⟨n^s,t*s,p,chunk D s,by nlinarith,c,rational_chunk r s,?_,
    chunk_growth u v p',chunk_feedback f s⟩
  intro w
  obtain ⟨y,_,e⟩ := chunk_all D w
  rw [e]
  simpa only [l,one_pow] using L_pow D pi_norm y

namespace Bundle

variable (B : Bundle m h γ)

abbrev Instr := Fin (h+1) ⊕ Fin (2*(B.p+1)) × Fin B.n
abbrev State := Prefix m (B.l-2)

theorem reader [NeZero m] (hm : 2 ≤ m) :
    ∃ U : Reader m B.State B.Instr, U.Good B.l := by
  obtain ⟨U,g⟩ := Prefix.capacity (I := B.Instr) (n := B.l-2) hm
    (by simpa [Instr] using B.capacity)
  rw [Nat.sub_add_cancel B.len] at g
  exact ⟨_,g⟩

end Bundle

end Stack
end FeedbackProof
end
