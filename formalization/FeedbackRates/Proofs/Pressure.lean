module

public import FeedbackRates.Proofs.Scalar

/-!
# Logarithmic costs and strict tests for the simplex objective

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

open Real (log exp)

variable {θ : Weight k}

def logs (r : Fin m → Vec k) (w : Word m) (j : Fin k) := cost (fun i => log (r i j)) w

def part (θ : Weight k) (v : Vec k) := ∑ j, θ.2 j * v j

theorem part_cost (r : Fin m → Vec k) (θ : Weight k) (w : Word m) :
    part θ (logs r w) = cost (scalarCost r θ) w := by
  induction w with
  | nil => simp [part,logs,cost]
  | cons i w ih =>
    simp only [part,logs,cost,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at *
    rw [ih]
    rfl

theorem exp_logs (p : ∀ i j, 0 < r i j) (w : Word m) (j : Fin k) :
    exp (logs r w j) = |side r w j| := by
  induction w with
  | nil => simp [side,logs,cost]
  | cons i w ih =>
    simp only [logs,cost,List.map_cons,List.sum_cons,Real.exp_add,side,List.prod_cons,
      Real.exp_log (p i j),abs_mul,abs_of_pos (p i j)] at *
    rw [ih]

theorem div_cost (c : Vec m) (w : Word m) (z : ℝ) :
    cost (fun i => c i/z) w = cost c w / z := by
  induction w with
  | nil => simp [cost]
  | cons i w ih => simp only [cost,List.map_cons,List.sum_cons,add_div] at *; rw [ih]

theorem cost_lower (c : Vec m) (w : Word m) :
    sInf (Set.range c)*w.length ≤ cost c w := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    exact add_le_add (csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self i)) ih

theorem logRate_lt (ps : 0 ≤ s) : logRate s < (t:EReal) ↔ s < exp t := by
  rcases ps.eq_or_lt with h|b
  · subst s; simp [logRate,Real.exp_pos]
  rw [logRate,ite_eq_right b.ne',EReal.coe_lt_coe_iff,Real.log_lt_iff_lt_exp b]

theorem logRate_inj (ps : 0 ≤ s) (pt : 0 ≤ t) (e : logRate s = logRate t) : s = t := by
  rcases ps.eq_or_lt with h|h <;> rcases pt.eq_or_lt with v|v
  · exact h.symm.trans v
  · simp [logRate,← h,v.ne'] at e
  · simp [logRate,← v,h.ne'] at e
  simp only [logRate,ite_eq_right h.ne',ite_eq_right v.ne',EReal.coe_eq_coe_iff] at e
  exact Real.log_injOn_pos h v e

theorem logRate_mul (pa : 0 < a) (ps : 0 ≤ s) :
    (a:EReal) * logRate s < (t:EReal) ↔ s < exp (t/a) := by
  rcases ps.eq_or_lt with h|b
  · subst s
    simp [logRate,EReal.coe_mul_bot_of_pos pa,Real.exp_pos]
  rw [logRate,ite_eq_right b.ne',← EReal.coe_mul,EReal.coe_lt_coe_iff,mul_comm,← lt_div_iff₀ pa,
    Real.log_lt_iff_lt_exp b]

variable [NeZero m] [NeZero d]

omit [NeZero m] in
theorem weighted_size (q : Bool) (A : Family m d) (c : Vec m) (w : Word m) (x : Vec d) :
    size q (scale A c) w x = exp (cost c w) * size q A w x := by
  cases q <;> simp only [size,Bool.false_eq_true,ite_false,ite_true,prod_scale]
  · rw [pi_norm.op_smul,abs_of_pos (Real.exp_pos _)]
  rw [Matrix.smul_mulVec,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

def wins (q : Bool) (A : Family m d) (r : Fin m → Vec k) (θ : Weight k)
    (x : Vec d) (t : ℝ) :=
  ∃ (w : Word m) (u : ℝ), w ≠ [] ∧ size q A w x < exp u ∧
    θ.1*u + part θ (logs r w) < t*w.length

theorem positive_test (p : 0 < θ.1) :
    objective q A r θ < (t:EReal) ↔ ∀ x : Vec d, ‖x‖ = 1 → wins q A r θ x t := by
  rw [objective,ite_eq_left p,logRate_mul p (radius_nn _ _),radius_lt (Real.exp_pos _)]
  have e (w : Word m) (x : Vec d) :
      size q (scale A (fun i => scalarCost r θ i / θ.1)) w x < exp (t/θ.1) ^ w.length ↔
      size q A w x < exp ((t*w.length-part θ (logs r w))/θ.1) := by
    rw [weighted_size,div_cost,← part_cost,← Real.exp_nat_mul,sub_div,Real.exp_sub,
      lt_div_iff₀ (Real.exp_pos _),mul_comm (size _ _ _ _),
      show (w.length:ℝ)*(t/θ.1) = t*w.length/θ.1 by ring]
  constructor
  · intro b x hx
    obtain ⟨w,n,c⟩ := b x hx
    obtain ⟨u,h₁,h₂⟩ := exists_between ((e _ _).mp c)
    have a := (lt_div_iff₀ p).mp (Real.log_lt_iff_lt_exp
      ((size_nn q A w x).trans_lt h₁) |>.mpr h₂)
    exact ⟨w,log u,n,by rwa [Real.exp_log ((size_nn q A w x).trans_lt h₁)],by linarith⟩
  intro b x hx
  obtain ⟨w,u,n,c,l⟩ := b x hx
  exact ⟨w,n,(e _ _).mpr (c.trans (Real.exp_lt_exp.mpr ((lt_div_iff₀ p).mpr (by linarith))))⟩

theorem face_test (p : θ.1 = 0) :
    objective q A r θ < (t:EReal) ↔ ∀ x : Vec d, ‖x‖ = 1 → wins q A r θ x t := by
  rw [objective,ite_eq_right (by rw [p]; exact lt_irrefl _),EReal.coe_lt_coe_iff]
  constructor
  · intro lt x hx
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (scalarCost r θ) Finset.univ_nonempty
    have b : scalarCost r θ i ≤ sInf (Set.range (scalarCost r θ)) := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨j,rfl⟩
      exact hi j (Finset.mem_univ _)
    have c := size_nn q A [i] x
    refine ⟨[i],log (size q A [i] x + 1),by simp,?_,?_⟩
    · rw [Real.exp_log (by positivity)]; linarith
    simpa [p,part_cost,cost] using b.trans_lt lt
  intro b
  obtain ⟨x,hx⟩ := unit_exists (d := d)
  obtain ⟨w,u,n,_,l⟩ := b x hx
  rw [p,zero_mul,zero_add,part_cost] at l
  exact lt_of_mul_lt_mul_right ((cost_lower _ _).trans_lt l) (Nat.cast_nonneg _)


theorem objective_lt (h : θ ∈ simplex k) :
    objective q A r θ < (t:EReal) ↔ ∀ x : Vec d, ‖x‖ = 1 → wins q A r θ x t := by
  rcases h.1.eq_or_lt with e|p
  · exact face_test e.symm
  exact positive_test p

theorem wins_of_small (p : ∀ i j, 0 < r i j) (h : θ ∈ simplex k)
    (b : radius q (extend A r) < exp t) : objective q A r θ < (t:EReal) := by
  apply (objective_lt h).mpr
  intro x hx
  obtain ⟨w,n,l,z⟩ := (test (Real.exp_pos t)).mp b x hx
  rw [← Real.exp_nat_mul,mul_comm] at l
  obtain ⟨u,lo,hi⟩ := exists_between l
  have pu := (size_nn q A w x).trans_lt lo
  refine ⟨w,log u,n,by rwa [Real.exp_log pu],?_⟩
  have sm := (Real.log_lt_iff_lt_exp pu).mpr hi
  have ge (j) : logs r w j < t*w.length := by
    rw [← Real.exp_lt_exp,exp_logs p,mul_comm,Real.exp_nat_mul]
    exact z j
  obtain ⟨f,g,e⟩ := h
  have weak : part θ (logs r w) ≤ ∑ j, θ.2 j * (t*w.length) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ge j).le (g j)
  have eq : θ.1*(t*w.length) + ∑ j, θ.2 j * (t*w.length) = t*w.length := by
    rw [← Finset.sum_mul,← add_mul,e,one_mul]
  rcases f.eq_or_lt with l|f
  · have pos : ∃ j, 0 < θ.2 j := by
      by_contra! hn
      have z : ∑ j, θ.2 j ≤ 0 := Finset.sum_nonpos fun j _ => hn j
      linarith
    obtain ⟨j,bj⟩ := pos
    have lt : part θ (logs r w) < ∑ j, θ.2 j*(t*w.length) :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ge i).le (g i))
        ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (ge j) bj⟩
    rw [← l,zero_mul,zero_add] at eq ⊢
    exact lt.trans_eq eq
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left sm f) weak).trans_eq eq

end Block
end FeedbackProof
end
