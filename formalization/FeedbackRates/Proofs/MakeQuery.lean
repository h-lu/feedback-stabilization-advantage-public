module

public import FeedbackRates.Proofs.ExactEntries

/-!
# One exact logarithmic comparison for each scalar inequality

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

def query (x y u v : ℚ) : Query := (pack x,pack y,pack u,pack v)
def lhs (x y a b : ℝ) := log y * log a + log x * log b

theorem data (x y u v : ℚ) : queryData (query x y u v) ↔
    1 < (x:ℝ) ∧ 1 < (y:ℝ) ∧ 1 < (u:ℝ) ∧ 1 < (v:ℝ) := by
  simp [query,queryData,pack_spec]
  norm_cast

theorem cmp {x y u v : ℚ} (a : 1 < (x:ℝ)) (b : 1 < (y:ℝ)) :
    lessLog (query x y u v) ↔ log u * log y < log v * log x := by
  simp only [query,lessLog,pack_spec]
  rw [div_lt_div_iff₀ (Real.log_pos a) (Real.log_pos b)]

def yes := query 2 2 2 4
def no := query 2 2 2 2

theorem yes_ok : queryData yes ∧ lessLog yes := by
  constructor
  · norm_num [yes,data]
  rw [yes,cmp (by norm_num) (by norm_num)]
  push_cast
  exact mul_lt_mul_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num))
    (Real.log_pos (by norm_num))

theorem no_ok : queryData no ∧ ¬lessLog no := by
  constructor
  · norm_num [no,data]
  simp [no,query,lessLog,pack_spec]

def make (x y a b : ℚ) : Query :=
  if a < 1 ∧ 1 < b then query x y (1/a) b
  else if 1 < a ∧ b < 1 then query y x (1/b) a
  else if 1 < a ∨ 1 < b then yes else no

theorem make_ok {x y a b : ℚ} (p : 1 < (x:ℝ)) (q : 1 < (y:ℝ))
    (u : 0 < (a:ℝ)) (v : 0 < (b:ℝ)) :
    queryData (make x y a b) ∧ (lessLog (make x y a b) ↔ 0 < lhs x y a b) := by
  have f := Real.log_pos p
  have g := Real.log_pos q
  unfold make lhs
  split_ifs with h j k
  · have l : (a:ℝ) < 1 := by exact_mod_cast h.1
    have r : 1 < (b:ℝ) := by exact_mod_cast h.2
    rw [data,cmp p q,Rat.cast_div,Rat.cast_one,one_div,Real.log_inv]
    exact ⟨⟨p,q,one_lt_inv₀ u |>.mpr l,r⟩,by constructor <;> intro h <;> linarith⟩
  · have l : (b:ℝ) < 1 := by exact_mod_cast j.2
    have r : 1 < (a:ℝ) := by exact_mod_cast j.1
    rw [data,cmp q p,Rat.cast_div,Rat.cast_one,one_div,Real.log_inv]
    exact ⟨⟨q,p,one_lt_inv₀ v |>.mpr l,r⟩,by constructor <;> intro h <;> linarith⟩
  · refine ⟨yes_ok.1,iff_of_true yes_ok.2 ?_⟩
    rcases k with l|r
    · have s : 1 ≤ (b:ℝ) := by exact_mod_cast le_of_not_gt (fun t => j ⟨l,t⟩)
      exact add_pos_of_pos_of_nonneg (mul_pos g (Real.log_pos (by exact_mod_cast l)))
        (mul_nonneg f.le (Real.log_nonneg s))
    have s : 1 ≤ (a:ℝ) := by exact_mod_cast le_of_not_gt (fun t => h ⟨t,r⟩)
    exact add_pos_of_nonneg_of_pos (mul_nonneg g.le (Real.log_nonneg s))
      (mul_pos f (Real.log_pos (by exact_mod_cast r)))
  · refine ⟨no_ok.1,iff_of_false no_ok.2 (not_lt_of_ge ?_)⟩
    push Not at k
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos g.le
      (Real.log_nonpos u.le (by exact_mod_cast k.1)))
      (mul_nonpos_of_nonneg_of_nonpos f.le (Real.log_nonpos v.le (by exact_mod_cast k.2)))

@[fun_prop] theorem make_comp {x y a b : X → ℚ} (p : Computable x) (q : Computable y)
    (u : Computable a) (v : Computable b) :
    Computable fun t => make (x t) (y t) (a t) (b t) := by
  unfold make query
  fun_prop

end LogTest
end FeedbackProof
end
