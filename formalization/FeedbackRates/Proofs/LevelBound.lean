module

public import FeedbackRates.Proofs.ProductEnergy

/-!
# Rounding and centering the sum of the digits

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

namespace Window
variable {X : Type}

def mid (n : ℕ) := ((n:ℝ)-1) / 2
def displacement (i : Fin n) := ((i.val : ℝ) - mid n) / n
def recenter (n r : ℕ) : ℤ := -⌊(r:ℝ) * mid n / n⌋

theorem reverse (i : Fin n) : displacement i.rev = -displacement i := by
  rw [displacement,displacement,Fin.val_rev,Nat.cast_sub i.isLt,Nat.cast_succ,mid]
  ring

theorem displacement_bound (i : Fin n) : |displacement i| ≤ 1 := by
  have l : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have p : (0:ℝ) < n := by linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  rw [displacement,mid,abs_div,abs_of_pos p,div_le_iff₀ p,one_mul,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i.val]

theorem level_bound (p : 0 < n) (m r : ℕ) :
    |(level n (recenter n r) m:ℝ) - ((m:ℝ)/n - r * mid n / n)| ≤ 1 := by
  have v : (0:ℝ) < n := by positivity
  have e : (m:ℝ)/n < (m/n:ℕ) + (1:ℝ) := by
    rw [div_lt_iff₀ v,add_mul,one_mul]
    exact_mod_cast Nat.lt_div_mul_add p
  have h := Nat.cast_div_le (α:=ℝ) (m:=m) (n:=n)
  rw [level,recenter,Int.cast_add,Int.cast_natCast,Int.cast_neg,abs_le]
  constructor <;> linarith [Int.floor_le ((r:ℝ) * mid n / n),Int.lt_floor_add_one
    ((r:ℝ) * mid n / n)]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

def series (d : κ → Fin n) (x : ι → κ) := ∑ i, (d (x i)).val
def depth (d : κ → Fin n) (x : ι → κ) :=
  level n (recenter n (Fintype.card ι)) (series d x)

omit [DecidableEq ι] [Fintype κ] in
theorem rounding (p : 0 < n) (d : κ → Fin n) (x : ι → κ) :
    |(depth d x:ℝ) - ∑ i, displacement (d (x i))| ≤ 1 := by
  simp only [depth,displacement,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,sub_div,← Nat.cast_sum]
  exact level_bound p _ _

theorem mean_square (p : 0 < n) {d : κ → Fin n} (e : κ ≃ κ)
    (u : ∀ j, d (e j) = (d j).rev) :
    ∑ x : ι → κ, (depth d x:ℝ)^2 ≤ Fintype.card (ι → κ) * (2*(Fintype.card ι:ℝ)+2) := by
  refine inflate (fun x : ι → κ => ∑ i, displacement (d (x i)))
    (fun x => (depth d x:ℝ)) ?_ (rounding p d)
  exact variance (ι:=ι) (fun j => displacement (d j)) e
    (fun j => by rw [u,reverse]) (fun _ => displacement_bound _)

theorem abs_nat (s : ℤ) : (s.natAbs:ℝ) = |(s:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem mean_abs (p : 0 < n) {d : κ → Fin n} (e : κ ≃ κ)
    (u : ∀ j, d (e j) = (d j).rev) {Y : ℝ} (f : 0 ≤ Y)
    (s : 2*(Fintype.card ι:ℝ)+2 ≤ Y^2) :
    ∑ x : ι → κ, ((depth d x).natAbs:ℝ) ≤ Fintype.card (ι → κ) * Y := by
  simp only [abs_nat]
  exact l1_control _ f ((mean_square p e u).trans
    (mul_le_mul_of_nonneg_left s (Nat.cast_nonneg _)))

def outside (d : κ → Fin n) (D : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Finset.univ.filter fun x : ι → κ => D < (depth d x).natAbs

theorem outside_bound (p : 0 < n) {d : κ → Fin n} (e : κ ≃ κ)
    (u : ∀ j, d (e j) = (d j).rev) (D : ℕ) :
    (outside d D ι).card * (D:ℝ)^2 ≤
      Fintype.card (ι → κ) * (2*(Fintype.card ι:ℝ)+2) := by
  apply exceptions _ (Nat.cast_nonneg _) (mean_square p e u)
  intro x h
  rw [← abs_nat]
  exact Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_filter.mp h).2)

end Window

end Kummer
end FeedbackProof
end
