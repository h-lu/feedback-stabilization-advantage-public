module

public import FeedbackRates.Proofs.CasoratianSupport

/-!
# Linear independence of the sampled jets for any degree-graded basis

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}

def graded (F : ℕ → ℂ[X]) := ∀ j, F j ≠ 0 ∧ (F j).natDegree = j

def packet (F : ℕ → ℂ[X]) (c : ι × Fin L → ℂ) (i : ι) :=
  ∑ l : Fin L, C (c (i,l)) * F l

omit [Fintype ι] in
theorem packet_degree (g : graded F) (h : 0 < L) (i : ι) :
    (packet F c i).natDegree < L := by
  have t : (packet F c i).natDegree ≤ L - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro l _
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [(g _).2]
    omega
  omega

omit [Fintype ι] in
theorem packet_trivial (g : graded F) (h : packet F c = 0) : c = 0 := by
  classical
  funext ⟨i,j⟩
  change c (i,j) = 0
  by_contra u
  let s := Finset.univ.filter fun l : Fin L => c (i,l) ≠ 0
  obtain ⟨l,al,hl⟩ := Finset.exists_max_image s Fin.val ⟨j, by simp [s,u]⟩
  have w : (packet F c i).coeff l = 0 := by simp [h]
  rw [packet,finsetSum_coeff,Finset.sum_eq_single l] at w
  · rw [coeff_C_mul,show (F l).coeff l = (F l).leadingCoeff by
      conv_lhs => arg 2; rw [← (g l).2]
      exact coeff_natDegree] at w
    exact mul_ne_zero (Finset.mem_filter.mp al).2 (leadingCoeff_ne_zero.mpr (g l).1) w
  · intro r ar ne
    rw [coeff_C_mul]
    by_cases y : c (i,r) = 0
    · simp [y]
    have lt := lt_of_le_of_ne (hl r (Finset.mem_filter.mpr ⟨ar,y⟩)) (mt Fin.ext ne)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [(g _).2]; exact lt),mul_zero]
  · simp

abbrev sample (ι κ : Type) [Fintype ι] (o : κ → ℕ) (M : ℕ) :=
  Fin (M + Fintype.card ι) × (Σ u, Fin (o u))

def grid (F : ℕ → ℂ[X]) (p : ι → ℂ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (M L : ℕ) :
    Matrix (sample ι κ o M) (ι × Fin L) ℂ :=
  .of fun ⟨m,u,k⟩ ⟨i,l⟩ => p i ^ m.val * V u i * (taylor (m.val:ℂ) (F l)).coeff k

theorem inject (e : Function.Injective p) (a : ∀ i, p i ≠ 0)
    (b : 0 < M * K) (v : ample V o K) (g : graded F)
    {c' : ι × Fin (M*K) → ℂ} (h : grid F p V o M (M*K) *ᵥ c' = 0) : c' = 0 := by
  apply packet_trivial g
  refine complete e a (packet_degree g b) v ?_
  intro m bm u k bk
  have w := congrFun h (⟨m,bm⟩,⟨u,⟨k,bk⟩⟩)
  simp only [mulVec,dotProduct,grid,of_apply,Fintype.sum_prod_type,Pi.zero_apply] at w
  simp only [packet,map_sum,taylor_mul,taylor_C,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,
    row_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_) w
  ring

theorem full [Fintype κ] (e : Function.Injective p) (a : ∀ i, p i ≠ 0)
    (b : 0 < M * K) (v : ample V o K) (g : graded F) :
    (grid F p V o M (M*K)).rank = Fintype.card ι * (M*K) := by
  let A := grid F p V o M (M*K)
  have t : LinearIndependent ℂ Aᵀ.row := by
    change LinearIndependent ℂ A.col
    apply mulVec_injective_iff.mp
    intro x y z
    exact sub_eq_zero.mp (inject e a b v g (c' := x - y)
      (by rw [mulVec_sub]; exact sub_eq_zero.mpr z))
  simpa only [rank_transpose,Fintype.card_prod,Fintype.card_fin] using t.rank_matrix

end LogMatrix.Casoratian
end FeedbackProof
end
