module

public import FeedbackRates.Proofs.Terminal
public import FeedbackRates.Proofs.Growth

/-!
# Uniform choice of the block length and the steering estimate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Steer
open Net
variable {K N h n : ℕ} {R M C B D η ε L l s a b : ℝ}

open Real (log)

def overhead (m K : ℕ) :=
  let k := stages (exponent m K) + 1
  log m * (1/log ((K:ℝ)/m) + 5*(k:ℝ)/log (1/contraction m K) +
    (k+1:ℝ)/log ((m:ℝ)*K)) + 1/log K

theorem length_bound (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (pn : 0 < n) (eq : (m:ℝ)^n = R) (pc : 1 ≤ C)
    (error : C/n + C*D*R^(-delta (exponent m K)/2)*log m ≤ 1/log K)
    (E : Finset (Fin N)) (cnt : (E.card:ℝ) ≤ D*R^(-delta (exponent m K)/2)*N)
    (k : ℕ) (ek : k = stages (exponent m K)+1) (B : ℝ) :
    (n:ℝ)*N+(N*(log R/log ((K:ℝ)/m)+C) + C*E.card*log R +
      (k+1:ℝ)*unitCost m K N R B + k*5*(depth (contraction m K) R N:ℝ)) ≤
    (1+overhead m K)*n*N+(k+1:ℝ)*B := by
  have pm := (affine_params hm hk).1
  have pr : 1 ≤ R := eq ▸ one_le_pow₀ pm.le
  have pl := Real.log_nonneg pr
  have l : log R = (n:ℝ)*log m := eq ▸ Real.log_pow (m:ℝ) n
  have d := mul_le_mul_of_nonneg_left (depth_le (contraction_pos hm hk) (by linarith) pr N)
    (by positivity : 0 ≤ (k:ℝ)*5)
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cnt (by linarith : 0 ≤ C)) pl
  have err := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right error (Nat.cast_nonneg n))
    (Nat.cast_nonneg N)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at err
  unfold unitCost overhead
  rw [← ek]
  dsimp only
  generalize R^(-delta (exponent m K)/2) = f at *
  rw [l] at d c ⊢
  simp only [div_eq_mul_inv] at d c err ⊢
  linarith only [d,c,err]

theorem choose_n (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (p : 0 < h) (C D T : ℝ) (n₀ : ℕ) :
    ∃ n ≥ n₀, 0 < n ∧ h ∣ n ∧ T ≤ (m:ℝ)^n ∧
      C/n+C*D*((m:ℝ)^n)^(-delta (exponent m K)/2)*log m ≤ 1/log K := by
  have pm := (affine_params hm hk).1
  have pk := pm.trans (affine_params hm hk).2.1
  have r := tendsto_pow_atTop_atTop_of_one_lt pm
  have b : Tendsto (fun n : ℕ => ((m:ℝ)^n)^(-delta (exponent m K)/2)) atTop (𝓝 0) := by
    rw [neg_div]
    exact (tendsto_rpow_neg_atTop (half_pos (delta_pos (exponent_pos hm hk q)))).comp r
  have d := ((tendsto_const_nhds (x := C)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).add ((b.const_mul (C*D)).mul_const (log m))
  simp only [mul_zero,zero_mul,add_zero] at d
  obtain ⟨n₁,hn⟩ := eventually_atTop.mp ((r.eventually (eventually_ge_atTop T)).and
    (d.eventually_le_const (one_div_pos.mpr (Real.log_pos pk))))
  obtain ⟨n,hn',dv⟩ := multiple_ge p (max n₀ n₁)
  exact ⟨n,by omega,by omega,dv,hn n (by omega)⟩


theorem main (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4) :
    steering m K (overhead m K) := by
  let γ := exponent m K
  have pg : 0 < γ := exponent_pos hm hk q
  have g : γ ≤ 1/2 := (exponent_identity hm hk q).2
  obtain ⟨h,bh⟩ := (prove_manyPreimages m K hm hk q).1
  obtain ⟨M,n₀,pm,levels⟩ := prove_levelSets m K hm hk q h bh
  obtain ⟨D,R₁,_,_,good⟩ := good_levels pm pg g
  obtain ⟨C,R₂,pc,_,extra⟩ := prove_exceptionalLevels m K hm hk q
  obtain ⟨n,hn,pn,dv,r,err⟩ := choose_n hm hk q bh.1 C D (max 2 (max R₁ R₂)) n₀
  let R := (m:ℝ)^n
  obtain ⟨r,hr₁,hr₂⟩ := (show 2 ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R from by simpa only [max_le_iff] using r)
  have pr : 0 < R := by linarith
  have r1 : 1 ≤ R := by linarith
  obtain ⟨hx,hy,_⟩ := levels n hn dv
  have ne : (preimages m K h n).Nonempty := by
    have z := (Real.rpow_pos_of_pos pr _).trans_le hx.2.2.1
    exact (Set.ncard_pos hx.1).mp (by exact_mod_cast z)
  let k := stages γ+1
  have pk : 0 < (k:ℝ) := by unfold k; positivity
  have pe := eta_pos γ pr
  have eh : eta γ R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos r1 (by linarith)
  have pj := stages_pos pg g
  let l := min (width M γ R) 1
  have pl : 0 < l := by unfold l width; positivity
  have hl : l ≤ 1 := min_le_right _ _
  let ε := min (l/2) (eta γ R/(100*R)/(k*M))
  have e : ε ≤ l/2 := min_le_left _ _
  have ep : 0 < ε := by unfold ε; positivity
  have et : k*ε*M ≤ eta γ R/(100*R) := by
    rw [mul_comm (k:ℝ),mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨B,pb,build⟩ := make_prefix hm hk q r1 pl hl e ep (C := C)
  obtain ⟨D₀,reach⟩ := reach_uniform hm hk (by positivity : 0 < eta γ R / 16) (closeCost M C B k)
  have b := (affine_params hm hk).2.2.2.1
  refine ⟨n,((m:ℝ)/K)^D₀/2,(k+1:ℝ)*B+D₀,pn,by positivity,by positivity,?_⟩
  intro N hN t ht
  obtain ⟨α,E,ha,cnt,gnet⟩ := good R hr₁ _ hx N hN (fun i => digitsAt m K R i.val) (fun _ => hy _)
  obtain ⟨s,Z,h₁,h₂,hZ,p⟩ := extra R hr₂ N E
  obtain ⟨β,v,c,hβ,hv,hc,w⟩ := build N k Z s _ ⟨h₁,h₂⟩ p α
    (fun i => ⟨(min_le_left _ _).trans (ha i).1,(ha i).2⟩)
  have bβ (i : Fin k) : |β i| ≤ 3 := by
    have l' : l ≤ α i := (min_le_left _ _).trans (ha i).1
    have f := ha i
    have h' := abs_lt.mp (hβ i)
    apply abs_le.mpr
    constructor <;> linarith
  have nets (j : Fin N) : ∃ a : ℝ, |a| ≤ M+C+k*3*M+1 ∧ approximates
      (differences (preimages m K h n) (digitsAt m K R j.val) (Z j) β) a (eta γ R) R := by
    obtain ⟨y,wy,_⟩ := (hy j.val).2.2.1
    apply weighted_net r eh pe ne ⟨y,wy⟩ hx.2.1 (hy _).2.1 (hZ j).1 bβ
      (fun i => (hβ i).le) et
    by_cases h : j ∈ E
    · exact Or.inr ((hZ j).2.2 h)
    exact Or.inl ⟨(hZ j).2.1 h,gnet j h⟩
  choose a ha' ap using nets
  obtain ⟨W,endpt,lb,ll,ub⟩ := close hm hk bh r rfl pe eh pm pc Z β hv hc w a ha' ap (reach t ht)
  refine ⟨W,endpt,lb,ll,ub.trans ?_⟩
  rw [← add_assoc _ ((k+1:ℝ)*B) (D₀:ℝ)]
  exact add_le_add_left (length_bound hm hk q pn rfl pc err E cnt k rfl B) _

end Steer
end FeedbackProof
end
