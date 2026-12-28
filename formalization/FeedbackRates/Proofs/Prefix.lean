module

public import FeedbackRates.Proofs.BadCount

/-!
# Uniform tuning and independent weighted digit choices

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

def pay (R : ℝ) (v : Vec N) := ∑ j, (R^j.val)⁻¹ * v j

def Tuning (m K : ℕ) (R D l ε B : ℝ) :=
  ∀ (N : ℕ) (s u : ℝ), R^N*s ∈ Icc (1/D) D → u ∈ Icc l 2 →
    ∃ (w : Word m) (v c : ℝ), |v-u| < ε ∧ |c| ≤ B ∧
      (w.length:ℝ) ≤ N*Real.log R / Real.log ((m:ℝ)*K) + B ∧
      ∀ t, s*act K w t = v*t + c

theorem tune (hm : 2 ≤ m) (hk : admissibleK m K) (pr : 1 ≤ R)
    (hd : 2 ≤ D) (dl : 1/D ≤ l) (pe : 0 < ε) :
    ∃ B > 0, Tuning m K R D l ε B := by
  obtain ⟨B,pb,b⟩ := (prove_adjustment m K hm hk).1 D ε (by linarith) pe
  refine ⟨B,pb,fun N s z hs hz => ?_⟩
  have pd : 0 < D := by linarith
  have r := one_le_pow₀ pr (n := N)
  have ps := zero_lt_one.trans_le r
  have h' : s ∈ Icc (1/(D*R^N)) (D/R^N) := by
    rw [mem_Icc,← div_div,(div_le_iff₀ ps),(le_div_iff₀ ps),mul_comm s]
    exact hs
  obtain ⟨u,v,bv,bc,bw⟩ := b (R^N) s z r h' ⟨dl.trans hz.1,hz.2.trans hd⟩
  rw [Real.log_pow] at bw
  refine ⟨adjustWord hm u v,_,_,bv,bc,by simpa [adjustWord] using bw,fun t => ?_⟩
  rw [act_adjust hm hk]
  ring

def family (m K : ℕ) (R : ℝ) (Z : Fin N → Set ℝ) (β : Vec k) (s c L : ℝ) :=
  ∀ (z : Vec N) (y : Fin N → Vec k), (∀ j, z j ∈ Z j) →
    (∀ j i, y j i ∈ digitsAt m K R j.val) →
    ∃ w : Word m, (w.length:ℝ) ≤ L ∧ ∀ t, act K w t = s*t+c+
      pay R (fun j => z j+∑ i, β i*y j i)

theorem extend (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (pr : 1 ≤ R) (Z : Fin N → Set ℝ) {β : Vec k} {c : ℝ}
    (p : family m K R Z β s c L) {w : Word m} {v f U : ℝ}
    (bw : (w.length:ℝ) ≤ U) (b : ∀ t, s*act K w t = v*t+f) :
    family m K R Z (Fin.snoc β v)
      (v*contraction m K^(depth (contraction m K) R N)) (c+f)
      (L+U+5*(depth (contraction m K) R N:ℝ)) := by
  intro z y hz hy
  obtain ⟨x,lx,bx⟩ := p z (fun j i => y j i.castSucc) hz (fun j i => hy _ _)
  obtain ⟨u,lu,bu⟩ := levels_word hm hk q pr N (fun j => y j (Fin.last k)) (fun j => hy _ _)
  refine ⟨(u ++ w) ++ x,?_,fun t => ?_⟩
  · rw [List.length_append,List.length_append,lu]
    push_cast
    linarith
  rw [act_append,act_append,bx,b,bu]
  unfold pay
  simp only [Fin.sum_univ_castSucc (n := k),Fin.snoc_castSucc,Fin.snoc_last]
  simp only [← add_assoc,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  ring_nf


def unitCost (m K N : ℕ) (R B : ℝ) :=
  (N:ℝ)*Real.log R / Real.log ((m:ℝ)*K) + B

theorem prefix_aux (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (pr : 1 ≤ R) (dl : 1/D ≤ l/2) (dq : 3*(contraction m K)⁻¹ ≤ D)
    (el : ε ≤ l/2) (e : ε ≤ 1/2) (tuneAll : Tuning m K R D l ε B)
    (Z : Fin N → Set ℝ) (hs : R^N*s ∈ Icc (1/D) D)
    (base : ∀ z : Vec N, (∀ j, z j ∈ Z j) →
      ∃ w : Word m, (∀ t, act K w t = s*t+pay R z) ∧ (w.length:ℝ) ≤ L)
    (α : Vec k) (ha : ∀ i, α i ∈ Icc l 2) :
    ∃ (β : Vec k) (r c : ℝ), (∀ i, |β i-α i| < ε) ∧ R^N*r ∈ Icc (1/D) D ∧
      |c| ≤ k*B ∧ family m K R Z β r c
        (L+k*(unitCost m K N R B + 5*(depth (contraction m K) R N:ℝ))) := by
  have pq := contraction_pos hm hk
  have pd := lt_of_lt_of_le (by positivity) dq
  induction k with
  | zero =>
    refine ⟨Fin.elim0,s,0,fun i => Fin.elim0 i,hs,by simp,fun z y hz _ => ?_⟩
    obtain ⟨w,b,lw⟩ := base z hz
    exact ⟨w,by simpa using lw,by simpa using b⟩
  | succ k ih =>
    obtain ⟨β,r,c,hβ,hr,hc,p⟩ := ih (fun i => α i.castSucc) (fun i => ha _)
    obtain ⟨w,v,f,hv,hf,bw,b⟩ := tuneAll N r _ hr (ha (Fin.last k))
    refine ⟨Fin.snoc β v,v*contraction m K^(depth (contraction m K) R N),c+f,?_,?_,?_,?_⟩
    · rw [Fin.forall_fin_succ']
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using And.intro hβ hv
    · have vl : 1/D ≤ v := by linarith [(abs_lt.mp hv).1,(ha (Fin.last k)).1]
      have vr : v ≤ 3 := by linarith [(abs_lt.mp hv).2,(ha (Fin.last k)).2]
      have pv := lt_of_lt_of_le (by positivity) vl
      rw [mul_left_comm (R^N)]
      obtain ⟨x,y⟩ := level_bound pq (by linarith) pr N
      change v * levelScale (contraction m K) R N ∈ _
      exact ⟨vl.trans (le_mul_of_one_le_right pv.le x),
        (mul_le_mul vr y.le (by linarith) (by norm_num)).trans dq⟩
    · push_cast
      linarith [abs_add_le c f]
    convert extend hm hk q pr Z p bw b using 1
    unfold unitCost
    push_cast
    ring

theorem make_prefix (hm : 2 ≤ m) (hk : admissibleK m K) (q : contraction m K < 1/4)
    (pr : 1 ≤ R) (pl : 0 < l) (hl : l ≤ 1)
    (el : ε ≤ l/2) (pe : 0 < ε) :
    ∃ B > 0, ∀ (N k : ℕ) (Z : Fin N → Set ℝ) (s L : ℝ), R^N*s ∈ Icc 1 C →
    (∀ z : Vec N, (∀ j, z j ∈ Z j) →
      ∃ w : Word m, (∀ t, act K w t = s*t+pay R z) ∧ (w.length:ℝ) ≤ L) →
    ∀ α : Vec k, (∀ i, α i ∈ Icc l 2) →
    ∃ (β : Vec k) (r c : ℝ), (∀ i, |β i-α i| < ε) ∧ r ∈ Icc (1/2) 2 ∧
      |c| ≤ (k+1:ℝ)*B ∧ family m K R Z β r c
        (L+(k+1:ℝ)*unitCost m K N R B + k*5*(depth (contraction m K) R N:ℝ)) := by
  let D := max (max C 2) (max (2/l) (3*(contraction m K)⁻¹))
  have cd : C ≤ D := le_max_of_le_left (le_max_left _ _)
  have hd : 2 ≤ D := le_max_of_le_left (le_max_right _ _)
  have dq : 3*(contraction m K)⁻¹ ≤ D := le_max_of_le_right (le_max_right _ _)
  have dl : 1/D ≤ l/2 := by
    have m' : 2/l ≤ D := le_max_of_le_right (le_max_left _ _)
    rw [div_le_div_iff₀ (by linarith : 0 < D) (by norm_num)]
    linarith [(div_le_iff₀ pl).mp m']
  obtain ⟨B,pb,u⟩ := tune hm hk pr hd (by linarith : 1/D ≤ l) pe
  refine ⟨B,pb,fun N k Z s L hs base α ha => ?_⟩
  obtain ⟨β,r,c,hβ,hr,hc,p⟩ := prefix_aux hm hk q pr dl dq el (by linarith) u Z
    ⟨(show 1/D ≤ 1 by linarith).trans hs.1,hs.2.trans cd⟩ base α ha
  obtain ⟨w,v,f,hv,hf,bw,b⟩ := u N r 1 hr ⟨hl,by norm_num⟩
  refine ⟨β,v,c+f,hβ,?_,by linarith [abs_add_le c f],fun z y hz hy => ?_⟩
  · rw [abs_lt] at hv
    constructor <;> linarith
  obtain ⟨x,lx,bx⟩ := p z y hz hy
  refine ⟨w ++ x,?_,fun t => ?_⟩
  · rw [List.length_append,Nat.cast_add]
    unfold unitCost at *
    linarith
  rw [act_append,bx,b]
  ring

end Steer
end FeedbackProof
end
