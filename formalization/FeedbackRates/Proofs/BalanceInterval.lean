module

public import FeedbackRates.Proofs.Balance

/-!
# Rational mixtures and the interval formula for asymptotic cost

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Balance
open Plane
variable {B : Family 2 2} {c : Vec 2} {a b p q r t ε : ℝ} {w v : Word 2} {n : ℕ}

theorem approximate (x y : ℝ) (xp : x < p) (py : p < y) (pe : 0 < ε) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m * x + n * y) / (m + (n:ℝ)) ∈ Ioo (p-ε) (p+ε) := by
  let t := (y-p)/(p-x)
  let f := fun a : ℝ => (a*x+y)/(a+1)
  have pt : 0 < t := div_pos (sub_pos.mpr py) (sub_pos.mpr xp)
  have e : f t = p := by
    rw [show f t = _ from rfl,div_eq_iff (by positivity : t+1 ≠ 0)]
    unfold t
    have := sub_pos.mpr xp
    field_simp
    ring
  have b : ContinuousAt f t := by unfold f; fun_prop (disch := positivity)
  have c : ∀ᶠ u in 𝓝 t, f u ∈ Ioo (p-ε) (p+ε) :=
    b.eventually (e.symm ▸ Ioo_mem_nhds (sub_lt_self p pe) (lt_add_of_pos_right p pe))
  obtain ⟨a,r,s⟩ := Rat.denseRange_cast.mem_nhds ((lt_mem_nhds pt).and c)
  have h : 0 < a.num := Rat.num_pos.mpr (Rat.cast_pos.mp r)
  refine ⟨a.num.natAbs,a.den,by omega,a.den_pos,?_⟩
  have d : 0 < (a.den : ℝ) := by exact_mod_cast a.den_pos
  have k : (a.num.natAbs * x + a.den * y) / (a.num.natAbs + (a.den:ℝ)) = f a := by
    rw [show (a.num.natAbs:ℝ) = (a.num:ℝ) by rw [← Int.cast_natCast,Int.natAbs_of_nonneg h.le]]
    unfold f
    rw [Rat.cast_def]
    have : 0 < (a.num:ℝ) := by exact_mod_cast h
    field_simp
  rwa [k]

theorem between (g : unimod B) (ha : a ∈ balanced B) (hb : b ∈ balanced B)
    (l : a < p) (u : p < b) : p ∈ balanced B := by
  apply of_near g
  intro ε pe
  obtain ⟨w,nw,i,wp⟩ := select ha pe _ (gt_mem_nhds l)
  obtain ⟨v,nv,j,vp⟩ := select hb pe _ (lt_mem_nhds u)
  obtain ⟨s,n,ps,pn,h⟩ := approximate _ _ wp vp pe
  obtain ⟨z,nz,k,e⟩ := mixture g nw nv i j s ps n pn
  exact ⟨z,nz,k,e.symm ▸ h⟩

theorem endpoints_of (g : unimod B) (ha : a ∈ balanced B) (hb : b ∈ balanced B)
    (s : balanced B ⊆ Icc a b) : endpoints B a b := by
  refine ⟨(subset ha).1,(s hb).1,(subset hb).2,s.antisymm ?_⟩
  rintro p ⟨l,u⟩
  rcases l.eq_or_lt with e|l
  · exact e ▸ ha
  rcases u.eq_or_lt with e|u
  · exact e.symm ▸ hb
  exact between g ha hb l u

theorem endpoints_exist (g : unimod B) (f : F B < 1) : ∃ a b, endpoints B a b := by
  have h := isCompact_Icc.of_isClosed_subset (closed g) subset
  obtain ⟨a,l⟩ := h.exists_isLeast (nonempty g f)
  obtain ⟨b,u⟩ := h.exists_isGreatest (nonempty g f)
  exact ⟨a,b,endpoints_of g l.1 u.1 fun _ v => ⟨l.2 v,u.2 v⟩⟩

theorem avg_bound (c : Vec 2) (l : a ≤ p) (u : p ≤ b) :
    min (avg c a) (avg c b) ≤ avg c p := by
  rcases le_total (c 0) (c 1) with h|h
  · apply (min_le_left _ _).trans
    unfold avg
    nlinarith
  apply (min_le_right _ _).trans
  unfold avg
  nlinarith

theorem H_point (ha : p ∈ balanced B) (c : Vec 2) : H B c ≤ ↑(avg c p) := by
  apply H_le.mpr
  intro ε pe t ht
  have v : Continuous (avg c) := by unfold avg; fun_prop
  obtain ⟨w,nw,i,l⟩ := select ha pe _ ((v.tendsto p).eventually (gt_mem_nhds ht))
  exact ⟨w,nw,i,(div_lt_iff₀ (length_pos nw)).mp (by rwa [average c nw])⟩

theorem formula (g : unimod B) (h : endpoints B a b) (c : Vec 2) :
    H B c = ↑(min (avg c a) (avg c b)) := by
  obtain ⟨_,l,_,s⟩ := h
  apply le_antisymm
  · rcases le_total (avg c a) (avg c b) with r|r
    · rw [min_eq_left r]
      exact H_point (by rw [s]; exact left_mem_Icc.mpr l) c
    rw [min_eq_right r]
    exact H_point (by rw [s]; exact right_mem_Icc.mpr l) c
  apply le_H
  intro t lt
  by_contra! h
  have v : Continuous (avg c) := by unfold avg; fun_prop
  obtain ⟨p,hp,r⟩ := limit_point g (isClosed_le v (continuous_const (y := t))) fun ε pe => by
    obtain ⟨w,nw,d,f⟩ := h ε pe
    exact ⟨w,nw,d,show avg c (frequency w) ≤ t by
      rw [← average c nw]
      exact ((div_lt_iff₀ (length_pos nw)).mpr f).le⟩
  rw [s] at hp
  exact lt.not_ge ((avg_bound c hp.1 hp.2).trans r)

end Balance


theorem prove_endpointInterval :
  ∀ B : Family 2 2, unimod B → F B < 1 →
    ∃ lo hi, endpoints B lo hi ∧ ∀ c, H B c = ↑(min (avg c lo) (avg c hi)) := by
  intro B g f
  obtain ⟨a,b,e⟩ := Balance.endpoints_exist g f
  exact ⟨a,b,e,Balance.formula g e⟩

end FeedbackProof
end
