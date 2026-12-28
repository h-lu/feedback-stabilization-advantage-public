module

public import FeedbackRates.Proofs.AffineWords

/-!
# Binary geometric digit sets and a uniform bound for interval counts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {q b a c γ R : ℝ} {l : ℕ}

def binarySums (q b : ℝ) (l : ℕ) :=
  {v : ℝ | ∃ x : ℕ → ℝ, (∀ i, x i = b ∨ x i = 1) ∧
    v = ∑ i ∈ Finset.range l, q^i * x i}

def branch (q d : ℝ) (t : ℝ) := d + q*t

theorem branch_inj (p : 0 < q) (b : ℝ) : Function.Injective (branch q b) :=
  fun _ _ h => mul_left_cancel₀ p.ne' (add_left_cancel h)

theorem binary_zero (q b : ℝ) : binarySums q b 0 = {0} := by
  ext t
  constructor
  · rintro ⟨_,_,e⟩
    simpa using e
  exact fun e => ⟨fun _ => b,fun _ => Or.inl rfl,by simpa using e⟩

theorem binary_cons (q b : ℝ) (l : ℕ) :
    binarySums q b (l+1) = branch q b '' binarySums q b l ∪ branch q 1 '' binarySums q b l := by
  have e (x : ℕ → ℝ) : (∑ i ∈ Finset.range (l+1), q^i * x i) =
      branch q (x 0) (∑ i ∈ Finset.range l, q^i * x (i+1)) := by
    rw [Finset.sum_range_succ',branch,Finset.mul_sum,add_comm]
    simp [pow_succ',mul_assoc]
  have back (d : ℝ) (hd : d = b ∨ d = 1) :
      branch q d '' binarySums q b l ⊆ binarySums q b (l+1) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    let y : ℕ → ℝ := fun i => Nat.casesOn i d x
    exact ⟨y,fun i => by cases i with
                         | zero => exact hd
                         | succ i => exact hx i, (e y).symm⟩
  refine Set.Subset.antisymm ?_ (union_subset (back b (Or.inl rfl)) (back 1 (Or.inr rfl)))
  rintro _ ⟨x,hx,rfl⟩
  have h : ∑ i ∈ Finset.range l, q^i * x (i+1) ∈ binarySums q b l :=
    ⟨fun i => x (i+1),fun i => hx _,rfl⟩
  rw [e]
  rcases hx 0 with u|u
  · rw [u]; exact Or.inl (mem_image_of_mem _ h)
  rw [u]; exact Or.inr (mem_image_of_mem _ h)

theorem binary_fin (q b : ℝ) (l : ℕ) : (binarySums q b l).Finite := by
  induction l with
  | zero => rw [binary_zero]; exact finite_singleton _
  | succ l ih => rw [binary_cons]; exact (ih.image _).union (ih.image _)

structure DigitParams (q b : ℝ) : Prop where
  pos : 0 < q
  small : q < 1/4
  lower : 0 ≤ b
  upper : b ≤ 1/4

namespace DigitParams

variable (p : DigitParams q b)
include p

theorem bounds (l : ℕ) : binarySums q b l ⊆ Icc (0:ℝ) 2 := by
  induction l with
  | zero => rw [binary_zero]; simp
  | succ l ih =>
    have step (d : ℝ) (a : 0 ≤ d) (e : d ≤ 1) :
        branch q d '' binarySums q b l ⊆ Icc (0:ℝ) 2 := by
      rintro _ ⟨t,ht,rfl⟩
      obtain ⟨lo,hi⟩ := ih ht
      exact ⟨add_nonneg a (mul_nonneg p.pos.le lo),by
        unfold branch; nlinarith [p.pos,p.small]⟩
    rw [binary_cons]
    exact union_subset (step b p.lower (by linarith [p.upper])) (step 1 zero_le_one le_rfl)

theorem gap {x y : ℝ} (hx : x ∈ branch q b '' binarySums q b l)
    (hy : y ∈ branch q 1 '' binarySums q b l) : 1/4 ≤ y - x := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  unfold branch
  nlinarith [(p.bounds l hu).2,(p.bounds l hv).1,p.pos,p.small,p.upper]

theorem card (l : ℕ) : (binarySums q b l).ncard = 2^l := by
  induction l with
  | zero => simp [binary_zero]
  | succ l ih =>
    have d : Disjoint (branch q b '' binarySums q b l) (branch q 1 '' binarySums q b l) :=
      Set.disjoint_left.mpr fun _ h g => by linarith [p.gap h g]
    rw [binary_cons,Set.ncard_union_eq d ((binary_fin _ _ _).image _) ((binary_fin _ _ _).image _),
      Set.ncard_image_of_injective _ (branch_inj p.pos _),
      Set.ncard_image_of_injective _ (branch_inj p.pos _),ih,pow_succ]
    omega


theorem interval_card (pg : 0 < γ) (eq : q^γ = 1/2) (l : ℕ) (u v : ℝ) (uv : u ≤ v) :
    ((binarySums q b l ∩ Icc u v).ncard : ℝ) ≤
      2^l * (4*(v-u)+q^l)^γ := by
  have pq := p.pos
  have easy (u v : ℝ) (n : ℕ) (h : 1 ≤ 4*(v-u)+q^n) :
      ((binarySums q b n ∩ Icc u v).ncard : ℝ) ≤ 2^n * (4*(v-u)+q^n)^γ := by
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h pg.le))
    exact_mod_cast (Set.ncard_le_ncard inter_subset_left (binary_fin q b n)).trans (p.card n).le
  induction l generalizing u v with
  | zero => exact easy u v 0 (by rw [pow_zero]; linarith)
  | succ l ih =>
    by_cases e : 1/4 ≤ v-u
    · exact easy u v (l+1) (by linarith [pow_pos pq (l+1)])
    have sel : ∃ d, binarySums q b (l+1) ∩ Icc u v ⊆
        branch q d '' binarySums q b l ∩ Icc u v := by
      rw [binary_cons]
      by_cases hit : (branch q b '' binarySums q b l ∩ Icc u v).Nonempty
      · obtain ⟨x,hx,lo,_⟩ := hit
        refine ⟨b,fun y hy => ⟨?_,hy.2⟩⟩
        exact hy.1.resolve_right (fun h => e (by linarith [p.gap hx h,hy.2.2]))
      exact ⟨1,fun y hy => ⟨hy.1.resolve_left (fun h => hit ⟨_,h,hy.2⟩),hy.2⟩⟩
    obtain ⟨d,sub⟩ := sel
    have pre : branch q d ⁻¹' Icc u v = Icc ((u-d)/q) ((v-d)/q) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_Icc,branch,div_le_iff₀ pq,le_div_iff₀ pq]
      constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith
    have bnd := Set.ncard_le_ncard sub (((binary_fin _ _ _).image _).inter_of_left _)
    rw [← Set.image_inter_preimage, pre,Set.ncard_image_of_injective _ (branch_inj pq _)] at bnd
    apply (Nat.cast_le.mpr bnd).trans
    have h := ih ((u-d)/q) ((v-d)/q) (by gcongr)
    have t : 4*((v-d)/q - (u-d)/q)+q^l = (4*(v-u)+q^(l+1))/q := by
      rw [pow_succ]; field_simp; ring
    rw [t,Real.div_rpow (by have := sub_nonneg.mpr uv; positivity) pq.le,eq] at h
    exact h.trans_eq (by rw [pow_succ (2:ℝ)]; ring)

end DigitParams

theorem uniform_mass {Y : Set ℝ} {M : ℝ} (fin : Y.Finite) (sub : Y ⊆ Icc (-M) M)
    (sep : ∃ y ∈ Y, ∃ z ∈ Y, 1/M ≤ |y-z|)
    (count : ∀ u v : ℝ, u ≤ v → ((Y ∩ Icc u v).ncard : ℝ) ≤
      M*(v-u+R⁻¹)^γ * (Y.ncard:ℝ)) : massY Y M γ R := by
  classical
  obtain ⟨a,ha,_⟩ := id sep
  have py : 0 < (Y.ncard:ℝ) := by exact_mod_cast (Set.ncard_pos fin).mpr ⟨a,ha⟩
  let ν (x : ℝ) := if x ∈ Y then (Y.ncard:ℝ)⁻¹ else 0
  have supp : Function.support ν = Y := by
    ext x
    simp [Function.mem_support,ν,py.ne']
  have mem (x : ℝ) (hx : x ∈ Y) : ν x = (Y.ncard:ℝ)⁻¹ := ite_eq_left hx
  refine ⟨fin,sub,sep,ν,fun x => by unfold ν; split <;> positivity,fun x hx => by simp [ν,hx],?_,?_⟩
  · rw [finsum_eq_sum_of_support_subset ν
      (show Function.support ν ⊆ ↑fin.toFinset by simp [supp]),
      Finset.sum_congr rfl (fun x hx => mem _ (fin.mem_toFinset.mp hx)),Finset.sum_const,
      nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ fin,mul_inv_cancel₀ py.ne']
  intro u v uv
  have hf : (Icc u v ∩ Function.support ν).Finite := by rw [supp]; exact fin.inter_of_right _
  rw [finsum_mem_eq_sum ν hf,Finset.sum_congr rfl
    (fun x hx => mem x (by have := (hf.mem_toFinset.mp hx).2; rwa [supp] at this)),
    Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card _ hf,supp,inter_comm,
    ← div_eq_mul_inv,div_le_iff₀ py]
  exact count u v uv


theorem binary_mass (p : DigitParams q b) (pg : 0 < γ) (eq : q^γ = 1/2)
    (hl : 0 < l) (pr : 0 < R) (hc : 1 ≤ c) (cu : c ≤ q⁻¹)
    (last : q^l ≤ q⁻¹ * R⁻¹) {M : ℝ} (m2 : 2 ≤ M) (mb : 2*q⁻¹ ≤ M) :
    massY ((fun x => c*x) '' binarySums q b l) M γ R := by
  have pc := zero_lt_one.trans_le hc
  have pm : 0 < M := by linarith
  have pq := p.pos
  have inj : Function.Injective (fun x => c*x) := fun _ _ => mul_left_cancel₀ pc.ne'
  apply uniform_mass ((binary_fin q b l).image _)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨lo,hi⟩ := p.bounds l hx
    exact ⟨(neg_nonpos.mpr pm.le).trans (mul_nonneg pc.le lo),
      (mul_le_mul cu hi lo (by positivity)).trans (by linarith)⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have ne : (binarySums q b n).Nonempty := (Set.ncard_pos (binary_fin _ _ _)).mp
      (by rw [p.card]; positivity)
    obtain ⟨x,hx⟩ := ne
    rw [binary_cons]
    refine ⟨_,mem_image_of_mem _ (Or.inr (mem_image_of_mem (branch q 1) hx)),
      _,mem_image_of_mem _ (Or.inl (mem_image_of_mem (branch q b) hx)),?_⟩
    apply le_trans _ (le_abs_self _)
    unfold branch
    rw [← mul_sub,show 1 + q*x - (b+q*x) = 1-b by ring]
    apply le_trans _ (le_mul_of_one_le_left (by linarith [p.upper]) hc)
    exact (div_le_iff₀ pm).mpr (by nlinarith [p.upper])
  intro u v uv
  have pre : (fun x => c*x) ⁻¹' Icc u v = Icc (u/c) (v/c) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Icc,div_le_iff₀ pc,le_div_iff₀ pc,mul_comm c]
  rw [← Set.image_inter_preimage,pre,Set.ncard_image_of_injective _ inj,
    Set.ncard_image_of_injective _ inj,p.card,Nat.cast_pow,Nat.cast_ofNat,mul_comm _ ((2:ℝ)^l)]
  have e := p.interval_card pg eq l (u/c) (v/c) (by gcongr)
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nn := sub_nonneg.mpr uv
  have hq : 4 ≤ q⁻¹ := by rw [le_inv_comm₀ (by norm_num) pq]; linarith [p.small]
  have small : 4*(v/c-u/c)+q^l ≤ q⁻¹ * (v-u+R⁻¹) := by
    rw [← sub_div,mul_add q⁻¹]
    exact add_le_add (mul_le_mul hq (div_le_self nn hc) (by positivity) (by positivity)) last
  have : u/c ≤ v/c := by gcongr
  have := sub_nonneg.mpr this
  apply (Real.rpow_le_rpow (by positivity) small pg.le).trans
  rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow pq.le,eq]
  exact mul_le_mul_of_nonneg_right (by norm_num; exact m2) (by positivity)

end FeedbackProof
end
