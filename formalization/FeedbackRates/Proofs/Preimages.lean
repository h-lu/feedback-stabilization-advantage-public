module

public import FeedbackRates.Proofs.AffineWords

/-!
# Balanced block preimages at the full separation scale

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {K h n : ℕ} {W V : List (Word m)}

def blocksOK (h : ℕ) (W : List (Word m)) :=
  ∀ w ∈ W, w.length = h ∧ ∀ i, w.count i = h/m

theorem blocks_tail {w : Word m} (ok : blocksOK h (w :: W)) : blocksOK h W :=
  fun _ hv => ok _ (List.mem_cons_of_mem _ hv)

theorem blocks_length (ok : blocksOK h W) : W.flatten.length = W.length*h := by
  induction W with
  | nil => simp
  | cons w W ih =>
    rw [List.flatten_cons,List.length_append,(ok w List.mem_cons_self).1,ih (blocks_tail ok),
      List.length_cons,add_mul,one_mul,add_comm]

theorem blocks_flat_inj (ok : blocksOK h W) (ok' : blocksOK h V)
    (l : W.length = V.length) (e : W.flatten = V.flatten) : W = V := by
  induction W generalizing V with
  | nil => exact (List.length_eq_zero_iff.mp l.symm).symm
  | cons w W ih =>
    cases V with
    | nil => simp at l
    | cons v V =>
      obtain ⟨rfl,ev⟩ := List.append_inj (by simpa only [List.flatten_cons] using e :
        w ++ W.flatten = v ++ V.flatten)
        ((ok w List.mem_cons_self).1.trans (ok' v List.mem_cons_self).1.symm)
      rw [ih (blocks_tail ok) (blocks_tail ok') (by simpa using l) ev]

theorem block_info (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    (ok : blocksOK h W) :
    let w := W.flatten
    multiplier K w = (m:ℝ)^(W.length*h) ∧
    |act K w 0| ≤ (K:ℝ)^h * ((m:ℝ)^(W.length*h)-1) ∧
    ∃ z : ℤ, (K:ℝ)^h * act K w 0 = z := by
  induction W with
  | nil => exact ⟨by simp,by simp,0,by simp⟩
  | cons w W ih =>
    obtain ⟨l,b⟩ := ok w List.mem_cons_self
    obtain ⟨em,t,z,ez⟩ := ih (blocks_tail ok)
    obtain ⟨y,ey⟩ := translation_int hm hk w
    have u := translation_bound hm hk w
    rw [l] at u ey
    simp only [List.flatten_cons,List.length_cons,add_mul,one_mul,pow_add]
    rw [mult_append,balanced_mult hm hk bh b,em,act_append,act_formula K W.flatten,em]
    refine ⟨mul_comm _ _,?_,(m:ℤ)^(W.length*h)*y+z,?_⟩
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (show 0 ≤ (m:ℝ)^(W.length*h) by positivity)]
      apply (add_le_add (mul_le_mul_of_nonneg_left u (by positivity)) t).trans
      exact le_of_eq (by ring)
    push_cast
    rw [← ey,← ez]; ring

def prePoint (K n : ℕ) (w : Word m) := -act K w 0 / (m:ℝ)^n

theorem prePoint_iff (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    (ok : blocksOK h W) (l : W.length*h = n) (x : ℝ) :
    act K W.flatten x = 0 ↔ x = prePoint K n W.flatten := by
  have e := (block_info hm hk bh ok).1
  rw [l] at e
  rw [act_formula,e,prePoint,eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem pre_info (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    {x : ℝ} (hx : x ∈ preimages m K h n) :
    |x| ≤ (K:ℝ)^h ∧ (∃ z : ℤ, (K:ℝ)^h * (m:ℝ)^n * x = z) ∧
    ∃ w : Word m, w.length = n ∧ multiplier K w = (m:ℝ)^n ∧
      ∀ t, act K w t = (m:ℝ)^n*(t-x) := by
  obtain ⟨W,l,ok,a⟩ := hx
  obtain ⟨e,b,z,ez⟩ := block_info hm hk bh (W := W) ok
  rw [l] at b e
  rw [act_formula,e] at a
  have p : 0 < (m:ℝ)^n := by positivity
  refine ⟨?_,⟨-z,?_⟩,?_⟩
  · rw [show act K W.flatten 0 = -((m:ℝ)^n*x) by linarith,abs_neg,abs_mul,abs_of_pos p] at b
    apply le_of_mul_le_mul_left _ p
    linarith [show 0 ≤ (K:ℝ)^h by positivity]
  · push_cast
    rw [← ez,mul_assoc]
    linarith [congrArg (fun r => (K:ℝ)^h * r) a]
  · exact ⟨W.flatten,(blocks_length (h := h) ok).trans l,e,fun t => by
      rw [act_formula,e]; linarith⟩


theorem pre_finite (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h) (n : ℕ) :
    (preimages m K h n).Finite := by
  apply ((words m n).finite_toSet.image (prePoint K n)).subset
  rintro x ⟨W,l,ok,a⟩
  exact ⟨W.flatten,mem_words.mpr ((blocks_length (h := h) ok).trans l),
    ((prePoint_iff hm hk bh ok l x).mp a).symm⟩

def alphabet (m h : ℕ) := wordFiber h (fun _ : Fin m => h/m)

theorem alphabet_lower (bh : blockSize m K h) :
    (m:ℝ)^((1-delta (exponent m K))*h) ≤ (alphabet m h).card := by
  have e := fiber_count h (fun _ : Fin m => h/m) (by simp [Nat.mul_div_cancel' (block_div bh)])
  have f : (alphabet m h).card * (Nat.factorial (h/m))^m = Nat.factorial h := by
    simpa [alphabet] using e
  apply le_of_mul_le_mul_right _
    (pow_pos (show 0 < (Nat.factorial (h/m):ℝ) by exact_mod_cast Nat.factorial_pos _) m)
  exact bh.2.2.trans_eq (by exact_mod_cast f.symm)

theorem pre_card (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h) (dvd : h ∣ n) :
    ((m:ℝ)^n)^(1-delta (exponent m K)) ≤ (preimages m K h n).ncard := by
  obtain ⟨k,rfl⟩ := dvd
  let D := Fin k → ↥(alphabet m h)
  let W (f : D) := List.ofFn (fun i => (f i).val)
  have l (f : D) : (W f).length = k := List.length_ofFn
  have len (f : D) : (W f).length*h = h*k := by rw [l,mul_comm]
  have ok (f : D) : blocksOK h (W f) := by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    obtain ⟨b,c⟩ := Finset.mem_filter.mp (f i).property
    exact ⟨mem_words.mp b,fun j => congrFun c j⟩
  let F (f : D) := prePoint K (h*k) (W f).flatten
  have inj : Function.Injective F := by
    intro f g e
    unfold F prePoint at e
    have eq := neg_injective (div_left_inj₀ (by positivity : (m:ℝ)^(h*k) ≠ 0) |>.mp e)
    have b := translation_inj hm hk
      (((blocks_length (ok f)).trans (len f)).trans ((blocks_length (ok g)).trans (len g)).symm) eq
    have t := blocks_flat_inj (ok f) (ok g) ((l f).trans (l g).symm) b
    exact funext fun i => Subtype.ext (congrFun (List.ofFn_injective t) i)
  have sub : Set.range F ⊆ preimages m K h (h*k) := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,len f,ok f,(prePoint_iff hm hk bh (ok f) (len f) _).mpr rfl⟩
  have b := Set.ncard_le_ncard sub (pre_finite hm hk bh _)
  rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card] at b
  simp only [D,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at b
  apply le_trans _ (Nat.cast_le.mpr b)
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),Nat.cast_mul,
    show (h:ℝ) * k * (1-delta (exponent m K)) = (1-delta (exponent m K))*h*k by ring,
    Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (alphabet_lower bh) _

theorem pre_sep (hm : 2 ≤ m) (hk : admissibleK m K) (bh : blockSize m K h)
    {x y : ℝ} (hx : x ∈ preimages m K h n) (hy : y ∈ preimages m K h n) (ne : x ≠ y) :
    1/((K:ℝ)^h * (m:ℝ)^n) ≤ |x-y| := by
  obtain ⟨z,hz⟩ := (pre_info hm hk bh hx).2.1
  obtain ⟨u,hu⟩ := (pre_info hm hk bh hy).2.1
  have p : 0 < (K:ℝ)^h * (m:ℝ)^n := by
    have := (Nat.cast_nonneg _).trans_lt (affine_params hm hk).2.1
    positivity
  have b : z-u ≠ 0 := by
    intro e
    exact ne (mul_left_cancel₀ p.ne' (hz.trans ((congrArg Int.cast (sub_eq_zero.mp e)).trans hu.symm)))
  have e : (1:ℝ) ≤ |(z:ℝ)-u| := by exact_mod_cast Int.one_le_abs b
  rw [← hz,← hu,← mul_sub,abs_mul,abs_of_pos p] at e
  rw [div_le_iff₀ p,mul_comm]
  exact e

theorem separated_pre (hm : 2 ≤ m) (hk : admissibleK m K)
    (bh : blockSize m K h) (dvd : h ∣ n) :
    separatedX (preimages m K h n) ((K:ℝ)^h) (exponent m K) ((m:ℝ)^n) :=
  ⟨pre_finite hm hk bh _,fun _ hx => abs_le.mp (pre_info hm hk bh hx).1,pre_card hm hk bh dvd,
    fun _ hx _ hy => pre_sep hm hk bh hx hy⟩

theorem prove_manyPreimages :
  ∀ m K : ℕ, 2 ≤ m → admissibleK m K → contraction m K < 1/4 →
    (∃ h, blockSize m K h) ∧
    ∀ h, blockSize m K h → ∀ n : ℕ, 0 < n → h ∣ n →
      let X := preimages m K h n
      let R := (m : ℝ)^n
      separatedX X ((K : ℝ)^h) (exponent m K) R ∧
      ∀ x ∈ X, ∃ w : Word m, w.length = n ∧ ∀ t, act K w t = R * (t-x) := by
  intro m K hm hk q
  refine ⟨block_exists hm hk q,fun h bh n _ dvd => ⟨separated_pre hm hk bh dvd,?_⟩⟩
  intro x hx
  obtain ⟨w,l,_,b⟩ := (pre_info hm hk bh hx).2.2
  exact ⟨w,l,b⟩

end FeedbackProof
end
