module

public import FeedbackRates.Proofs.PlaneCost

/-!
# Directional infima and their attained maximum

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

def lowers (B : Family m 2) (c : Vec m) (t : ℝ) (x : Vec 2) (w : Word m) :=
  w ≠ [] ∧ directional B x w < 0 ∧ cost c w+directional B x w < t*w.length

theorem Kdir_lt :
    Kdir B c x < (t:EReal) ↔ ∃ w, lowers B c t x w := by
  rw [Kdir,sInf_lt_iff]
  constructor
  · rintro ⟨_,⟨w,n,h,rfl⟩,b⟩
    exact ⟨w,n,h,(div_lt_iff₀ (length_pos n)).mp (EReal.coe_lt_coe_iff.mp b)⟩
  rintro ⟨w,n,h,b⟩
  exact ⟨_,⟨w,n,h,rfl⟩,EReal.coe_lt_coe ((div_lt_iff₀ (length_pos n)).mpr b)⟩

theorem lowers_open (g : unimod B) (hx : eucl x = 1) (h : lowers B c t x w) :
    ∀ᶠ y in 𝓝 x, lowers B c t y w := by
  have e := dir_cont g hx w
  filter_upwards [e.eventually_lt_const h.2.1,(e.const_add (cost c w)).eventually_lt_const h.2.2]
    with y a b
  exact ⟨h.1,a,b⟩

theorem K_max (g : unimod B) (c : Vec m) :
    IsGreatest (Kdir B c '' {x | eucl x = 1}) (K B c) := by
  have h : UpperSemicontinuousOn (Kdir B c) {x | eucl x = 1} := by
    intro x hx z lt
    obtain ⟨t,l,u⟩ := EReal.exists_between_coe_real lt
    obtain ⟨w,b⟩ := Kdir_lt.mp l
    filter_upwards [(lowers_open g hx b).filter_mono nhdsWithin_le_nhds] with y hy
    exact (Kdir_lt.mpr ⟨w,hy⟩).trans u
  obtain ⟨x,hx,p⟩ := h.exists_isMaxOn eucl_norm.sphere_ne eucl_norm.sphere_compact
  have b : IsGreatest (Kdir B c '' {x | eucl x = 1}) (Kdir B c x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact p hy
  rw [show K B c = Kdir B c x from le_antisymm (sSup_le b.2) (le_sSup b.1)]
  exact b

theorem K_lt (g : unimod B) :
    K B c < (t:EReal) ↔ ∀ x, eucl x = 1 → ∃ w, lowers B c t x w := by
  have m := K_max g c
  obtain ⟨x,hx,h⟩ := m.1
  exact ⟨fun b y hy => Kdir_lt.mp ((m.2 ⟨y,hy,rfl⟩).trans_lt b),
    fun b => h ▸ Kdir_lt.mpr (b x hx)⟩

theorem F_le_K [NeZero m] (g : unimod B) (c : Vec m) :
    (log (F (scale B c)):EReal) ≤ K B c := by
  by_contra! b
  apply lt_irrefl (F (scale B c))
  apply (F_iff eucl_norm (F_pos g c)).mpr
  intro x hx
  obtain ⟨w,n,_,l⟩ := (K_lt g).mp b x hx
  refine ⟨w,n,?_⟩
  rw [scaled_dir g c hx]
  have b' := Real.exp_lt_exp.mpr l
  rw [mul_comm (log _),Real.exp_nat_mul,Real.exp_log (F_pos g _)] at b'
  exact b'

theorem contracts_of_K [NeZero m] (g : unimod B) (b : K B c < (t:EReal)) : F B < 1 := by
  apply (F_iff eucl_norm zero_lt_one).mpr
  intro x hx
  obtain ⟨w,n,l,_⟩ := (K_lt g).mp b x hx
  exact ⟨w,n,by rw [one_pow]; exact (Real.log_neg_iff (dir_pos g hx w)).mp l⟩

end Plane
end FeedbackProof
end
