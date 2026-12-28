module

public import FeedbackRates.Proofs.Envelope

/-!
# Word inequalities, concavity and limits of open-loop scores

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Split
open Real (exp log)
open Block Plane
variable {A B : Family 2 2} {r : Fin 2 → Vec k} {a b s t u l h v : ℝ}
  {θ η : Weight k} {q : Bool}

def linear (θ : Weight k) (u : ℝ) (v : Vec k) := θ.1 * u + part θ v

theorem linear_mix (s : ℝ) (θ η : Weight k) (u : ℝ) (v : Vec k) :
    linear (mix s θ η) u v = s * linear θ u v + (1-s) * linear η u v := by
  simp only [linear,part_mix]
  simp only [mix]
  ring

theorem lower (p : regular A) (m : θ ∈ simplex k) :
    t ≤ score false A r θ ↔ ∀ (w : Word 2) (u : ℝ), w ≠ [] →
      op (fun x => ‖x‖) (prod A w) < exp u → t * w.length ≤ linear θ u (logs r w) := by
  rw [← not_lt,← EReal.coe_lt_coe_iff,← score_eq p,objective_lt m]
  constructor
  · intro h w u n l
    exact le_of_not_gt fun b => h fun _ _ => ⟨w,u,n,l,b⟩
  intro h b
  obtain ⟨x,hx⟩ := unit_exists (d := 2)
  obtain ⟨w,u,n,l,f⟩ := b x hx
  exact f.not_ge (h w u n l)

theorem concave_score (p : regular A) (m : θ ∈ simplex k) (n : η ∈ simplex k)
    (i : s ∈ Icc (0:ℝ) 1) :
    s * score false A r θ + (1-s) * score false A r η ≤ score false A r (mix s θ η) := by
  apply (lower p (mix_mem m n i)).mpr
  intro w u nw b
  rw [linear_mix,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ((lower p m).mp le_rfl w u nw b) i.1)
    (mul_le_mul_of_nonneg_left ((lower p n).mp le_rfl w u nw b) (sub_nonneg.mpr i.2))

theorem iter_mix (θ η : Weight k) (s t : ℝ) :
    mix s (mix t θ η) η = mix (s*t) θ η := by
  ext j <;> simp only [mix] <;> ring

theorem limit_score (p : regular A) (m : θ ∈ simplex k) (n : η ∈ simplex k)
    (pos : 0 < s) (lt : s < 1)
    (b : ∀ j : ℕ, t ≤ score false A r (mix (s^j) θ η)) :
    t ≤ score false A r η := by
  apply (lower p n).mpr
  intro w u nw l
  let v := logs r w
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt
  have bd (j : ℕ) :
      t * w.length ≤ s^j * linear θ u v + (1-s^j) * linear η u v := by
    rw [← linear_mix]
    exact (lower p (mix_mem m n ⟨pow_nonneg pos.le j,pow_le_one₀ pos.le lt.le⟩)).mp (b j) w u nw l
  have x := (q.mul_const (linear θ u v)).add ((q.const_sub 1).mul_const (linear η u v))
  simpa using ge_of_tendsto x (Eventually.of_forall bd)

/-- Take a fixed fraction of the step toward a second weight while retaining a strict gap. -/
theorem step_fraction {f x y : ℝ} (lt : f < x) :
    ∃ s ∈ Ioo (0:ℝ) 1, f < s*x + (1-s)*y := by
  have c : Continuous (fun s : ℝ => s*x + (1-s)*y) := by fun_prop
  have z : ∀ᶠ s in 𝓝[<] (1:ℝ), f < s*x + (1-s)*y :=
    ((c.tendsto 1).eventually (lt_mem_nhds (show f < 1*x + (1-1)*y by simpa))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,h,i⟩ := (z.and (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  exact ⟨s,i,h⟩

end Split
end FeedbackProof
end
