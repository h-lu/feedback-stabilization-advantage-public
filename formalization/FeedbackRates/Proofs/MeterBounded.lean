module

public import FeedbackRates.Proofs.MeterUpper

/-!
# Bounded trajectories for the three planar control letters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Meter
open scoped Matrix.Norms.Operator
variable {G : Family m 4} {f g : Vec 4} {w : Word (m+3)} {P Q : Mat 2} {N : ℝ}

def safe (R : ℝ) (x : Vec 2) :=
  (|x 0| ≤ R ∧ |x 1| ≤ R) ∨ (|x 0| ≤ |x 1| ∧ |x 1| ≤ 2*R)

theorem fold {a b : ℝ} (h : |a| ≤ |b|) : |2*a+b| ≤ |b| ∨ |2*a-b| ≤ |b| := by
  rw [abs_le] at h
  rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg hb] at h ⊢
    rcases le_total a 0 with ha|ha
    · left; rw [abs_le]; constructor <;> linarith
    right; rw [abs_le]; constructor <;> linarith
  rw [abs_of_nonpos hb] at h ⊢
  rcases le_total a 0 with ha|ha
  · right; rw [abs_le]; constructor <;> linarith
  left; rw [abs_le]; constructor <;> linarith

theorem stays {R : ℝ} {x : Vec 2} (h : safe R x) :
    ∃ i, safe R ((returns i).mulVec x) := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨0,?_⟩
    simp only [safe,returns,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.of_apply,one_mul,zero_mul,zero_add,add_zero,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact (le_total (2*|x 1|) R).imp (fun e => ⟨a,e⟩) (fun e => ⟨a.trans e,by linarith⟩)
  rcases fold a with z|z
  · exact ⟨1,Or.inr (by simpa [returns,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using And.intro z b)⟩
  exact ⟨2,Or.inr (by simpa [returns,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    sub_eq_add_neg] using And.intro z b)⟩

theorem choose_signal (A : Family m d) (S : Vec d → Prop)
    (h : ∀ x, S x → ∃ i, S ((A i).mulVec x)) (x : Vec d) (hx : S x) :
    ∃ σ, ∀ n, S ((prod A (first σ n)).mulVec x) := by
  choose φ hφ using (fun y : Subtype S => h y.1 y.2)
  let step (y : Subtype S) : Subtype S := ⟨(A (φ y)).mulVec y.1,hφ y⟩
  let y (n : ℕ) := step^[n] ⟨x,hx⟩
  let σ n := φ (y n)
  have eq (n : ℕ) : (prod A (first σ n)).mulVec x = (y n).1 := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      rw [first_step,← Matrix.mulVec_mulVec,ih,show y (n+1) = step (y n) from
        Function.iterate_succ_apply' _ _ _]
  exact ⟨σ,fun n => (eq n).symm ▸ (y n).2⟩

theorem planar (x : Vec 2) :
    ∃ σ, ∀ n, ‖(prod returns (first σ n)).mulVec x‖ ≤ 2*‖x‖ := by
  obtain ⟨σ,b⟩ := choose_signal returns (safe ‖x‖) (fun _ => stays)
    x (Or.inl ⟨coord_pi x _,coord_pi x _⟩)
  refine ⟨σ,fun n => (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  rw [Real.norm_eq_abs]
  rcases b n with ⟨u,v⟩|⟨u,v⟩ <;> fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
    linarith [norm_nonneg x]


theorem lift_step (G : Family m 4) (e : dotProduct g f = 1) (i : Fin 3) (x : Vec 2) :
    (meter G f g (J i)).mulVec ((liftPlane f).mulVec x) =
      (liftPlane f).mulVec ((returns i).mulVec x) := by
  rw [Matrix.mulVec_mulVec,right,Matrix.mul_assoc,retract e,Matrix.mul_one,Matrix.mulVec_mulVec]

theorem path (G : Family m 4) (e : dotProduct g f = 1) (x : Vec 5) (σ : ℕ → Fin 3) :
    let τ : ℕ → Fin (m+3) := fun k => Nat.casesOn k (J 0) (fun n => J (σ n))
    let y := (returns 0 * (liftPlane g).transpose).mulVec x
    ∀ n, (prod (meter G f g) (first τ (n+1))).mulVec x =
      (liftPlane f).mulVec ((prod returns (first σ n)).mulVec y) := by
  intro τ y n
  induction n with
  | zero =>
    rw [first_step,first_zero,prod_nil,Matrix.mul_one,first_zero,prod_nil,Matrix.one_mulVec]
    change (meter G f g (J 0)).mulVec x = _
    rw [right,Matrix.mul_assoc,← Matrix.mulVec_mulVec]
  | succ n ih =>
    rw [first_step,← Matrix.mulVec_mulVec,ih,show τ (n+1) = J (σ n) from rfl,
      lift_step G e,first_step,← Matrix.mulVec_mulVec]

theorem bounded [NeZero d] {A : Family m d} {σ : ℕ → Fin m} {C : ℝ} {x : Vec d}
    (h : ∀ n : ℕ, ‖(prod A (first σ (n+1))).mulVec x‖ ≤ C) :
    ∃ D, 0 < D ∧ boundedAt A eucl 1 D σ x := by
  by_cases z : x = 0
  · exact ⟨1,zero_lt_one,fun n => by simp [z,eucl_norm.zero]⟩
  have p := eucl_norm.pos z
  obtain ⟨B,pb,b⟩ := (pi_norm (d := d)).dominates eucl_norm
  refine ⟨max 1 (B*C/eucl x),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  rintro (_|n) <;> rw [one_pow,mul_one]
  · simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (B*C/eucl x)) p.le
  exact (b _).trans ((mul_le_mul_of_nonneg_left (h n) pb.le).trans
    ((div_le_iff₀ p).mp (le_max_right _ _)))

theorem bounded_all (G : Family m 4) (e : dotProduct g f = 1) (x : Vec 5) :
    ∃ σ D, 0 < D ∧ boundedAt (meter G f g) eucl 1 D σ x := by
  let y := (returns 0 * (liftPlane g).transpose).mulVec x
  obtain ⟨σ,hσ⟩ := planar y
  refine ⟨(fun k => Nat.casesOn k (J 0) (fun n => J (σ n))),bounded (C := ‖liftPlane f‖ * (2*‖y‖)) (fun n => ?_)⟩
  rw [path G e x σ n]
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_left (hσ n) (norm_nonneg _))

def last (x : Vec 5) := x (Fin.natAdd 4 (0 : Fin 1))

theorem last_append (z : Vec 4) (y : Vec 1) : last (Fin.append z y) = y 0 := by
  rfl

theorem last_step (G : Family m 4) (f g : Vec 4) (x : Vec 5) (i) :
    |last x| ≤ |last ((meter G f g i).mulVec x)| := by
  obtain ⟨z,y,rfl⟩ := Block.split_vec (d := 4) (k := 1) x
  induction i using Fin.addCases with
  | left j =>
    have e := Block.split_word G (fun _ (_ : Fin 1) => 1) [j] z y
    simp only [prod_cons,prod_nil,Matrix.one_mul] at e
    rw [left,H,e]
    simp [last_append,Block.side]
  | right j =>
    rw [← show J j = Fin.natAdd m j from rfl,right,← Matrix.mulVec_mulVec,project,← Matrix.mulVec_mulVec,insert]
    fin_cases j <;> simp [last_append,returns,Matrix.mulVec,dotProduct,Fin.sum_univ_two,abs_mul]
    linarith [abs_nonneg (y 0)]

theorem feedback (G : Family m 4) (e : dotProduct g f = 1) :
    F (meter G f g) = 1 := by
  refine (F_le eucl_norm zero_lt_one (bounded_all G e)).antisymm ?_
  apply away (x := 1) pi_norm zero_lt_one zero_lt_one
  intro w
  rw [one_mul,one_pow]
  have b (x : Vec 5) : |last x| ≤ |last ((prod (meter G f g) w).mulVec x)| := by
    induction w generalizing x with
    | nil => simp
    | cons i w ih =>
      rw [prod_cons,← Matrix.mulVec_mulVec]
      exact (last_step G f g x i).trans (ih _)
  simpa [last] using (b 1).trans (coord_pi _ _)

end Meter

theorem prove_returnExponent :
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    (∀ x, ∃ σ C, 0 < C ∧ boundedAt A eucl 1 C σ x) ∧
    ∀ N : ℝ, 1 ≤ N → (∀ w, (2 : ℝ) ^ w.length ≤ |coeff G f g w| ^ N) →
      (2 : ℝ) ^ (1 / (N + 1)) ≤ L A := by
  intro m G f g _ _ _ e
  exact ⟨Meter.bounded_all G e,fun _ p h => Meter.lower p h⟩

theorem prove_returnBounds :
  ∀ (m : ℕ) (G : Family m 4) (f g : Vec 4), integral G →
    (∀ j, ∃ a : ℤ, f j = a) → (∀ j, ∃ a : ℤ, g j = a) → dotProduct g f = 1 →
    let A := meter G f g
    F A = 1 ∧
    (∀ w, L A ≤ root (w.length + 1) (max 2 |coeff G f g w|)) ∧
    ∀ n : ℕ, 1 ≤ n → (∀ w, 2 ^ w.length ≤ |coeff G f g w| ^ n) → root (n + 1) 2 ≤ L A := by
  intro m G f g _ _ _ e
  refine ⟨Meter.feedback G e,Meter.upper_bound G f g,fun n pn hn => ?_⟩
  have b := Meter.lower (G := G) (f := f) (g := g) (N := n) (by exact_mod_cast pn)
    (fun w => by simpa using hn w)
  simpa [root] using b

end FeedbackProof
end
