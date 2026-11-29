import DoubleSpacetime.Gravity.MotorForce
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The origin carried by a motor path

`motorPath` is a torsion rotor times a truncated translator, on one flow parameter. Sandwiching the
origin event by that motor is not the translator coefficient.

A pure time translator carries the origin along `τ e₀`. The interval is `-τ²`, and the coordinate
acceleration vanishes. A pure spatial translator carries it along `τ e₁`. That displacement is the
translator coefficient of `boostShift`, and its interval is `τ²`.

`boostShift` uses the same parameter for a unit boost and that spatial translator. The origin goes
to `(τ sinh τ, τ cosh τ)`. The interval from the initial event is `τ²`, so every nonzero parameter
lies outside the light cone. The tangent has square `1 - τ²`: spacelike at `0`, null at `1`,
timelike at `2`. That square equals the square of the body translational coefficient, and the two
vectors agree at the flow origin and differ at parameter `1`. The time coordinate of the orbit has
second derivative `2` at the origin. The translator coefficient accelerates by zero.

The flow parameter is not the history of a massive body and not a signal. The body-frame commutator
remains the derivative of the body velocity. It is not a force along a causal worldline of this
orbit.
-/

namespace DoubleSpacetime.Gravity.MotorWorldline

open PGA Generators Operations Motor Amplification NormedSpace
open Sandwich (sandwich sandwich_comp boostConjLambda)
open KillingAxis (event sandwich_expTrans_event sandwich_pureBoost_event)
open MotorForce (boostShift translatorCoefficient bodyTransCoefficient motorPath_factor
  omegaTrans_smul_lambda boostShift_bodyCoefficient boostShift_velocity_square
  translatorCoefficient_accel)

/-! ### Pure translators stay straight -/

/-- Unit time translator, no torsion. -/
def timeCoast : OmegaParams :=
  ⟨pureBoost 0, ⟨![1, 0, 0, 0]⟩⟩

/-- Unit spatial translator along `e₁`, no torsion. -/
def spaceCoast : OmegaParams :=
  ⟨pureBoost 0, ⟨![0, 1, 0, 0]⟩⟩

theorem coast_factor (p : OmegaParams) (hp : p.torsion = pureBoost 0) (τ : ℝ) :
    motorPath p τ = expTrans ⟨fun μ => τ * p.trans.lambda μ⟩ := by
  rw [motorPath_factor]
  have hR : exp (τ • omegaTorsion p.torsion) = 1 := by
    rw [hp, omegaTorsion_pureBoost]
    have hzero : ((0 : ℝ) / 2) • hyperbolic 0 = 0 := by simp
    rw [hzero, smul_zero, exp_zero]
  rw [hR, one_mul, omegaTrans_smul_lambda]
  rfl

theorem sandwich_coast (p : OmegaParams) (hp : p.torsion = pureBoost 0) (τ : ℝ) :
    sandwich (motorPath p τ) (event (0 : Fin 4 → ℝ)) =
      event (fun μ => τ * p.trans.lambda μ) := by
  rw [coast_factor p hp, sandwich_expTrans_event, zero_add]

theorem timeCoast_origin (τ : ℝ) :
    sandwich (motorPath timeCoast τ) (event (0 : Fin 4 → ℝ)) = event ![τ, 0, 0, 0] := by
  rw [sandwich_coast timeCoast rfl τ]
  congr 1
  ext μ
  fin_cases μ <;> simp [timeCoast]

theorem timeCoast_interval (τ : ℝ) : Q31 ![τ, 0, 0, 0] = -(τ ^ 2) := by
  simp [Q31_eq_minkowskiDot, minkowskiDot]
  ring

/-- A pure time translator keeps the origin inside the light cone of the initial event. -/
theorem timeCoast_inside_cone {τ : ℝ} (hτ : τ ≠ 0) : Q31 ![τ, 0, 0, 0] < 0 := by
  rw [timeCoast_interval]
  exact neg_neg_of_pos (sq_pos_of_ne_zero hτ)

theorem timeCoast_accel (τ : ℝ) : deriv (deriv (fun s : ℝ => s)) τ = 0 := by
  have h : deriv (fun s : ℝ => s) = fun _ => (1 : ℝ) := by
    ext s
    exact (hasDerivAt_id s).deriv
  rw [h, deriv_const']

theorem spaceCoast_origin (τ : ℝ) :
    sandwich (motorPath spaceCoast τ) (event (0 : Fin 4 → ℝ)) =
      event (translatorCoefficient boostShift τ) := by
  rw [sandwich_coast spaceCoast rfl τ]
  rfl

theorem translator_interval (τ : ℝ) :
    Q31 (translatorCoefficient boostShift τ) = τ ^ 2 := by
  simp [translatorCoefficient, boostShift, Q31_eq_minkowskiDot, minkowskiDot]
  ring

/-! ### The boosted translator leaves the cone -/

/-- Origin carried by `motorPath boostShift`: `(τ sinh τ, τ cosh τ)`. -/
noncomputable def boostShiftOrigin (τ : ℝ) : Vec4 :=
  ![τ * Real.sinh τ, τ * Real.cosh τ, 0, 0]

/-- Tangent of that orbit. -/
noncomputable def boostShiftOriginVelocity (τ : ℝ) : Vec4 :=
  ![Real.sinh τ + τ * Real.cosh τ, Real.cosh τ + τ * Real.sinh τ, 0, 0]

theorem Q31_of_coords (a b c d : ℝ) :
    Q31 ![a, b, c, d] = -a * a + b * b + c * c + d * d := by
  simp [Q31_eq_minkowskiDot, minkowskiDot]

theorem boostConj_spatial_ray (τ : ℝ) :
    boostConjLambda τ ![0, τ, 0, 0] = boostShiftOrigin τ := by
  ext μ
  fin_cases μ <;> simp [boostConjLambda, boostShiftOrigin]

theorem sandwich_boostShift_origin (τ : ℝ) :
    sandwich (motorPath boostShift τ) (event (0 : Fin 4 → ℝ)) = event (boostShiftOrigin τ) := by
  rw [motorPath_factor]
  have hR : exp (τ • omegaTorsion boostShift.torsion) = rotorTorsion (pureBoost τ) := by
    have htor : boostShift.torsion = pureBoost 1 := rfl
    rw [htor, omegaTorsion_pureBoost, rotorTorsion_pureBoost, smul_smul]
    congr 1
    ring_nf
  have hT : 1 + τ • omegaTrans boostShift.trans = expTrans ⟨![0, τ, 0, 0]⟩ := by
    rw [omegaTrans_smul_lambda]
    have hv : (fun μ => τ * boostShift.trans.lambda μ) = ![0, τ, 0, 0] := by
      ext μ
      fin_cases μ <;> simp [boostShift]
    rw [hv]
    rfl
  rw [hR, hT, sandwich_comp, sandwich_expTrans_event, zero_add, sandwich_pureBoost_event,
    boostConj_spatial_ray]

theorem boostShiftOrigin_interval (τ : ℝ) : Q31 (boostShiftOrigin τ) = τ ^ 2 := by
  have hform : boostShiftOrigin τ = ![τ * Real.sinh τ, τ * Real.cosh τ, 0, 0] := rfl
  rw [hform, Q31_of_coords]
  have hsub : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq τ
  calc
    -(τ * Real.sinh τ) * (τ * Real.sinh τ) + (τ * Real.cosh τ) * (τ * Real.cosh τ) + 0 * 0 + 0 * 0
        = τ ^ 2 * (Real.cosh τ ^ 2 - Real.sinh τ ^ 2) := by ring
    _ = τ ^ 2 * 1 := by rw [hsub]
    _ = τ ^ 2 := by ring

/-- Every nonzero parameter of `boostShift` places the origin outside the initial light cone. -/
theorem boostShiftOrigin_outside_cone {τ : ℝ} (hτ : τ ≠ 0) :
    0 < Q31 (boostShiftOrigin τ) := by
  rw [boostShiftOrigin_interval]
  exact sq_pos_of_ne_zero hτ

theorem same_interval_not_same_event :
    Q31 (boostShiftOrigin 1) = Q31 (translatorCoefficient boostShift 1) ∧
      boostShiftOrigin 1 ≠ translatorCoefficient boostShift 1 := by
  refine ⟨?_, ?_⟩
  · rw [boostShiftOrigin_interval, translator_interval]
  · intro h
    have h0 := congrFun h 0
    simp only [boostShiftOrigin, translatorCoefficient, boostShift, Matrix.cons_val_zero] at h0
    have hz : Real.sinh 1 = Real.sinh 0 := by
      rw [Real.sinh_zero]
      linarith [h0]
    exact absurd (Real.sinh_injective hz) (by norm_num : (1 : ℝ) ≠ 0)

theorem hasDerivAt_boostShiftOrigin_coord0 (τ : ℝ) :
    HasDerivAt (fun s => boostShiftOrigin s 0) (boostShiftOriginVelocity τ 0) τ := by
  have hfun : (fun s => boostShiftOrigin s 0) = fun s => s * Real.sinh s := by
    ext s
    simp [boostShiftOrigin]
  rw [hfun]
  have h := (hasDerivAt_id τ).mul (Real.hasDerivAt_sinh τ)
  have hpt : (fun s => s * Real.sinh s) =ᶠ[nhds τ] id * Real.sinh := by
    filter_upwards with s
    simp [Pi.mul_apply]
  have h' := h.congr_of_eventuallyEq hpt
  simpa [boostShiftOriginVelocity, one_mul, add_comm] using h'

theorem hasDerivAt_boostShiftOrigin_coord1 (τ : ℝ) :
    HasDerivAt (fun s => boostShiftOrigin s 1) (boostShiftOriginVelocity τ 1) τ := by
  have hfun : (fun s => boostShiftOrigin s 1) = fun s => s * Real.cosh s := by
    ext s
    simp [boostShiftOrigin]
  rw [hfun]
  have h := (hasDerivAt_id τ).mul (Real.hasDerivAt_cosh τ)
  have hpt : (fun s => s * Real.cosh s) =ᶠ[nhds τ] id * Real.cosh := by
    filter_upwards with s
    simp [Pi.mul_apply]
  have h' := h.congr_of_eventuallyEq hpt
  simpa [boostShiftOriginVelocity, one_mul] using h'

theorem hasDerivAt_boostShiftOrigin (τ : ℝ) (μ : Fin 4) :
    HasDerivAt (fun s => boostShiftOrigin s μ) (boostShiftOriginVelocity τ μ) τ := by
  fin_cases μ
  · exact hasDerivAt_boostShiftOrigin_coord0 τ
  · exact hasDerivAt_boostShiftOrigin_coord1 τ
  · simp only [boostShiftOrigin, boostShiftOriginVelocity]
    exact hasDerivAt_const τ 0
  · simp only [boostShiftOrigin, boostShiftOriginVelocity]
    exact hasDerivAt_const τ 0

theorem boostShiftOrigin_velocity_square (τ : ℝ) :
    Q31 (boostShiftOriginVelocity τ) = 1 - τ ^ 2 := by
  have hform : boostShiftOriginVelocity τ =
      ![Real.sinh τ + τ * Real.cosh τ, Real.cosh τ + τ * Real.sinh τ, 0, 0] := rfl
  rw [hform, Q31_of_coords]
  have hsub : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq τ
  calc
    -(Real.sinh τ + τ * Real.cosh τ) * (Real.sinh τ + τ * Real.cosh τ) +
          (Real.cosh τ + τ * Real.sinh τ) * (Real.cosh τ + τ * Real.sinh τ) + 0 * 0 + 0 * 0
        = (Real.cosh τ ^ 2 - Real.sinh τ ^ 2) * (1 - τ ^ 2) := by ring
    _ = 1 * (1 - τ ^ 2) := by rw [hsub]
    _ = 1 - τ ^ 2 := by ring

theorem tangent_square_eq_body (τ : ℝ) :
    Q31 (boostShiftOriginVelocity τ) = Q31 (bodyTransCoefficient boostShift τ) := by
  rw [boostShiftOrigin_velocity_square, boostShift_velocity_square]

theorem tangent_eq_body_at_zero :
    boostShiftOriginVelocity 0 = bodyTransCoefficient boostShift 0 := by
  rw [boostShift_bodyCoefficient]
  ext μ
  fin_cases μ <;> simp [boostShiftOriginVelocity, Real.sinh_zero, Real.cosh_zero]

theorem tangent_ne_body :
    boostShiftOriginVelocity 1 ≠ bodyTransCoefficient boostShift 1 := by
  rw [boostShift_bodyCoefficient]
  intro h
  have h0 := congrFun h 0
  simp only [boostShiftOriginVelocity, Matrix.cons_val_zero] at h0
  have he : Real.sinh 1 + Real.cosh 1 = Real.exp 1 := by
    rw [add_comm, Real.cosh_add_sinh]
  rw [one_mul, he] at h0
  exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).ne' h0

/-- Spacelike at the origin, null at parameter `1`, timelike at parameter `2`. -/
theorem origin_changes_character :
    Q31 (boostShiftOriginVelocity 0) = 1 ∧
      Q31 (boostShiftOriginVelocity 1) = 0 ∧
        Q31 (boostShiftOriginVelocity 2) = -3 := by
  simp [boostShiftOrigin_velocity_square]
  norm_num

theorem hasDerivAt_origin_time_accel (τ : ℝ) :
    HasDerivAt (fun s => Real.sinh s + s * Real.cosh s) (2 * Real.cosh τ + τ * Real.sinh τ) τ := by
  have hs := Real.hasDerivAt_sinh τ
  have hmul := (hasDerivAt_id τ).mul (Real.hasDerivAt_cosh τ)
  have hpt : (fun s => s * Real.cosh s) =ᶠ[nhds τ] id * Real.cosh := by
    filter_upwards with s
    simp [Pi.mul_apply]
  have hmul' := hmul.congr_of_eventuallyEq hpt
  have h := hs.add hmul'
  have hpt' :
      (fun s => Real.sinh s + s * Real.cosh s) =ᶠ[nhds τ]
        Real.sinh + (fun s => s * Real.cosh s) := by
    filter_upwards with s
    simp [Pi.add_apply]
  have h' := h.congr_of_eventuallyEq hpt'
  simpa [one_mul, two_mul, add_assoc, add_left_comm, add_comm] using h'

theorem origin_time_accel :
    deriv (deriv (fun s => boostShiftOrigin s 0)) 0 = 2 := by
  have h1 : deriv (fun s => boostShiftOrigin s 0) = fun s => Real.sinh s + s * Real.cosh s := by
    ext s
    have h := (hasDerivAt_boostShiftOrigin_coord0 s).deriv
    simpa [boostShiftOriginVelocity] using h
  rw [h1]
  have h2 := (hasDerivAt_origin_time_accel 0).deriv
  rw [h2]
  simp [Real.sinh_zero, Real.cosh_zero]

/-- The orbit's time coordinate accelerates. The translator coefficient does not. -/
theorem origin_accel_ne_translator :
    deriv (deriv (fun s => boostShiftOrigin s 0)) 0 = 2 ∧
      deriv (deriv (fun s => translatorCoefficient boostShift s 0)) 0 = 0 :=
  ⟨origin_time_accel, translatorCoefficient_accel boostShift 0 0⟩

/-- `motorPath boostShift` does not carry the origin on a causal history. The interval is the
translator's interval, the event is not the translator, and the tangent changes causal character
while the translator coefficient accelerates by zero. -/
theorem motorPath_not_causal_history :
    (∀ τ : ℝ, τ ≠ 0 → 0 < Q31 (boostShiftOrigin τ)) ∧
      boostShiftOrigin 1 ≠ translatorCoefficient boostShift 1 ∧
        Q31 (boostShiftOriginVelocity 0) = 1 ∧
          Q31 (boostShiftOriginVelocity 1) = 0 ∧
            Q31 (boostShiftOriginVelocity 2) = -3 ∧
              deriv (deriv (fun s => boostShiftOrigin s 0)) 0 ≠
                deriv (deriv (fun s => translatorCoefficient boostShift s 0)) 0 := by
  refine ⟨fun τ hτ => boostShiftOrigin_outside_cone hτ, ?_, ?_, ?_, ?_, ?_⟩
  · exact same_interval_not_same_event.2
  · exact origin_changes_character.1
  · exact origin_changes_character.2.1
  · exact origin_changes_character.2.2
  · have h := origin_accel_ne_translator
    rw [h.1, h.2]
    norm_num

end DoubleSpacetime.Gravity.MotorWorldline
