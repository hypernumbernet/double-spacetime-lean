import DoubleSpacetime.Gravity.FamilyStep

/-!
# The synchronous coast is not an exchange

A family is read at one parameter. The coast of duration `h` is the free step on every body:
`exp(h Ω_torsion) M (1 + h Ω_velocity)`. Every velocity translator stays. The sum of the
velocity coefficients is unchanged. No mass is stored, so that sum is not a momentum and not
the body velocity of a pair.

Two bodies released from the unit, on boosts of rapidities `θ` and `φ` and speeds `c` and `d`
along `e₁`, have ledger space `1 + Ω(h (d - c))`. The motors leave the rotor of rapidity
`h (φ - θ)` between those translators. The two spaces agree when that rotor is the unit. On
rapidities `1` and `3` and speeds `1` and `3` the rotor is the boost of rapidity `2`, and the
ledger is the translator of coefficient `2`. The motors are not that translator. Composing
either reading through the middle body reproduces that reading and does not turn one into the
other.

An equal and opposite increment of the outer velocity translators keeps their coefficient sum
and changes their difference. The coast changes neither. The common duration is the reading
parameter, not a proper time. On this sample every velocity has time coefficient `0`.
-/

noncomputable section

namespace DoubleSpacetime.Gravity.FamilyCoast

open CliffordAlgebra Generators NormedSpace Operations
open Motor Amplification Sandwich
open MotorForce (omegaTrans_smul_lambda)
open RelationalMotor (along1 between between_symm omegaTrans_eq_of_lambda omegaTrans_sub
  omegaTrans_zero placedOffset placedPath placedPath_unitary placedRight reverse_omegaTrans
  separationCoefficient zeroTrans)
open TranslatorStep (PlacedBody addVelocity placedAt separation_accel step step_relative_motor
  step_composes)
open FamilyStep (advance_composes)

/-- Boost of rapidity `θ`, released from the unit, with speed `c` along `e₁`. -/
def lineBody (θ c : ℝ) : PlacedBody :=
  ⟨pureBoost θ, zeroTrans, along1 c⟩

/-- Rapidities `1`, `2`, `3` and speeds `1`, `2`, `3` along `e₁`. -/
def slow : PlacedBody := lineBody 1 1

def mid : PlacedBody := lineBody 2 2

def fast : PlacedBody := lineBody 3 3

/-- Sum of three velocity coefficients. No mass is stored. -/
def velocitySum (a b c : PlacedBody) (μ : Fin 4) : ℝ :=
  a.velocity.lambda μ + b.velocity.lambda μ + c.velocity.lambda μ

/-- Add `c` along `e₁` to one velocity translator. -/
def exchange (b : PlacedBody) (c : ℝ) : PlacedBody :=
  addVelocity b (along1 c)

theorem lineBody_placed (θ c t : ℝ) :
    placedAt (lineBody θ c) t =
      rotorTorsion (pureBoost (t * θ)) * (1 + omegaTrans (along1 (t * c))) := by
  have hrot : exp (t • omegaTorsion (pureBoost θ)) = rotorTorsion (pureBoost (t * θ)) := by
    rw [omegaTorsion_pureBoost, smul_smul, rotorTorsion_pureBoost]
    have hcoeff : t * (θ / 2) = (t * θ) / 2 := by ring
    rw [hcoeff]
  have hvel : t • omegaTrans (along1 c) = omegaTrans (along1 (t * c)) := by
    rw [omegaTrans_smul_lambda]
    exact omegaTrans_eq_of_lambda fun μ => by
      fin_cases μ <;> simp [along1]
  rw [placedAt, lineBody, placedPath, placedRight, placedOffset, omegaTrans_zero, zero_add,
    hrot, hvel]

theorem line_between (θ c φ d t : ℝ) :
    between (placedAt (lineBody θ c) t) (placedAt (lineBody φ d) t) =
      reverse (1 + omegaTrans (along1 (t * c))) *
        rotorTorsion (pureBoost (t * (φ - θ))) *
          (1 + omegaTrans (along1 (t * d))) := by
  rw [lineBody_placed, lineBody_placed, between, CliffordAlgebra.reverse.map_mul]
  set Tc := 1 + omegaTrans (along1 (t * c))
  set Td := 1 + omegaTrans (along1 (t * d))
  have hsum : -(t * θ) + t * φ = t * (φ - θ) := by ring
  calc
    reverse Tc * reverse (rotorTorsion (pureBoost (t * θ))) *
          (rotorTorsion (pureBoost (t * φ)) * Td)
        = reverse Tc * (reverse (rotorTorsion (pureBoost (t * θ))) *
            rotorTorsion (pureBoost (t * φ))) * Td := by
          rw [mul_assoc, mul_assoc,
            ← mul_assoc (reverse (rotorTorsion (pureBoost (t * θ))))
              (rotorTorsion (pureBoost (t * φ))) Td]
    _ = reverse Tc * rotorTorsion (pureBoost (t * (φ - θ))) * Td := by
          rw [reverse_rotorTorsion_pureBoost_eq, rotorTorsion_pureBoost_mul, hsum]

private theorem along1_sub (a b : ℝ) :
    omegaTrans (along1 a) - omegaTrans (along1 b) = omegaTrans (along1 (a - b)) := by
  rw [omegaTrans_sub]
  exact omegaTrans_eq_of_lambda fun μ => by
    fin_cases μ <;> simp [along1]

private theorem translator_reverse (p : TransParams) :
    reverse (1 + omegaTrans p) = 1 - omegaTrans p := by
  rw [CliffordAlgebra.reverse.map_add, CliffordAlgebra.reverse.map_one, reverse_omegaTrans,
    sub_eq_add_neg]

private theorem translator_unitary (p : TransParams) :
    (1 + omegaTrans p) * reverse (1 + omegaTrans p) = 1 := by
  rw [translator_reverse]
  have hsq : omegaTrans p * omegaTrans p = 0 := omegaTrans_sq p
  calc
    (1 + omegaTrans p) * (1 - omegaTrans p)
        = 1 + omegaTrans p - (omegaTrans p + omegaTrans p * omegaTrans p) := by
          rw [mul_sub, mul_one, add_mul, one_mul]
    _ = 1 + omegaTrans p - (omegaTrans p + 0) := by rw [hsq]
    _ = 1 := by rw [add_zero, add_sub_cancel_right]

private theorem translator_difference (c d : ℝ) :
    reverse (1 + omegaTrans (along1 c)) * (1 + omegaTrans (along1 d)) =
      1 + omegaTrans (along1 (d - c)) := by
  rw [translator_reverse]
  have hmul : omegaTrans (along1 c) * omegaTrans (along1 d) = 0 := omegaTrans_mul _ _
  calc
    (1 - omegaTrans (along1 c)) * (1 + omegaTrans (along1 d))
        = 1 + omegaTrans (along1 d) -
            (omegaTrans (along1 c) + omegaTrans (along1 c) * omegaTrans (along1 d)) := by
          rw [sub_mul, one_mul, mul_add, mul_one]
    _ = 1 + omegaTrans (along1 d) - (omegaTrans (along1 c) + 0) := by rw [hmul]
    _ = 1 + (omegaTrans (along1 d) - omegaTrans (along1 c)) := by
          rw [add_zero]
          abel
    _ = 1 + omegaTrans (along1 (d - c)) := by rw [along1_sub]

/-- The offset ledger is the translator of the speed difference. The torsions do not appear. -/
theorem line_ledger (θ c φ d h : ℝ) :
    between (placedAt (step (lineBody θ c) h) 0) (placedAt (step (lineBody φ d) h) 0) =
      1 + omegaTrans (along1 (h * (d - c))) := by
  have hoff (ψ s : ℝ) : (step (lineBody ψ s) h).offset = along1 (h * s) := by
    simp only [step, TranslatorStep.steppedOffset, lineBody]
    congr
    funext μ
    fin_cases μ <;> simp [zeroTrans, along1]
  have hplaced (ψ s : ℝ) :
      placedAt (step (lineBody ψ s) h) 0 = 1 + omegaTrans (along1 (h * s)) := by
    rw [placedAt, hoff]
    simp [placedPath, placedRight, placedOffset, exp_zero, zero_smul, add_zero]
  rw [hplaced θ c, hplaced φ d, between]
  have hraw := translator_difference (h * c) (h * d)
  have hcoeff : h * d - h * c = h * (d - c) := by ring
  simpa [hcoeff] using hraw

/-- On one shared rapidity the rotor is the unit, and the ledger is the space. -/
theorem shared_line_is_ledger (θ c d h : ℝ) :
    between (placedAt (lineBody θ c) h) (placedAt (lineBody θ d) h) =
      between (placedAt (step (lineBody θ c) h) 0) (placedAt (step (lineBody θ d) h) 0) :=
  (step_relative_motor (a := lineBody θ c) (b := lineBody θ d) rfl h).symm

/-- A nontrivial relative rotor does not cancel, so the motors are not the ledger. -/
theorem distinct_not_ledger {θ φ c d t : ℝ}
    (hR : rotorTorsion (pureBoost (t * (φ - θ))) ≠ 1) :
    between (placedAt (lineBody θ c) t) (placedAt (lineBody φ d) t) ≠
      between (placedAt (step (lineBody θ c) t) 0)
        (placedAt (step (lineBody φ d) t) 0) := by
  intro h
  rw [line_between, line_ledger] at h
  set R := rotorTorsion (pureBoost (t * (φ - θ)))
  set Tc := 1 + omegaTrans (along1 (t * c))
  set Td := 1 + omegaTrans (along1 (t * d))
  have hshift : reverse Tc * Td = 1 + omegaTrans (along1 (t * (d - c))) := by
    have hraw := translator_difference (t * c) (t * d)
    have hcoeff : t * d - t * c = t * (d - c) := by ring
    simpa [Tc, Td, hcoeff] using hraw
  have hstep : reverse Tc * R * Td = reverse Tc * Td := by rw [h, hshift]
  have hTc : Tc * reverse Tc = 1 := translator_unitary (along1 (t * c))
  have hTd : Td * reverse Td = 1 := translator_unitary (along1 (t * d))
  have hpass : R * Td = Td := by
    calc
      R * Td = (Tc * reverse Tc) * (R * Td) := by rw [hTc, one_mul]
      _ = Tc * (reverse Tc * (R * Td)) := by rw [mul_assoc]
      _ = Tc * ((reverse Tc * R) * Td) := by rw [← mul_assoc (reverse Tc) R Td]
      _ = Tc * (reverse Tc * Td) := by rw [hstep]
      _ = (Tc * reverse Tc) * Td := by rw [← mul_assoc]
      _ = Td := by rw [hTc, one_mul]
  have hR1 : R = 1 := by
    calc
      R = R * (Td * reverse Td) := by rw [hTd, mul_one]
      _ = R * Td * reverse Td := by rw [← mul_assoc]
      _ = Td * reverse Td := by rw [hpass]
      _ = 1 := hTd
  exact hR hR1

theorem sample_not_ledger :
    between (placedAt slow 1) (placedAt fast 1) ≠
      between (placedAt (step slow 1) 0) (placedAt (step fast 1) 0) := by
  have hφ : (0 : ℝ) < 1 * (3 - 1) := by norm_num
  exact distinct_not_ledger (RelationalMotor.rotorTorsion_pureBoost_ne_one hφ)

theorem sample_ledger :
    between (placedAt (step slow 1) 0) (placedAt (step fast 1) 0) =
      1 + omegaTrans (along1 2) := by
  have h := line_ledger (θ := 1) (c := 1) (φ := 3) (d := 3) (h := 1)
  have hcoeff : (1 : ℝ) * (3 - 1) = 2 := by norm_num
  simpa [slow, fast, lineBody, hcoeff] using h

theorem coast_keeps_velocity_sum (a b c : PlacedBody) (h : ℝ) (μ : Fin 4) :
    velocitySum (step a h) (step b h) (step c h) μ = velocitySum a b c μ := by
  simp [velocitySum, step]

theorem sample_velocity_sum (h : ℝ) :
    velocitySum (step slow h) (step mid h) (step fast h) 1 = 6 ∧
      velocitySum slow mid fast 0 = 0 := by
  constructor
  · simp [velocitySum, step, slow, mid, fast, lineBody, along1]
    norm_num
  · simp [velocitySum, slow, mid, fast, lineBody, along1]

theorem sample_time_coefficients :
    slow.velocity.lambda 0 = 0 ∧ mid.velocity.lambda 0 = 0 ∧ fast.velocity.lambda 0 = 0 := by
  simp [slow, mid, fast, lineBody, along1]

/-- The coefficient sum is a translator. The outer space is unitary, so the two differ. -/
theorem velocity_sum_not_pair :
    omegaTrans ⟨fun μ => velocitySum slow mid fast μ⟩ ≠
      between (placedAt slow 1) (placedAt fast 1) := by
  intro h
  have ha : placedAt slow 1 * reverse (placedAt slow 1) = 1 := by
    simpa [placedAt, slow, lineBody] using
      placedPath_unitary ⟨pureBoost 1, along1 1⟩ zeroTrans 1
  have hb : placedAt fast 1 * reverse (placedAt fast 1) = 1 := by
    simpa [placedAt, fast, lineBody] using
      placedPath_unitary ⟨pureBoost 3, along1 3⟩ zeroTrans 1
  have hra : reverse (placedAt slow 1) * placedAt slow 1 = 1 :=
    reverse_mul_of_mul_reverse ha
  have hunit : between (placedAt slow 1) (placedAt fast 1) *
      reverse (between (placedAt slow 1) (placedAt fast 1)) = 1 := by
    set A := placedAt slow 1
    set B := placedAt fast 1
    calc
      between A B * reverse (between A B) = between A B * between B A := by
        rw [between_symm]
      _ = (reverse A * B) * (reverse B * A) := by rw [between, between]
      _ = reverse A * (B * (reverse B * A)) := by rw [mul_assoc]
      _ = reverse A * ((B * reverse B) * A) := by rw [← mul_assoc B (reverse B) A]
      _ = reverse A * (1 * A) := by rw [hb]
      _ = reverse A * A := by rw [one_mul]
      _ = 1 := hra
  have hsum : omegaTrans ⟨fun μ => velocitySum slow mid fast μ⟩ =
      omegaTrans (along1 6) := by
    apply omegaTrans_eq_of_lambda
    intro μ
    fin_cases μ <;> simp [velocitySum, slow, mid, fast, lineBody, along1]
    norm_num
  rw [← h, hsum] at hunit
  have hrevω : reverse (omegaTrans (along1 6)) = -omegaTrans (along1 6) :=
    reverse_omegaTrans (along1 6)
  have hsq : omegaTrans (along1 6) * omegaTrans (along1 6) = 0 := omegaTrans_sq (along1 6)
  rw [hrevω, mul_neg, hsq, neg_zero] at hunit
  exact zero_ne_one hunit

/-- The coast fixes every velocity. An exchange keeps the outer sum and changes the difference. -/
theorem exchange_not_coast :
    (exchange slow (-1)).velocity.lambda 1 + (exchange fast 1).velocity.lambda 1 =
      slow.velocity.lambda 1 + fast.velocity.lambda 1 ∧
      (exchange fast 1).velocity.lambda 1 - (exchange slow (-1)).velocity.lambda 1 ≠
        (step fast 1).velocity.lambda 1 - (step slow 1).velocity.lambda 1 := by
  refine ⟨?_, ?_⟩
  · simp [exchange, addVelocity, slow, fast, lineBody, along1]
    ring
  · intro h
    simp [exchange, addVelocity, slow, fast, lineBody, along1, step] at h
    norm_num at h

theorem outer_separation_accel (t : ℝ) :
    deriv (deriv (fun s => separationCoefficient slow.offset fast.offset slow.velocity
      fast.velocity s 1)) t = 0 :=
  separation_accel slow fast 1 t

/-- Both readings compose through the middle body. Composition does not identify them. -/
theorem coast_splits :
    between (placedAt slow 1) (placedAt mid 1) * between (placedAt mid 1) (placedAt fast 1) =
      between (placedAt slow 1) (placedAt fast 1) ∧
      between (placedAt (step slow 1) 0) (placedAt (step mid 1) 0) *
          between (placedAt (step mid 1) 0) (placedAt (step fast 1) 0) =
        between (placedAt (step slow 1) 0) (placedAt (step fast 1) 0) ∧
        between (placedAt (step slow 1) 0) (placedAt (step fast 1) 0) =
          1 + omegaTrans (along1 2) ∧
          between (placedAt slow 1) (placedAt fast 1) ≠
            between (placedAt (step slow 1) 0) (placedAt (step fast 1) 0) ∧
            velocitySum (step slow 1) (step mid 1) (step fast 1) 1 = 6 ∧
              omegaTrans ⟨fun μ => velocitySum slow mid fast μ⟩ ≠
                between (placedAt slow 1) (placedAt fast 1) := by
  have hcomp := advance_composes slow mid fast 0 1
  rw [zero_add] at hcomp
  exact ⟨hcomp, step_composes slow mid fast 1, sample_ledger, sample_not_ledger,
    (sample_velocity_sum 1).1, velocity_sum_not_pair⟩

end DoubleSpacetime.Gravity.FamilyCoast

end
