import DoubleSpacetime.Gravity.TranslatorStep

/-!
# The family step is the motor

A free family is read at one parameter. The step of duration `h` replaces the motor `M` of a body
by `exp(h Ω_torsion) M (1 + h Ω_velocity)`. The torsion and the velocity translator stay. Two steps
add, because the parameter adds. The pairwise spaces of the updated motors still compose through a
third body.

On one shared torsion this motor agrees with the offset ledger of `TranslatorStep`. Reading the
updated offsets at parameter `0` returns the spaces at `h`. The agreement is the shared rotor.
Three boosts of rapidities `1`, `2`, and `3`, with one common velocity along `e₁`, have one offset
after any duration, so the ledger reads the unit through the middle body. The motors at parameter
`1` leave the rotor of rapidity `2` plus the commutator of that rotor with the common translator.
The ledger drops both. The common duration is the reading parameter. On this sample both
translators have time coefficient `0`. No mass is assigned, and the chart term is not a step.
`FamilyCoast` is the same step when the speeds differ. The sum of the velocity coefficients
is not a pairwise motor.
-/

noncomputable section

namespace DoubleSpacetime.Gravity.FamilyStep

open CliffordAlgebra Generators NormedSpace Operations
open Motor Amplification Sandwich
open MotorForce (omegaTrans_smul_lambda)
open RelationalMotor (along1 between between_comp between_self omegaTrans_eq_of_lambda
  omegaTrans_zero placedOffset placedPath placedPath_unitary placedRight reverse_omegaTrans
  zeroTrans)
open TranslatorStep (PlacedBody coastFast coastSlow placedAt step step_relative_motor steppedOffset)

/-- Free step of one motor. The generators stay, and the duration multiplies each of them. -/
theorem advance_motor (b : PlacedBody) (t h : ℝ) :
    exp (h • omegaTorsion b.torsion) * placedAt b t * (1 + h • omegaTrans b.velocity) =
      placedAt b (t + h) := by
  set A := omegaTorsion b.torsion
  set V := omegaTrans b.velocity
  have hAt (s : ℝ) :
      placedAt b s = exp (s • A) * (1 + (omegaTrans b.offset + s • V)) := by
    simp [placedAt, placedPath, placedRight, placedOffset, A, V]
  have hc : Commute (h • A) (t • A) := ((Commute.refl A).smul_left h).smul_right t
  have hexp : exp (h • A) * exp (t • A) = exp ((t + h) • A) := by
    rw [← exp_add_of_commute hc, ← add_smul, add_comm h t]
  have hkill : (omegaTrans b.offset + t • V) * V = 0 := by
    rw [add_mul, omegaTrans_mul, smul_mul_assoc, omegaTrans_sq, smul_zero, add_zero]
  have hshift : (omegaTrans b.offset + t • V) * (h • V) = 0 := by
    rw [mul_smul_comm, hkill, smul_zero]
  have hoff :
      (1 + (omegaTrans b.offset + t • V)) * (1 + h • V) =
        1 + (omegaTrans b.offset + (t + h) • V) := by
    set off := omegaTrans b.offset + t • V
    have hshift' : off * (h • V) = 0 := hshift
    calc
      (1 + off) * (1 + h • V) = 1 * (1 + h • V) + off * (1 + h • V) := by rw [add_mul]
      _ = 1 + h • V + (off * 1 + off * (h • V)) := by rw [one_mul, mul_add]
      _ = 1 + h • V + (off + 0) := by rw [mul_one, hshift']
      _ = 1 + (off + h • V) := by abel
      _ = 1 + (omegaTrans b.offset + (t • V + h • V)) := by
            dsimp [off]
            abel
      _ = 1 + (omegaTrans b.offset + (t + h) • V) := by rw [← add_smul]
  rw [hAt t, hAt (t + h)]
  calc
    exp (h • A) * (exp (t • A) * (1 + (omegaTrans b.offset + t • V))) * (1 + h • V)
        = exp (h • A) * exp (t • A) *
            ((1 + (omegaTrans b.offset + t • V)) * (1 + h • V)) := by
          rw [← mul_assoc (exp (h • A)) (exp (t • A)) (1 + (omegaTrans b.offset + t • V)),
            mul_assoc]
    _ = exp ((t + h) • A) * (1 + (omegaTrans b.offset + (t + h) • V)) := by rw [hexp, hoff]

/-- Two free steps are the step of the summed duration. -/
theorem advance_add (b : PlacedBody) (t h k : ℝ) :
    exp (k • omegaTorsion b.torsion) *
        (exp (h • omegaTorsion b.torsion) * placedAt b t *
          (1 + h • omegaTrans b.velocity)) *
        (1 + k • omegaTrans b.velocity) =
      placedAt b (t + h + k) := by
  rw [advance_motor b t h, advance_motor b (t + h) k]

/-- Spaces of the updated motors compose through the middle body. -/
theorem advance_composes (a b c : PlacedBody) (t h : ℝ) :
    between (placedAt a (t + h)) (placedAt b (t + h)) *
        between (placedAt b (t + h)) (placedAt c (t + h)) =
      between (placedAt a (t + h)) (placedAt c (t + h)) :=
  between_comp (placedPath_unitary ⟨b.torsion, b.velocity⟩ b.offset (t + h))

/-- Boost of rapidity `θ`, released from the unit, with unit speed along `e₁`. -/
def boostBody (θ : ℝ) : PlacedBody :=
  ⟨pureBoost θ, zeroTrans, along1 1⟩

theorem boostBody_placed (θ t : ℝ) :
    placedAt (boostBody θ) t =
      rotorTorsion (pureBoost (t * θ)) * (1 + omegaTrans (along1 t)) := by
  have hrot : exp (t • omegaTorsion (pureBoost θ)) = rotorTorsion (pureBoost (t * θ)) := by
    rw [omegaTorsion_pureBoost, smul_smul, rotorTorsion_pureBoost]
    have hcoeff : t * (θ / 2) = (t * θ) / 2 := by ring
    rw [hcoeff]
  have hvel : t • omegaTrans (along1 1) = omegaTrans (along1 t) := by
    rw [omegaTrans_smul_lambda]
    exact omegaTrans_eq_of_lambda fun μ => by
      fin_cases μ <;> simp [along1]
  rw [placedAt, boostBody, placedPath, placedRight, placedOffset, omegaTrans_zero, zero_add,
    hrot, hvel]

/-- The offset ledger of two such boosts is the unit after every duration. -/
theorem ledger_boost_between (θ φ h : ℝ) :
    between (placedAt (step (boostBody θ) h) 0) (placedAt (step (boostBody φ) h) 0) = 1 := by
  have hoff (ψ : ℝ) : (step (boostBody ψ) h).offset = along1 h := by
    simp only [step, steppedOffset, boostBody]
    congr
    funext μ
    fin_cases μ <;> simp [zeroTrans, along1]
  have hplaced (ψ : ℝ) :
      placedAt (step (boostBody ψ) h) 0 = 1 + omegaTrans (along1 h) := by
    simp [placedAt, hoff, placedPath, placedRight, placedOffset, exp_zero, zero_smul, add_zero]
  have hunit : (1 + omegaTrans (along1 h)) * reverse (1 + omegaTrans (along1 h)) = 1 := by
    set ω := omegaTrans (along1 h)
    have hrev : reverse (1 + ω) = 1 - ω := by
      rw [CliffordAlgebra.reverse.map_add, CliffordAlgebra.reverse.map_one, reverse_omegaTrans,
        sub_eq_add_neg]
    have hsq : ω * ω = 0 := omegaTrans_sq (along1 h)
    rw [hrev]
    calc
      (1 + ω) * (1 - ω) = 1 + ω - (ω + ω * ω) := by
        rw [mul_sub, mul_one, add_mul, one_mul]
      _ = 1 + ω - (ω + 0) := by rw [hsq]
      _ = 1 := by rw [add_zero, add_sub_cancel_right]
  rw [hplaced θ, hplaced φ, between_self hunit]

theorem boost_pair (t : ℝ) :
    between (placedAt (boostBody 1) t) (placedAt (boostBody 3) t) =
      reverse (1 + omegaTrans (along1 t)) * rotorTorsion (pureBoost (2 * t)) *
        (1 + omegaTrans (along1 t)) := by
  rw [boostBody_placed, boostBody_placed, between, CliffordAlgebra.reverse.map_mul]
  set T := 1 + omegaTrans (along1 t)
  have hsum : -(t * 1) + t * 3 = 2 * t := by ring
  calc
    reverse T * reverse (rotorTorsion (pureBoost (t * 1))) *
          (rotorTorsion (pureBoost (t * 3)) * T)
        = reverse T * (reverse (rotorTorsion (pureBoost (t * 1))) *
            rotorTorsion (pureBoost (t * 3))) * T := by
          rw [mul_assoc, mul_assoc,
            ← mul_assoc (reverse (rotorTorsion (pureBoost (t * 1))))
              (rotorTorsion (pureBoost (t * 3))) T]
    _ = reverse T * rotorTorsion (pureBoost (2 * t)) * T := by
          rw [reverse_rotorTorsion_pureBoost_eq, rotorTorsion_pureBoost_mul, hsum]

/-- The common translator remains as the commutator with the relative rotor. -/
theorem boost_pair_residue :
    between (placedAt (boostBody 1) 1) (placedAt (boostBody 3) 1) =
      rotorTorsion (pureBoost 2) +
        rotorTorsion (pureBoost 2) * omegaTrans (along1 1) -
          omegaTrans (along1 1) * rotorTorsion (pureBoost 2) := by
  have hcoeff : (2 : ℝ) * 1 = 2 := by ring
  rw [boost_pair, hcoeff]
  set R := rotorTorsion (pureBoost 2)
  set ω := omegaTrans (along1 1)
  have hrev : reverse (1 + ω) = 1 - ω := by
    rw [CliffordAlgebra.reverse.map_add, CliffordAlgebra.reverse.map_one, reverse_omegaTrans,
      sub_eq_add_neg]
  have hsq : ω * R * ω = 0 := omegaTrans_mul_mul (along1 1) R
  rw [hrev]
  calc
    (1 - ω) * R * (1 + ω) = (1 - ω) * (R + R * ω) := by rw [mul_assoc, mul_add, mul_one]
    _ = R + R * ω - (ω * R + ω * (R * ω)) := by
          rw [sub_mul, one_mul, mul_add]
    _ = R + R * ω - (ω * R + ω * R * ω) := by rw [mul_assoc]
    _ = R + R * ω - (ω * R + 0) := by rw [hsq]
    _ = R + R * ω - ω * R := by rw [add_zero]

private theorem null_coeff_zero {l : Fin 4 → ℝ}
    (hsum : ∑ μ : Fin 4, l μ • null μ = 0) (μ : Fin 4) : l μ = 0 := by
  have hli := Fintype.linearIndependent_iff.mp BivectorBasis.linearIndependent_null l hsum
  exact hli μ

private theorem sinh_two_ne_zero : Real.sinh 2 ≠ 0 := by
  intro h
  have hpos : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  exact hpos.ne' h

/-- The commutator is the boost of `N₁`. It does not vanish. -/
theorem boost_pair_ne_rotor :
    between (placedAt (boostBody 1) 1) (placedAt (boostBody 3) 1) ≠
      rotorTorsion (pureBoost 2) := by
  intro h
  have hres := boost_pair_residue
  set R := rotorTorsion (pureBoost 2)
  set ω := omegaTrans (along1 1)
  rw [hres] at h
  have hcomm : R * ω = ω * R := by
    have hdiff : R + R * ω - ω * R - R = 0 := sub_eq_zero.mpr h
    have hzero : R * ω - ω * R = 0 := by
      have hre : R * ω - ω * R = R + R * ω - ω * R - R := by abel
      rw [hre, hdiff]
    exact sub_eq_zero.mp hzero
  have hunit : R * reverse R = 1 := rotor_unitary (pureBoost 2)
  have hsand : sandwich R ω = ω := by
    rw [sandwich]
    calc
      R * ω * reverse R = ω * R * reverse R := by rw [hcomm]
      _ = ω * (R * reverse R) := by rw [mul_assoc]
      _ = ω := by rw [hunit, mul_one]
  have hhalf : ω = (1 / 2 : ℝ) • null 1 := by
    simp only [ω, omegaTrans, along1, Fin.sum_univ_four]
    simp
  have hnull : sandwich R (null 1) = null 1 := by
    have hscaled : (1 / 2 : ℝ) • sandwich R (null 1) = (1 / 2 : ℝ) • null 1 := by
      rw [← sandwich_smul, ← hhalf]
      exact hsand
    have htwo := congrArg (fun z : PGA => (2 : ℝ) • z) hscaled
    simp only [smul_smul] at htwo
    norm_num at htwo
    simpa using htwo
  have hboost := sandwich_pureBoost_null1 2
  rw [hnull] at hboost
  have hzero : Real.sinh 2 • null 0 + (Real.cosh 2 - 1) • null 1 = 0 := by
    have heq : Real.sinh 2 • null 0 + Real.cosh 2 • null 1 = null 1 := hboost.symm
    calc
      Real.sinh 2 • null 0 + (Real.cosh 2 - 1) • null 1
          = Real.sinh 2 • null 0 + Real.cosh 2 • null 1 - null 1 := by
            rw [sub_smul, one_smul]
            abel
      _ = null 1 - null 1 := by rw [heq]
      _ = 0 := sub_self _
  let l : Fin 4 → ℝ := fun μ =>
    match μ with
    | 0 => Real.sinh 2
    | 1 => Real.cosh 2 - 1
    | _ => 0
  have hsum : ∑ μ : Fin 4, l μ • null μ = 0 := by
    rw [Fin.sum_univ_four]
    simpa [l] using hzero
  have h0 : l 0 = 0 := null_coeff_zero hsum 0
  exact sinh_two_ne_zero (by simp [l] at h0)

theorem boost_pair_ne_one :
    between (placedAt (boostBody 1) 1) (placedAt (boostBody 3) 1) ≠ 1 := by
  intro h
  have hpair := boost_pair 1
  have hcoeff : (2 : ℝ) * 1 = 2 := by ring
  rw [hcoeff] at hpair
  set T := 1 + omegaTrans (along1 1)
  set R := rotorTorsion (pureBoost 2)
  rw [hpair] at h
  have hrev : reverse T = 1 - omegaTrans (along1 1) := by
    rw [CliffordAlgebra.reverse.map_add, CliffordAlgebra.reverse.map_one, reverse_omegaTrans,
      sub_eq_add_neg]
  have hsq : omegaTrans (along1 1) * omegaTrans (along1 1) = 0 := omegaTrans_sq (along1 1)
  have hT : T * reverse T = 1 := by
    rw [hrev]
    set ω := omegaTrans (along1 1)
    calc
      (1 + ω) * (1 - ω) = 1 + ω - (ω + ω * ω) := by
        rw [mul_sub, mul_one, add_mul, one_mul]
      _ = 1 + ω - (ω + 0) := by rw [hsq]
      _ = 1 := by rw [add_zero, add_sub_cancel_right]
  have hR : R = 1 := by
    have hRT : R * T = T := by
      calc
        R * T = (T * reverse T) * (R * T) := by rw [hT, one_mul]
        _ = T * (reverse T * (R * T)) := by rw [mul_assoc]
        _ = T * ((reverse T * R) * T) := by rw [← mul_assoc (reverse T) R T]
        _ = T * 1 := by rw [h]
        _ = T := by rw [mul_one]
    calc
      R = R * (T * reverse T) := by rw [hT, mul_one]
      _ = R * T * reverse T := by rw [← mul_assoc]
      _ = T * reverse T := by rw [hRT]
      _ = 1 := hT
  exact RelationalMotor.rotorTorsion_pureBoost_ne_one (by norm_num : (0 : ℝ) < 2) hR

/-- On one shared torsion the ledger is the space. -/
theorem shared_ledger_is_space :
    between (placedAt (step coastSlow 1) 0) (placedAt (step coastFast 1) 0) =
      between (placedAt coastSlow 1) (placedAt coastFast 1) :=
  step_relative_motor (a := coastSlow) (b := coastFast) rfl 1

/-- Three distinct boosts. The ledger composite is the unit. The motor composite is not. -/
theorem family_not_offset_ledger :
    between (placedAt (step (boostBody 1) 1) 0) (placedAt (step (boostBody 2) 1) 0) *
        between (placedAt (step (boostBody 2) 1) 0) (placedAt (step (boostBody 3) 1) 0) = 1 ∧
      between (placedAt (boostBody 1) 1) (placedAt (boostBody 2) 1) *
          between (placedAt (boostBody 2) 1) (placedAt (boostBody 3) 1) ≠ 1 ∧
        between (placedAt (boostBody 1) 1) (placedAt (boostBody 3) 1) =
          rotorTorsion (pureBoost 2) + rotorTorsion (pureBoost 2) * omegaTrans (along1 1) -
            omegaTrans (along1 1) * rotorTorsion (pureBoost 2) ∧
          between (placedAt (boostBody 1) 1) (placedAt (boostBody 3) 1) ≠
            rotorTorsion (pureBoost 2) ∧
            (boostBody 1).velocity.lambda 0 = 0 ∧ (boostBody 3).velocity.lambda 0 = 0 := by
  refine ⟨?_, ?_, boost_pair_residue, boost_pair_ne_rotor, ?_, ?_⟩
  · rw [ledger_boost_between, ledger_boost_between, one_mul]
  · intro h
    have hcomp := advance_composes (boostBody 1) (boostBody 2) (boostBody 3) 0 1
    rw [zero_add] at hcomp
    exact boost_pair_ne_one (hcomp.symm.trans h)
  · simp [boostBody, along1]
  · simp [boostBody, along1]

end DoubleSpacetime.Gravity.FamilyStep

end
