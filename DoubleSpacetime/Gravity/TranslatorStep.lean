import DoubleSpacetime.Gravity.RepulsionMomentum

/-!
# The translational step of a finite family

A body in this step is a torsion, an offset translator, and a velocity translator. The step of
duration `h` replaces the offset coefficient by `offset + h · velocity` and leaves the torsion and
the velocity fixed. Steps add. On one shared torsion the relative motor of the updated bodies, read
at parameter `0`, is the relative motor of the original bodies at parameter `h`. Through a third
body the motors of those updated offsets still compose. Those motors are the pairwise spaces while
the torsion is shared. `FamilyStep` is the step once the torsions differ. The separation
coefficient along this step accelerates by zero, and the commutator of each
body is unchanged because the offset does not enter it.

The absolute motor is not that offset. `placedAt (step b h) 0` drops the rotor that `placedAt b h`
has accumulated. A pure rotation on axis `1` makes the refusal sharp: the body-frame translational
coefficient grows on `e₃`, and one step that adds it to the translator coefficient leaves the axis.
The translator coefficient stays on `e₁`.

The chart term is not an increment of this step. On the sample of speeds `1` and `3` the separation
coefficient goes from `2` to `4` in one unit of the parameter. The Verlet update that adds half the
chart term does not. Opposite chart kicks conserve the sum of the two velocity coefficients and
change their difference, so that cancellation is not the translator law. No mass is assigned, and
`ℓ` stays an input.
-/

noncomputable section

namespace DoubleSpacetime.Gravity.TranslatorStep

open CliffordAlgebra Generators NormedSpace Operations
open Motor Amplification Sandwich
open KillingAxis (lorentzAct)
open MotorForce (bodyTransCoefficient motorForceBivector motorForceCoefficient
  translatorCoefficient)
open RelationalMotor (along1 between between_comp between_shared omegaTrans_zero placedPath
  placedPath_unitary separationCoefficient separationCoefficient_accel zeroTrans)
open RepulsionMomentum (pair_momentum_across_chart_layer sampleLength)

/-- One body: torsion, offset translator, velocity translator. -/
structure PlacedBody where
  torsion : TorsionParams
  offset : TransParams
  velocity : TransParams

/-- Offset after duration `h`: `x + h v`. -/
def steppedOffset (b : PlacedBody) (h : ℝ) : TransParams where
  lambda := fun μ => b.offset.lambda μ + h * b.velocity.lambda μ

/-- Translational step. The torsion and the velocity translator stay. -/
def step (b : PlacedBody) (h : ℝ) : PlacedBody where
  torsion := b.torsion
  offset := steppedOffset b h
  velocity := b.velocity

/-- The motor of a body at flow parameter `t`, from its stored offset. -/
def placedAt (b : PlacedBody) (t : ℝ) : PGA :=
  placedPath ⟨b.torsion, b.velocity⟩ b.offset t

/-- Speeds `1` and `3` on the unit boost, released from the unit. -/
def coastSlow : PlacedBody :=
  ⟨pureBoost 1, zeroTrans, along1 1⟩

def coastFast : PlacedBody :=
  ⟨pureBoost 1, zeroTrans, along1 3⟩

/-- Unit rotation on axis `1`, unit shift along `e₁`. -/
def spinShift : OmegaParams :=
  ⟨pureRotation1 1, along1 1⟩

/-- The same rotation, released from the unit. -/
def spinBody : PlacedBody :=
  ⟨pureRotation1 1, zeroTrans, along1 1⟩

/-- Add a translator to the velocity coefficient. -/
def addVelocity (b : PlacedBody) (δ : TransParams) : PlacedBody where
  torsion := b.torsion
  offset := b.offset
  velocity := ⟨fun μ => b.velocity.lambda μ + δ.lambda μ⟩

/-- Chart kick along `e₁`, of signed size `c`. -/
def chartKick (b : PlacedBody) (c : ℝ) : PlacedBody :=
  addVelocity b (along1 c)

/-- Verlet update of one scalar: `s + h v + h²/2 F`. -/
def verletComponent (s v force h : ℝ) : ℝ :=
  s + h * v + h ^ 2 / 2 * force

theorem step_torsion (b : PlacedBody) (h : ℝ) : (step b h).torsion = b.torsion := rfl

theorem step_velocity (b : PlacedBody) (h : ℝ) : (step b h).velocity = b.velocity := rfl

theorem step_add (b : PlacedBody) (h k : ℝ) : step (step b h) k = step b (h + k) := by
  cases b
  simp only [step, steppedOffset]
  congr 1
  congr
  funext μ
  ring

theorem step_force (b : PlacedBody) (h : ℝ) :
    motorForceBivector ⟨(step b h).torsion, (step b h).velocity⟩ =
      motorForceBivector ⟨b.torsion, b.velocity⟩ := by
  simp [step]

theorem separation_accel (a b : PlacedBody) (μ : Fin 4) (t : ℝ) :
    deriv (deriv (fun s => separationCoefficient a.offset b.offset a.velocity b.velocity s μ)) t =
      0 :=
  separationCoefficient_accel a.offset b.offset a.velocity b.velocity μ t

/-- On one shared torsion, the updated offsets at parameter `0` are the original space at `h`. -/
theorem step_relative_motor {a b : PlacedBody} (hshare : a.torsion = b.torsion) (h : ℝ) :
    between (placedAt (step a h) 0) (placedAt (step b h) 0) =
      between (placedAt a h) (placedAt b h) := by
  unfold placedAt
  rw [step_torsion, step_torsion, step_velocity, step_velocity, hshare]
  rw [between_shared b.torsion (step a h).offset (step b h).offset a.velocity b.velocity 0,
    between_shared b.torsion a.offset b.offset a.velocity b.velocity h]
  apply congrArg (fun z => (1 : PGA) + omegaTrans ⟨z⟩)
  ext μ
  simp only [separationCoefficient, step, steppedOffset]
  ring

/-- Absolute offsets compose. The middle body stays unitary after the step. -/
theorem step_composes (a b c : PlacedBody) (h : ℝ) :
    between (placedAt (step a h) 0) (placedAt (step b h) 0) *
        between (placedAt (step b h) 0) (placedAt (step c h) 0) =
      between (placedAt (step a h) 0) (placedAt (step c h) 0) := by
  exact between_comp (placedPath_unitary ⟨(step b h).torsion, (step b h).velocity⟩
    (step b h).offset 0)

theorem coast_step_separation :
    separationCoefficient (step coastSlow 1).offset (step coastFast 1).offset
        coastSlow.velocity coastFast.velocity 0 1 =
      2 ∧
    (step coastFast 1).velocity.lambda 1 - (step coastSlow 1).velocity.lambda 1 = 2 ∧
      deriv (deriv (fun s => separationCoefficient coastSlow.offset coastFast.offset
        coastSlow.velocity coastFast.velocity s 1)) 1 = 0 := by
  have hpair := pair_momentum_across_chart_layer
  refine ⟨?_, ?_, ?_⟩
  · simp [coastSlow, coastFast, separationCoefficient, step, steppedOffset, zeroTrans, along1]
    norm_num
  · simp [coastSlow, coastFast, step, along1]
    norm_num
  · simpa [coastSlow, coastFast, zeroTrans, along1] using hpair.2.2.2.2.2.2.2.2.2.2.2.1

/-! ### The body-frame coefficient is not the translator increment -/

theorem spinShift_forceCoefficient :
    motorForceCoefficient spinShift = ![0, 0, 0, -1] := by
  ext μ
  fin_cases μ <;> simp [motorForceCoefficient, spinShift, lorentzAct, pureRotation1, along1]

theorem spinShift_body (t : ℝ) :
    bodyTransCoefficient spinShift t = ![0, 1, 0, -t] := by
  ext μ
  rw [bodyTransCoefficient, spinShift_forceCoefficient]
  fin_cases μ <;> simp [spinShift, along1]

theorem spinShift_translator (t : ℝ) :
    translatorCoefficient spinShift t = ![0, t, 0, 0] := by
  ext μ
  fin_cases μ <;> simp [translatorCoefficient, spinShift, along1]

/-- One Euler step that adds the body-frame coefficient leaves `e₁`. The translator does not. -/
theorem bodyFrame_step_ne_translator :
    (fun μ => translatorCoefficient spinShift 1 μ + bodyTransCoefficient spinShift 1 μ) ≠
      translatorCoefficient spinShift 2 := by
  intro h
  have h3 := congrFun h 3
  rw [spinShift_translator, spinShift_body, spinShift_translator] at h3
  simp at h3

theorem spin_step_stays_on_axis (h : ℝ) :
    (step spinBody h).offset.lambda 3 = 0 ∧
      (step spinBody h).velocity = along1 1 ∧
        bodyTransCoefficient spinShift h 3 = -h := by
  refine ⟨?_, ?_, ?_⟩
  · simp [step, steppedOffset, spinBody, zeroTrans, along1]
  · rfl
  · rw [spinShift_body]
    simp

private theorem sin_one_ne_zero : Real.sin 1 ≠ 0 := by
  intro hs
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with hneg | hzero | hpos
  · have hlt : (n : ℝ) * Real.pi < 0 :=
      mul_neg_of_neg_of_pos (by exact_mod_cast hneg) Real.pi_pos
    linarith
  · rw [hzero, Int.cast_zero, zero_mul] at hn
    exact one_ne_zero hn.symm
  · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt hpos)
    have hmul : Real.pi ≤ (n : ℝ) * Real.pi := by
      simpa using mul_le_mul_of_nonneg_right hge Real.pi_pos.le
    linarith

theorem rotor_spin_ne_one : rotorTorsion (pureRotation1 1) ≠ 1 := by
  intro h
  have hfix : sandwich (rotorTorsion (pureRotation1 1)) (null 3) = null 3 := by
    rw [h, sandwich_one]
  exact sandwich_pureRotation1_null3_ne_of_sin sin_one_ne_zero hfix

theorem step_spin_offset : (step spinBody 1).offset = along1 1 := by
  simp only [step, steppedOffset, spinBody]
  congr
  funext μ
  fin_cases μ <;> simp [zeroTrans, along1]

/-- Updating the offset and discarding the accumulated rotor is not the advanced motor. -/
theorem step_drops_rotor :
    placedAt (step spinBody 1) 0 ≠ placedAt spinBody 1 := by
  intro h
  have hstep : placedAt (step spinBody 1) 0 = 1 + omegaTrans (along1 1) := by
    simp [placedAt, step_spin_offset, placedPath, RelationalMotor.placedRight,
      RelationalMotor.placedOffset, exp_zero, zero_smul, add_zero]
  have hzero : omegaTrans zeroTrans = 0 := omegaTrans_zero
  have hpath : placedAt spinBody 1 =
      exp (omegaTorsion (pureRotation1 1)) * (1 + omegaTrans (along1 1)) := by
    simp [placedAt, spinBody, placedPath, RelationalMotor.placedRight,
      RelationalMotor.placedOffset, hzero, zero_add, one_smul]
  rw [hstep, hpath] at h
  have hpath0 : placedPath ⟨pureRotation1 1, along1 1⟩ (along1 1) 0 =
      1 + omegaTrans (along1 1) := by
    simp [placedPath, RelationalMotor.placedRight, RelationalMotor.placedOffset, exp_zero,
      zero_smul, add_zero]
  have hT : (1 + omegaTrans (along1 1)) * reverse (1 + omegaTrans (along1 1)) = 1 := by
    simpa [hpath0] using placedPath_unitary ⟨pureRotation1 1, along1 1⟩ (along1 1) 0
  have hrotor : exp (omegaTorsion (pureRotation1 1)) = 1 := by
    set T := 1 + omegaTrans (along1 1)
    set E := exp (omegaTorsion (pureRotation1 1))
    have hET : T = E * T := h
    have hmul : T * reverse T = E * T * reverse T := congrArg (fun m => m * reverse T) hET
    rw [mul_assoc] at hmul
    rw [hT] at hmul
    simpa using hmul.symm
  have hrotor' : rotorTorsion (pureRotation1 1) = 1 := by
    rw [rotorTorsion_pureRotation1, ← omegaTorsion_pureRotation1]
    exact hrotor
  exact rotor_spin_ne_one hrotor'

/-! ### The chart term is not a translator increment -/

/-- Half a chart term, added to the coast from `2` to `4`, misses the translator. -/
theorem verlet_ne_separation :
    verletComponent
        (separationCoefficient zeroTrans zeroTrans (along1 1) (along1 3) 1 1)
        ((along1 3).lambda 1 - (along1 1).lambda 1)
        (gravityLayerTerm 1 sampleLength
          (separationCoefficient zeroTrans zeroTrans (along1 1) (along1 3) 1 1))
        1 ≠
      separationCoefficient zeroTrans zeroTrans (along1 1) (along1 3) 2 1 := by
  have hpair := pair_momentum_across_chart_layer
  have hpos1 := hpair.1
  have hpos2 := hpair.2.1
  have hpush := hpair.2.2.2.2.2.2.1
  have hv : (along1 3).lambda 1 - (along1 1).lambda 1 = 2 := by
    simp [along1]
    norm_num
  intro h
  rw [hpos1, hpos2, hv] at h
  have hF : 0 < gravityLayerTerm 1 sampleLength 2 := hpush
  have hverlet : verletComponent 2 2 (gravityLayerTerm 1 sampleLength 2) 1 =
      4 + gravityLayerTerm 1 sampleLength 2 / 2 := by
    unfold verletComponent
    ring
  rw [hverlet] at h
  linarith

/-- Opposite kicks along `e₁` keep the velocity sum and change the relative rate. -/
theorem thirdLaw_not_relative_rate :
    (chartKick coastSlow (-gravityLayerTerm 1 sampleLength 2)).velocity.lambda 1 +
        (chartKick coastFast (gravityLayerTerm 1 sampleLength 2)).velocity.lambda 1 =
      coastSlow.velocity.lambda 1 + coastFast.velocity.lambda 1 ∧
    (chartKick coastFast (gravityLayerTerm 1 sampleLength 2)).velocity.lambda 1 -
        (chartKick coastSlow (-gravityLayerTerm 1 sampleLength 2)).velocity.lambda 1 ≠
      (step coastFast 1).velocity.lambda 1 - (step coastSlow 1).velocity.lambda 1 := by
  have hpush := pair_momentum_across_chart_layer.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · simp [chartKick, addVelocity, coastSlow, coastFast, along1]
    ring
  · intro h
    simp [chartKick, addVelocity, coastSlow, coastFast, along1, step] at h
    linarith

end DoubleSpacetime.Gravity.TranslatorStep

end
