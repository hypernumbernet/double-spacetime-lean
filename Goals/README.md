# Goals — Lean target statements

This directory is **isolated** from the proved library under `DoubleSpacetime/`.
A target is a `theorem` whose statement is a `Prop` from the main library.
Policy: see [`POLICY.md`](POLICY.md).

Build: `lake build Goals` (sorry allowed). The default `lake build` does not
include this library.

Open `sorry` count: **18** (`scripts/count_goals.sh`): twelve Diophantine
leaves and bridges plus six gravity targets (RN↔DST and atomic model;
see `Goals/Gravity/` and `docs/audit-2026-12.md`). A physics aim below is
not a Lean Goal until the main library defines its `Prop`.

## Work order

The current development reads one motor in three ways. Each reading is a
theorem in the main library, so none of the three is an open Goal. A later
`Prop` that uses the object of one reading as the object of another is a
refusal, recorded under [Closed and refused](#closed-and-refused). It is
not an open route, and it does not become a `sorry`.

| Reading | Proved in | The object | Refused identification |
| --- | --- | --- | --- |
| Against the unit | `MotorForce`, `MotorWorldline`, `MotorAdvance` | Body-frame acceleration is `[Ω_torsion, Ω_trans]`. On `motorPath` the translator coefficient is linear, so its acceleration vanishes, and the commutator does not depend on the flow parameter. Advance keeps that generator: both channel accelerations vanish | The commutator is not the torsional mismatch (`lagForce_not_motorForce`). The derivative of the velocity square is not the force (`velocity_square_rate_ne_force`). Reading `killingRate` off the translator clock applies the field law a second time (`killingRate_of_clock_changes`). The origin carried by `boostShift` is not the translator coefficient, and every nonzero parameter lies outside the initial light cone (`motorPath_not_causal_history`). Rebuilding the generator from the advanced motor multiplies the commutator by the square of the parameter (`motorForce_scaledState`). The written flow agrees on the common acceleration at every parameter only when the lag vanishes. The oscillator and the runaway are not this advance (`harmonic_accel_ne_motor`, `hyperbolic_accel_ne_motor`) |
| Between two particles | `RelationalMotor`, `RepulsionMomentum`, `LayerForce`, `TranslatorStep`, `FamilyStep`, `FamilyCoast` | Space is `reverse(M_a) M_b`. On one shared torsion the translator that remains is the separation coefficient, and the body velocity is the momentum. That momentum does not depend on the flow parameter, so the separation accelerates by zero. `step h` replaces an offset by `offset + h · velocity` and leaves the velocity fixed. The free family step replaces the motor `M` by `exp(h Ω_torsion) M (1 + h Ω_velocity)`. On one reading parameter the coast leaves every velocity fixed, so the sum of the coefficients is unchanged | The commutator of the joining translator is zero, and it is not the field law. The cancelled torsion is not a generator of the space (`cancelled_torsion_not_pair_force`). `gravityLayerTerm` labels the radius. `nuclear_core_not_spatial_push` places the quoted core `1/2` strictly inside the first node: the translator coasts through the core and the node, the commutator time-shifts the event, and the chart term is larger than both amplitudes. Comoving particles on the shared freeze have body velocity zero. Distinct shell boosts leave a rotor whose mismatch is not `γ_s`. Adding the body-frame coefficient, or half the chart term, is not the translator step (`bodyFrame_step_ne_translator`, `verlet_ne_separation`). Opposite chart kicks keep the velocity sum and change the relative rate (`thirdLaw_not_relative_rate`). The offset ledger of boosts `1`, `2`, and `3` with one common velocity reads the unit (`family_not_offset_ledger`). The coefficient sum is not the outer motor (`velocity_sum_not_pair`). An equal and opposite velocity increment is not the coast (`exchange_not_coast`). On speeds `1` and `3` the ledger of boosts `1` and `3` is the translator of coefficient `2`, and the motors are not that translator (`coast_splits`) |
| What a packet reads | `PositionLaw`, `MasslessSpeed`, `ShellPosition`, and the Fisher chain from `PositionInformation` through `MotorReading` | The packet reads the Euclidean sum `∑ δ_μ λ^μ`. The rotor preserves the Minkowski square `Q(λ)`. Coordinate speed equals `1` exactly when the time coefficient is nonzero and `Q` vanishes | The two scalars are different numbers, and `J` and `M` are neither. Unsigned mass does not set the translator's speed (`unsignedMass_not_lightSpeed`). For nonzero shell mass the positional fringe stays below light speed (`massive_fringe_below_light`). Vanishing `J` is not agreement on position (`shellNode_sectors_disagree`). The equal-scale node is not a Bohr radius, and the dual factor does not move the positional scalar |

A new physics `Prop` enters this index only when its object is not the
commutator against the unit, not the separation's body velocity, and not
the packet's Euclidean scalar. Until that definition lands in
`DoubleSpacetime/`, there is no physics `sorry`.

The twelve open `sorry`s are Diophantine. They are a catalogue, not this
development. Inside the catalogue the order is:

1. `fermatMixedMotorOddPrimeResidual`. The full residual is assembled from
   it. Exponents divisible by `3` or by `4` are mathlib. No further
   number-theory axiom. `FermatLastTheorem_of_mixed_motor_residual` then
   discharges classical FLT, and the Beal reduction no longer takes
   `fermatLastTheorem` as an external axiom.
2. The six Beal leaves, after that residual. Importing a further classical
   theorem to narrow a leaf updates the index and is not amplification.
3. `abcModularBridge`, then `riemannAdmissibleBridge`. The first recovers
   abc from a modular witness on the quantised log-gap, and the second is
   the off-line height statement, not mathlib's `riemannZeta`.
4. `collatzAdmissibleBridge`, `goldbachAdmissibleBridge`, and
   `polignacAdmissibleBridge` stay open and unscheduled. Each is equivalent
   to its conjecture, and a finite certificate does not shrink it.

Diagnostic or false bridges stay off this list. The amplification no-go
(layer 2) is proved. Channel length and `a₀` stay refused on the families
already in the library. `G` and `α` stay underived.

## Off the work order

These aims still have no `Prop` in the main library. A `True` placeholder
is not a substitute. None of them is one of the three readings. A definition
that identified two readings would be a refusal, not a row of this table.

The kinematic domain is already a theorem. `PaperBothSourcedEL` names a
usual force `v` and a dual force `u`, and holding the usual acceleration at
zero is the constraint `v = m(φ − θ)`. `EMControl`, `CircularHold`, and
`CircularPolarization` refuse a helicity-odd drive of `J`. No definition
identifies `u` with a laboratory field.

| Aim | Already in the library | What a definition would have to be |
| --- | --- | --- |
| Kerr window | `inducedMetric_kerr` on `Σ > 0` and `Δ > 0`, `kerrCoframe_zero_spin`, `kerr_cross_ne_azimuthBoost`. The horizon `Δ = 0` stays out | Frame dragging, or equatorial perihelion, in a named window, in the shape of the Mercury and solar-deflection theorems. The chart label is not the motor force and not the separation's acceleration |
| Closed-form evolution | The written action refuses `δ̈ + mδ = 0`. `harmonic_accel_ne_motor` and `hyperbolic_accel_ne_motor` refuse those accelerations as the motor advance. The written flow stays in the cone for every time only at a resting aligned rapidity in `[0, π/2]` | A closed form the written flow and the motor advance do not already refuse |
| Dual Hilbert lift | The packet reading is proved, from `PositionInformation` through `ShellPosition` | A theorem about a further layer. The packet's scalar is not `Q`, so the proved chain does not lift the ordinary subspace facts by itself |
| Gravity-control foundation | The image, the hold, the constraint force, and the refusal of a helicity-odd drive | A forced trajectory that changes `J` and stays admissible on a positive interval. It is not the commutator against the unit, and it is not `gravityLayerTerm`. Cancelling `J` is not a reduction of `M`. A neutral state past unsigned mass `3π²/16` has to be held. The dual force is not the phase-lock |
| Warp | Vanishing stiffness is not the vacuum (`RestMass`). A null rotation keeps the displacement on a null line (`NullRotation`). `massive_fringe_below_light` keeps the positional fringe of a massive packet below light speed | A phase velocity of a massive configuration. It is not that fringe, and it is not the coordinate speed of the translator. On a short interval the velocity exceeds the null speed, and every signal stays on the null line. No horizon and no continuum bubble. It waits on a trajectory that is not one of the three readings |

## Open `sorry` catalogue

Twelve Diophantine leaves and bridges plus six gravity targets. This
catalogue is not the work order.

| Module | Count | What is open |
| --- | ---: | --- |
| `Diophantine/Residuals.lean` | 7 | `FermatMixedMotorOddPrimeResidual` and the six Beal leaves |
| `Diophantine/Bridges.lean` | 5 | abc modular; Collatz, Goldbach, Polignac, and the critical-line bridge |
| `Gravity/ReissnerBridge.lean` | 2 | RN factor ↔ DST link; 0.5458·r_Q barrier fraction |
| `Gravity/AtomicModel.lean` | 4 | Groove depth, quantum exclusion, Bohm spectrum, shell occupancy |
| **Total** | **18** | |

### Beal leaves

Positive Beal follows from these six, together with the FLT axiom already in
the main library (`beal_conjecture_pos_of_fine_residuals_even_split`).
`IsSharedExpCubeOrFifth` is closed by `darmonMerelCube` and
`fermatSignatureNN5`: a shared divisor `n ≥ 4` beside a third exponent
divisible by `3` or by `5` is not a remaining signature. On a difference
seat `n` is odd. A cube-pair companion divisible by a prime `p ≥ 17` with
`p ≡ 2 (mod 3)` is `freitasSumTwoCubesPrime`, including a prime hypotenuse
past `10^9`. Every leaf that excludes `IsCubePairPowerShape` loses that
companion. A prime past `10^9` with `p ≡ 1 (mod 3)` stays.

| Leaf | Discharges | Still in this leaf |
| --- | --- | --- |
| `BealTwoEqualEvenSumExpGeSevenOutsideAnniSeventeenthResidual` | Even two-equal sum, via `BealTwoEqualEvenSumResidual_of_ge_seven_outside_anni` | `(10,10,23)` and `(14,14,19)`. `(22,22,7)` is Anni–Siksek (`anniSiksekDoublePrimeSum`). `(14,14,17)` is Michaud-Jacobs (`michaudJacobsPrimeSeventeenth`). A common exponent divisible by `4`, a fifth-power pair, and `IsSharedExpCubeOrFifth` have left |
| `BealTwoEqualEvenDiffOutsideFifthPairResidual` | Even two-equal difference, via `BealTwoEqualEvenDiffResidual_of_outside_fifth` | Open except the fifth-power pair `(7,10,10)`, and except the shared-exponent cut when the two left exponents share `n ≥ 4` |
| `BealTwoEqualOddOutsideFifthPairResidual` | Odd two-equal, via `BealTwoEqualOddResidual_of_outside_fifth_pair` | `(5,5,23)` and `(7,7,11)`. `(5,5,11)`, `(5,5,13)`, `(5,5,17)`, `(25,25,7)`, and `(5,5,21)` are fifth-power pairs, and `(9,7,7)` is the shared-exponent cut. A prime hypotenuse past `10^9` with `p ≡ 2 (mod 3)` is Freitas. `p ≡ 1 (mod 3)` stays |
| `BealAllDistinctOutsideFifthPairResidual` | Pairwise distinct exponents, via `BealAllDistinctExpResidual_of_outside_fifth_pair` | `(3,5,7)`. `(5,10,7)` and `(5,10,11)` are fifth-power pairs, and `(8,12,9)` is the shared-exponent cut |
| `BealEqualOddTwoFactorExpGeFiveResidual` | Equal-odd Gaussian body, via `BealEqualOddTwoFactorResidual_of_ge_five` | Open as stated |
| `BealPythagoreanUnequalOddOutsideAnniSeventeenthResidual` | Exponent-gcd `2` outside those slices, via `BealPythagoreanUnequalOddResidual_of_outside_anni` | The leaf outside the fifth-power pair `(10,10,14)`, the shared-exponent cut `(10,10,18)`, and the even-sum cuts `(22,22,14)` and `(14,14,34)` |

`FermatMixedMotorResidual` discharges classical FLT
(`FermatLastTheorem_of_mixed_motor_residual`). It follows from
`FermatMixedMotorOddPrimeResidual`. Exponents divisible by `3` or by `4`
are mathlib. Excess, the odd-prime factorisation, and the three-power
rebuild are in the main library. The odd-prime face is open. At excess `1`
the boost lower bound meets the polar radial factor.

### Live bridges

Finite certificates exist. The infinite statement is open.
`CollatzAdmissibleBridge`, `GoldbachAdmissibleBridge`, and
`PolignacAdmissibleBridge` are equivalent to their conjectures, so the
certificates do not put them on the work order.
`AbcModularBridge` and `RiemannAdmissibleBridge` are the live reductions.

| Bridge | Headline it discharges |
| --- | --- |
| `AbcModularBridge` | abc conjecture (`abc_conjecture_of_modular_bridge`) |
| `CollatzAdmissibleBridge` | Collatz (`collatz_conjecture_of_bridge`; equivalent, `collatzAdmissibleBridge_iff`) |
| `GoldbachAdmissibleBridge` | Goldbach (`goldbach_conjecture_of_bridge`; equivalent, `goldbachAdmissibleBridge_iff`) |
| `PolignacAdmissibleBridge` | Polignac, and twin primes at `k = 1` |
| `RiemannAdmissibleBridge` | Off-line positive-height statement (`riemann_hypothesis_of_bridge`). Not mathlib's `riemannZeta` |

### Assembled headlines (no `sorry`)

`Diophantine/Headlines.lean` states the eight claims and proves them from the
leaves above. The proofs are not unconditional.

| Theorem | Open leaf |
| --- | --- |
| `classical_beal_conjecture` | The six Beal leaves, and the FLT axiom in the main library |
| `fermat_last_theorem_unconditional` | `fermatMixedMotorOddPrimeResidual` |
| `abc_conjecture_unconditional` | `abcModularBridge` |
| `collatz_conjecture_unconditional` | `collatzAdmissibleBridge` |
| `goldbach_conjecture_unconditional` | `goldbachAdmissibleBridge` |
| `polignac_conjecture_unconditional` | `polignacAdmissibleBridge` |
| `twin_prime_conjecture_unconditional` | `polignacAdmissibleBridge` at `k = 1` |
| `riemann_hypothesis_unconditional` | `riemannAdmissibleBridge` |

## Not yet stateable

No definition in the main library states these claims. A `True` placeholder
is not a substitute. The three readings are proved and are not in this
table. Aims that used to carry a priority tag have left the work order; the
cell points at [Off the work order](#off-the-work-order). Untagged rows stay
deferred. Channel length and galactic `a₀` left the active order earlier:
the families that could have stated them are proved refusals.

| Pri | Topic | Claim | Missing definition |
| --- | --- | --- | --- |
| | Antiparticle | Standard Model fermion ↔ dual-sector phase; production and annihilation rates | Unified generation–sector identification |
| | Gravitational lensing | A null ray through the freeze chart, compared with a named flare | A magnification or a flare |
| | Dynamic equation | Full DST evolution in closed form | See [Off the work order](#off-the-work-order). The oscillator and the runaway are not the motor advance |
| | Beta decay | Mass excess as a class difference, with no external input | Unsigned mass-class order |
| | De Broglie | A spacetime wave, or `E/ℏ` from rest mass | Refused on the packet reading. See [Closed and refused](#closed-and-refused) |
| | Rotating masses | Perihelion or frame dragging on the Kerr chart, in a named window | See [Off the work order](#off-the-work-order). A chart window, not a motor reading |
| | Interior clocks | The beat of two clocks is the carrier's wavelength change, read against the deep-interior surplus | That identification |
| | Mach | Inertial mass from surrounding sources, with stiffness `m` derived | A definition of `m` from the source sum |
| | Galactic rotation | Flat rotation curves for a general baryonic disk, with `a₀` derived | Refused on the current families (`dst_derives_a0`). A new `Prop` has to lie outside that refusal |
| | Channel length | One scattering scale, past the sign window | Refused on scattering signs, `layerRadius`, `thresholdRadius`, the pair force, the electromagnetic ratio, and `gammaSEqual`. The pion selector does not remove `r₁` from the rest of the channel |
| | Neutron capture | A cross section growing as `1/v` | A cross section |
| | Magic-number splitting | The oscillator closures arise from the layer nodes | That derivation |
| | Surface pairs | Nucleon-pair forces across a touching surface, summed | That sum |
| | Neutron skin | A speed-dependent skin and negative scattering lengths | A close-encounter amplitude |
| | Cold-fusion entrance | Entrance frequency of the octahedral seat | A frequency |
| | Atomic radii | Measured radii match the shell seats, past an external comparison with `n²a₀` | That identification |
| | Bohr ladder | `n²a₀`, or the gross-structure ratios, from the channel factor `γ_s` | Refused as a reading of the equal-scale node (`ShellPosition`). `bohrRadiusApprox` is an SI input. `HydrogenRepulsion` puts the ratios on the constant factor `1` |
| | Electron exclusion | Pauli exclusion as the same layer mechanism that separates nucleons | An identification |
| | Curved transport | Photon transport identified with the torsional mismatch | Refused. `CurvedTransport` states that the angular bivector is not the torsional mismatch |
| | Off-equator orbits | Inclined orbits tied to the parent torsional mismatch | An identification of the `OffEquator` constants with `Ω` |
| | Faraday control | Laboratory Weinberg angle and W/Z masses | Those quantities |
| | Node clearance | Every sample stays a full step from a node | A clearance predicate beyond the first-node cap in `ShieldCeiling` |
| | Binding energy | Binding energy from the first-node clearance cap | An operator. `bindingEnergyPerNucleonMeVApprox` is an external SI label, and `NuclearLength` produces none |
| | Channel walls | Finite wall height, with layer positions fixed | A derived finite height |
| | Dual Hilbert lift | Subspace facts of the ordinary layer become theorems of the dual Hilbert layer | See [Off the work order](#off-the-work-order). The packet chain through `ShellPosition` is proved, and its scalar is not `Q` |
| | Gravity-control foundation | A forced trajectory that changes `J` and stays admissible on a positive interval | See [Off the work order](#off-the-work-order). It is not the commutator against the unit and not `gravityLayerTerm`. The kinematic domain is already proved |
| | Warp | A transient phase velocity above the null speed on a massive configuration, with every signal still on the null line | See [Off the work order](#off-the-work-order). `massive_fringe_below_light` says the positional fringe is not that velocity |

## Closed and refused

Proved in the main library, or recorded there as a refusal. None of these is
a Goal.

| Item | Standing |
| --- | --- |
| `\|J_norm\| ≤ 1`, PGA motor algebra | Proved. Regression only |
| Schwarzschild leading perihelion coefficient | Proved for the exterior chart. The arcsecond window is the Mercury row |
| `Mercury.perihelion_arcsec_bounds` | `(radialReturn M α β - 2π)` times Mercury's orbits per Julian century lies in `(42, 44)` arcseconds, from the external elements and SI stand-ins |
| `SolarDeflection.solar_deflection_arcsec_bounds` | Azimuthal excess of an exterior null ray that turns at the nominal solar radius lies in `(17/10, 9/5)` arcseconds, strictly above `4GM/(c²R)`. No eclipse residual |
| `SignReversal.chargedPionSelectsReversalScale` | Unique `r₁` in `(1/2, 1)` with `lengthOfReversal r₁ = pionComptonFm`. The selector does not remove `r₁` from the rest of the channel |
| `ScatteringScale.scatteringSignCuts_iff` | Repulsion at `1/2` and attraction throughout `[1, 2]` are exactly `1/2 < r₁ < 1`, hence `14/15 < lengthOfReversal r₁ < 19/10`. `scatteringSignCuts_not_unique` shows `3/5` and `9/10` both match. `gammaSEqual_even` is why the force signs do not choose the sign of `ℓ` |
| `layerRadius_scale`, `layerRadius_pair_ratio_scale` | Cancel `ℓ` for every phase that ignores the length |
| `thresholdRadius_scale_not_unique` | Refuses a point |
| `deriv_phiStar_ne_zero` | `phiStar` has no critical phase on `(π/4, π/2)` |
| `gammaSEqual_critical_radius_div_length`, `gammaSEqual_deriv_ne_zero_of_mem_Ioo_pi` | `gammaSEqual` is critical only where `sin = 0`. Those integer multiples of `π` stay in the `layerRadius` family, and `(0, π)` has none |
| `pairChannelForce_eq_zero_iff`, `pairChannelForce_layer_zero_not_unique` | The separation drops out, and a layer zero is not a unique point |
| `LayerForce.gravityLayerTerm` | Gravity-only term `-κ / (gammaSEqual (ℓ / (2r)) · r²)`, with the charge term absent (`gravityLayerTerm_eq_channel`). Positive where `gammaSEqual < 0`, including the first repulsive shell. That sign labels the radius and is not a time derivative of the separation. `gravityLayerPush` points along the separation, and `gravityLayerForce` sums those labels over the other bodies of a finite set. `ℓ` and `G` stay inputs. No time step |
| `MotorForce` | Against the unit, body-frame acceleration is `[Ω_torsion, Ω_trans]`, independent of the flow parameter (`deriv_motorBodyVelocity`). The translator coefficient accelerates by zero (`translatorCoefficient_accel`) while the force need not vanish (`position_accel_zero_force_not`). `lagForce_not_motorForce` separates that commutator from the written lag. `velocity_square_rate_ne_force` separates it from the derivative of the velocity square. `killingRate_of_clock_changes` is a second application of the field law. `motorPath_not_causal_history` places the origin of `boostShift` outside the initial light cone |
| `MotorAdvance` | Time advance keeps the generator. Both channel accelerations vanish (`channels_inertial`). The written common acceleration agrees with this advance at every parameter only when the lag vanishes (`written_common_ne_motor`). Rebuilding the generator from the advanced motor multiplies the commutator (`motorForce_scaledState`, `boostShift_clock_not_generator`). The oscillator and the runaway are not this advance (`harmonic_accel_ne_motor`, `hyperbolic_accel_ne_motor`) |
| `RelationalMotor` | Space between two particles is `reverse(M_a) M_b`. On one shared torsion the rotors cancel and each particle keeps its mismatch. The joining translator has commutator zero. Particles that share a velocity keep the separation fixed. `cancelled_torsion_not_pair_force` says the commutator of the cancelled torsion with the relative velocity is not a generator of that space. No metric and no position operator |
| `RepulsionMomentum` | On the shared boost of speeds `1` and `3` the separation coefficient is `2t`, the relational momentum has Minkowski square `4`, and the separation accelerates by zero. With `ℓ = 4` the phases `1` and `1/2` lie on opposite sides of the first node, so the chart term changes sign. The commutator is `N₀` and fixes the spatial legs. `nuclear_core_not_spatial_push`: length `1` selects reversal `1/(2 x₁)` inside `(1/2, 1)`, the quoted core lies strictly inside that node, the translator coasts through the core and the node, the commutator time-shifts the event, and the chart term is larger than both amplitudes. Comoving particles on the shared freeze have body velocity zero. Distinct shell boosts leave a rotor whose mismatch is not `γ_s`. No angular momentum, and `ℓ` stays an input |
| `TranslatorStep` | A body is a torsion, an offset, and a velocity translator. `step h` replaces the offset by `offset + h · velocity` and leaves the torsion and the velocity fixed. Steps add (`step_add`). On one shared torsion the relative motor of the updated bodies at parameter `0` is the original space at `h` (`step_relative_motor`). The motors of those updated offsets compose (`step_composes`). They are the pairwise spaces while the torsion is shared. The separation accelerates by zero. `step_drops_rotor` says the updated offset is not the advanced motor. `bodyFrame_step_ne_translator`: on a unit rotation about axis `1` the body-frame coefficient grows on `e₃`, and adding it leaves `e₁`. `verlet_ne_separation`: half the chart term does not carry the sample from `2` to `4`. `thirdLaw_not_relative_rate`: opposite chart kicks keep the velocity sum and change the relative rate. No mass, and `ℓ` stays an input |
| `FamilyStep` | The free step replaces the motor `M` by `exp(h Ω_torsion) M (1 + h Ω_velocity)`. Two steps add (`advance_add`). The spaces of the updated motors compose (`advance_composes`). `shared_ledger_is_space`: on the shared boost of speeds `1` and `3` the offset ledger is that space. `family_not_offset_ledger`: boosts `1`, `2`, and `3` with one common velocity along `e₁` have ledger composite `1`. The motors at parameter `1` leave the rotor of rapidity `2` plus the commutator with the common translator, and that commutator does not vanish. Both translators have time coefficient `0`. No mass, and the chart term is not a step |
| `charge_over_nuclear_length_not_unique` | The external electromagnetic ratio `(203, 414)` does not select a point |
| `fourteenMeV_fractional_widening` | The skin stays under `6/100` of the node |
| `HydrogenRepulsion.lyman_two_over_three`, `balmer_alpha_over_beta` | With the constant factor `1`, the Lyman ratio is `27/32` and Hα/Hβ is `27/20`. `equalScale_nodes_miss_lyman` and `inv_node_gap_lt_hydrogen` put the equal-scale node gaps strictly below `27/32` and `5/27`. No fine structure |
| Coulomb from the dual channel | Proved |
| `NewtonWigner.no_newtonWignerPair_dual`, `no_newtonWignerPair_dirac` | No endomorphism pair of `DualSpinor` or `DiracSpinor` has commutator `i I`. A continuous eigenfield of chart multiplication is zero. One momentum has constant Born density. Not an L² operator |
| `PositionInformation.whichMomentum_sq_add_fringeVisibility` | `D² + V² = 1`. A definite momentum has `D = 1` and `V = 0`. Equal weights have `D = 0` and `V = 1` |
| `PhaseInformation.whichMomentum_sq_add_phaseInformation` | `I = 4p(1 − p) = V²`, so `D² + I = 1`. Half weights give `I = 16/25`. `phaseInformation_not_a_location` keeps `I = 1` with no chart contrast when the two momenta coincide. `chart_reads_phaseInformation` reads a positive `I` on the chart; every sample is a scalar times one carrier spinor, and scaling that spinor drops out of `I` |
| `ShellInformation.shellInformation_eq_fidelity_sq` | On one mass shell, `I = fidelity² · phaseInformation`. Orthogonal carriers give `I = 0`, and `diracMomentum_unique` refuses one spinor at two shell momenta. In the mean rest frame the relative momentum is spatial, so the Born density is invariant under time translation. The mass-3 pair has fidelity `9/25` and information `81/625` |
| `FrameInformation.relativeEnergy_timeContrast` | A nonzero relative energy lies on the time axis. Rest against `(5, 4, 0, 0)` has fidelity `4/5`, weight information `225/289`, and shell information `144/289`. The densities at time `0` and `-π/2` are `116/9` and `20/9`. The origin sample lies on neither carrier ray. The opposite Weyl seed has information `0` |
| `CarrierDeficit.which_shell_deficit` | `D² + I_shell + Δ = 1`, with `Δ = (1 − F²) · phaseInformation`. The extreme chart ratio equals `shellVisibility`, so those two samples do not read `Δ`. One nonzero mass and two momenta force `Δ > 0`, and every chart contrast stays strictly below `4rs‖u‖‖v‖`. Mean rest: `Δ = 544/625`. Rest against `(5, 4, 0, 0)`: `D = 8/17`, visibility `12/17`, `Δ = 81/289`. The opposite seed has `Δ = 1` |
| `PhaseFisher.phaseFisher_quadrature` | At a quadrature phase the projective Fisher information equals `Δ`. The extreme chart ratio still squares to `I_shell`, not to the Fisher number sampled there (`PhaseFisher.shellRest_chart_not_fisher`). Mean rest, mass 3: quadrature `544/625`, peak `136/289`, valley `17/8`. Rest against `(5, 4, 0, 0)`: Fisher `81/841` and `81/25` at the extreme times, and `81/289` at a quadrature. The opposite Weyl seed has Fisher `1` at every phase. `PhaseFisher.phaseSLD_fisher` is the symmetric logarithmic derivative on the weight space |
| `ChartFisher.chartFisher_eq_velocity` | A displacement along axis `μ` has Fisher information `phaseFisher · ((q − p) μ)²`. At a quadrature phase that is `Δ · ((q − p) μ)²`. The number repeats after one fringe period, while `positionOp` multiplies by a different coordinate. Mean rest: time `0`, axis `1` is `34816/625`, which is not `64 · 81/625`. Rest against `(5, 4, 0, 0)`: time-axis Fisher `324/289` at quadrature, `324/841` and `324/25` at the extreme times. The opposite seed has spatial Fisher `64`. The same momentum has chart Fisher `0` |
| `ChartScore.chartScore_normSq` | On a nonzero sample the displacement score is orthogonal to the state, and its squared length is `chartFisher` times the Born density. `positionOp` multiplies by the coordinate. The two vectors are not scalar multiples when the coordinate and the Fisher information are both nonzero. Mean rest, origin, axis `1`, quadrature: the position reads `0` and the score length squared is `139264/225`. At time `1` the score is `0` and the position reads `1`. Rest against `(5, 4, 0, 0)` at time `-π/2`: the position reads `-π/2` and the score length squared is `144/5`. The opposite seed at the origin has position `0` and score length squared `6400/9`. One momentum has score `0` and position `1` |
| `MomentumReading.momentumHorizontal_eq_packetScore` | On a nonzero shell-packet sample the part of `momentumOp` orthogonal to the sample is `-i/2` times the displacement score, so its squared length is `chartFisher` times the Born density over `4`. The Rayleigh quotient's real part is the interference-weighted momentum. Mean rest, quadrature, origin, axis `1`: real part `0`, imaginary part squared `(36/25)²`, horizontal length squared `34816/225`. The time axis is the eigen-sample `5 • Ψ`. Rest against `(5, 4, 0, 0)` at time `-π/2`: the quotient is `28/5` and the horizontal length squared is `36/5`, while the position reads `-π/2`. The opposite seed has quotient `0`, a nonzero momentum operator, and horizontal length squared `1600/9`. The zero-momentum packet has `momentumOp = 0` and position `1` |
| `TranslationFisher.translationFisher_outer` | `F_μν = 4 Cov(P_μ, P_ν) = phaseFisher · (q − p)_μ · (q − p)_ν`. The diagonal is `chartFisher`. The matrix has rank at most one, so the Cramér–Rao floor is the reciprocal of `vᵀ F v` on the support, not an inverse on all four coordinates, and not a reading of `positionOp`. Mean rest, quadrature: time slot `0`, axis `1` is `34816/625`, floor `625/34816`, position reading `0`. The boost `cosh = 5/3`, `sinh = -4/3` preserves the contraction `34816/625` and puts `557056/5625` on the time slot. Rest against `(5, 4, 0, 0)` at time `-π/2`: time floor `25/324`, position reading `-π/2` |
| `TranslatorInformation.translatorInformation_eq_phase` | A shell packet reads a null translator only through `(q − p) · λ`. The information is `phaseFisher · ((q − p) · λ)²`. The zero translator and a one-momentum packet read `0`. Coefficients that differ by a vector orthogonal to `q − p` are distinct motors, by linear independence of `N_μ`, and they carry the same information. Mean rest: `N_1 + N_2` agrees with `N_1`. The null line `e₀ − e₃` is unread and is not the identity. At quadrature, `N_1` has information `34816/625` and the position reading at the origin is `0`. The torsion rotor does not enter the formula for a fixed packet |
| `MotorReading.information_eq_invariant_iff` | The rotor's sandwich preserves `η(δ, λ)` and `Q(λ)`. The packet reads `∑ δ_μ λ^μ`. The signed scalars agree exactly when `δ⁰ λ⁰ = 0`. The informations agree exactly when that slot or the spatial contraction vanishes. One rapidity `cosh = 5/3`, `sinh = -4/3` has `J = M < 2` and sends `N_1` to `(-4/3, 5/3)`. Mean rest reads `34816/625` and `34816/225`; the co-boosted scalars are `-8` and `-328/9`. Rest against `(5, 4, 0, 0)` reads `1296/25` against the invariant form `7056/25`, and the position reading is `-π/2`. A pure time translator there has signs `-2` and `2` with equal squares |
| `BornLorentz.invariantDensity` | The chart Born density is `J⁰`. On a positive-energy shell it equals the Dirac scalar exactly at rest, and off rest the scalar is `(m / p₀)` times the chart density. A longitudinal boost multiplies the chart density by `cosh` and leaves the scalar fixed; they agree for every seed only at rapidity `0`. The fixed-seed mass-3 carriers have chart density `50/9` and scalar `10/3`, ratio `5/3`. Rest has both equal to `2`. A rotor image of that rest spinor at `(5, 4, 0, 0)` has chart density `10/3` and scalar `2`, and is not a complex multiple of the fixed seed. Mean-rest weight information stays `1`. Against rest, the scalar reading is `15/16` and the chart reading is `225/289`. The shell information `144/289` still uses the chart fidelity |
| `PositionLaw` | The packet's Euclidean scalar and the rotor's Minkowski scalar swap under reversal of the translator's time coefficient, and that reversal preserves `Q`. Translators add their positional scalars, and the information gains the cross term. A `(t, x)` boost preserves the Minkowski scalar and moves the positional scalar. The biquaternion dual does not act on the positional scalar. On the mass-3 mean-rest packet the unit `N₁` translator goes from `-8` to `-328/9` while the Minkowski scalar stays `-8` |
| `MasslessSpeed` | Coordinate speed equals `1` exactly when the time coefficient is nonzero and `Q` vanishes (`coordinateSpeedSq_eq_one_iff`). Unsigned mass does not set that speed (`unsignedMass_not_lightSpeed`): `M = 0` is the identity rotor, and a pure time translator on it is at rest. The mass that sets a carrier's speed is the Minkowski mass on the Dirac shell. The packet does not read that ratio. For `m ≠ 0` the positional fringe stays below light speed (`massive_fringe_below_light`). For `m = 0` the fringe has speed `1` exactly when the two momenta are distinct positive multiples of one null vector |
| `ShellPosition` | The equal-scale node `tanh x · tan x = 1` is a torsion rotor with `J = 0` and unsigned mass the square of the rapidity. The length `ℓ` is not derived, and the node is not a Bohr radius. The dual factor fixes the positional scalar of every translator. The usual factor moves it, and the shell motor reads the boost's scalar (`shellRest_phase_motor`). `shellNode_sectors_disagree`: vanishing `J` is not agreement on position. At the first node the unit `N₁` translator is `-8` for the dual factor and `-8 cosh α` for the shell motor. A pure time translator is unread by the packet and is `-8 sinh α` for the shell motor |
| `Kerr.inducedMetric_kerr` | On `Σ > 0` and `Δ > 0` the coframe induces the Kerr metric. `kerrCoframe_zero_spin` returns exterior Schwarzschild. `kerr_cross_ne_azimuthBoost` refuses a pure-boost reading of the cross term. The horizon `Δ = 0` is not claimed |
| `DualControl` | Dual-only motion conserves `J + M` and cannot raise `J`. A shield `J = 0` exists precisely when the dual wall is nonpositive. Mixed unwind reaches an equal-scale shield from every admissible seed, including uniform rapidity `π/3`, where dual-only fails |
| `ShieldCeiling`, `ControlDomain`, `ControlScale`, `EnvelopeLock` | With `\|J\| ≤ M`, the exact image of the cone is the three-lobed envelope. A neutral configuration weighs at most `5π²/16`, five sixths of the mass ceiling `3π²/8`. Full repulsion carries that ceiling. The envelope is met only when every axis lies on the wall and at least two axes are corners, so a dual-only motion meets it at most once |
| `ShieldHold`, `HoldPrice` | For nonzero stiffness both angular accelerations vanish exactly on axiswise alignment, and that sit exchanges no power while the rotors are at rest. On the cone the lag is at least `4M − 3π²/4`, with equality exactly on the wall. Past the free-sitting mass `3π²/16` the cheapest neutral hold is `2m` times the excess. The heaviest neutral configuration has lag `π²/2`. Coaxial alignment relaxes the lag; a silent axis raises it |
| `ShieldClock` | On a boosted axis `γ_eff` returns to `1` at a dual angle strictly before the coaxial shield. Cross-axis compensation cancels `J` and leaves that axis at `cosh α` |
| `PaperBothSourcedEL`, `EMControl`, `CircularHold`, `CircularPolarization`, `SilentControl` | The two forces are named, and a dual-only slice is the constraint `v = m(φ − θ)`. Magnetic superposition and `θ ↦ θ + eA` are the dual-only readings. The ponderomotive drop is helicity-even and at most `π²/32` on a cycle that stays in the cone. No helicity-odd drive of `J` is derived, and `u` is not identified with a laboratory field |
| `DualRotorDynamics.paperActualEL_not_oscillator` | The written action refuses `δ̈ + mδ = 0`. The same-sign working model is not that action. `paperMomentumSigma` and `paperMomentumDelta` are half the mismatch rate and half the common rate, and neither contains `m` |
| `RelationalPolarization.diameter_one_root_iff` | The diameter angle derivative, evaluated at the geodesic angle of `ρ = a⁻¹b`, has a root in `(0, π/2)` exactly when `Z = 4`, and then every such angle is a root. `unit_usualConstraint_ne_angleDeriv` says that derivative is not the constraint force. No `ℓ` enters |
| `GalaxyCurve`, `DualImage` | Stand-in dwarfs are bounded from external `a₀` and `G` (for example `50.2 < v_∞ < 50.3` km/s at `4×10⁸ M_⊙`). `dst_derives_a0` is refused |
| `DeBroglie` | Proves `SU(2)` invariants, and states that none of them is a Schrödinger wave or a derivation of `E/ℏ`. The packet reading is `PositionLaw`, `MasslessSpeed`, and `ShellPosition` |
| `MachSource` | Sources do not determine `m` |
| `StrongChannel` | States that the laboratory `1/v` law is not derived |
| `NuclearLayer` | `oscillatorClosure` is `2, 8, 20`. `shiftedClosure` is `28, 50, 82, 126` |
| `Rutherford` | The head-on distance of a `7.69` MeV alpha on gold lies in `(29, 30)` fm. No cross section |
| `MetalFusion` | Proves the sign and a unique balance, and states that no rate is derived |
| `ElectronNumbers` | Proves an order of radii in units of `ℓ` |
| `ElectronCapacity` | Shell seats `2, 8, 18` |
| `SpinVersusExclusion` | Does not identify Pauli exclusion with the nucleon layer mechanism |
| `CurvedTransport` | The static boost is parallel along the observer, and an angular leg tilts at rate `κ√A/r`. The module states that this bivector is not the torsional mismatch |
| `PhotonReturn` | A finite Killing-time visit inside the freeze, with brackets in units of `GM/c³`. Not a magnification or a flare |
| `InteriorClock` | Defines `compactness` and `centreAdvance`. The Earth figures are external rounding bins |
| `Electroweak`, `ChiralCurrent`, `DualRotorRigidity` | State that the laboratory Weinberg angle and the W/Z masses are not derived |
| `MotorGroup` | The commuting exponential is a motor. No closed product law on `OmegaParams` |
| `QuantumLogic`, `BooleanIsland`, `BlockReading`, `Separation` | The orthomodular law holds on `ℂ²`. Island comparisons are pairs whose two implications already agree: the expansion detaches on those pairs, and the four positive-wall rules are the classical bit rules on an island. `min`/`max` is not that lattice, and `infinite_one_dim_subspaces` shows four labels do not enumerate the atoms |
| `Logic.WallRule` | For a finite set of premises, forcing on the interval depends only on the atoms that occur, and it splits into classical consequence and the balance case. Discharge agrees with classical consequence on the walls at every finite depth. Synchrony, non-refutation, and positive-wall forcing are pairwise incomparable. None of this discharges the twelve open targets, and `U → T = U` still refuses a promotion from an open bridge to `T` |

### Not targets

These props are theorems, consequences, diagnostic, false, or absent from the
tree. They are not research targets.

| Prop | Why it is not a Goal |
| --- | --- |
| `BealPosCubeAddTwoCubeResidual` | Theorem `BealPosCubeAddTwoCubeResidual_of_euler` |
| `BealTwoEqualEvenSumExpFiveResidual` | Theorem `BealTwoEqualEvenSumExpFiveResidual_of_NN5` |
| `BealAffineCubeAddTwoResidual` | The Euler axiom, by abbreviation |
| `BealMordellCubeAddTwoResidual` | Diagnostic Weierstrass packaging. The cube leaf is the Euler theorem, not this packaging |
| `BealTwoEqualEvenDiffFactorResidual`, `BealTwoEqualEvenDiffPerfectPowerResidual` | Older packaging of the even-difference body. The named leaf is `BealTwoEqualEvenDiffOutsideFifthPairResidual` |
| `BealTwoEqualEvenSumExpGeSevenOutsideCubePairResidual` | Follows from `BealTwoEqualEvenSumExpGeSevenOutsideFourthResidual` by `bennettEllenbergNg` |
| `BealTwoEqualEvenSumExpGeSevenOutsideFourthResidual` | Follows from `BealTwoEqualEvenSumExpGeSevenOutsideFourthFifthResidual` by `sumTwoFifthsNotSeventhOrNineteenth` and `sumTwoFifthsNotStollPrime` |
| `BealTwoEqualEvenSumExpGeSevenOutsideFourthFifthResidual` | Follows from `BealTwoEqualEvenSumExpGeSevenOutsideAnniSeventeenthResidual` by `anniSiksekDoublePrimeSum` and `michaudJacobsPrimeSeventeenth` |
| `BealPythagoreanUnequalOddOutsideFifthPairResidual` | Follows from `BealPythagoreanUnequalOddOutsideAnniSeventeenthResidual` by the same two axioms |
| `BealTwoEqualEvenDiffOutsideCubePairResidual` | Follows from `BealTwoEqualEvenDiffOutsideFifthPairResidual` by `sumTwoFifthsNotSeventhOrNineteenth` and `sumTwoFifthsNotStollPrime` |
| `BealTwoEqualOddOutsideRepeatedFifthResidual` | Follows from `BealTwoEqualOddOutsideFifthPairResidual` by the same two axioms |
| `BealAllDistinctOutsideCubePairResidual` | Follows from `BealAllDistinctOutsideFifthPairResidual` by the same two axioms |
| `BealPythagoreanUnequalOddOutsideCubePairResidual` | Follows from `BealPythagoreanUnequalOddOutsideFifthPairResidual` by the same two axioms |
| `BealAdmissibleBridge`, `FermatAdmissibleBridge` | Continuous bridges. Balanced seeds sit below the threshold |
| `FermatModularBridge` | Payload incompatible with real-scale admissibility |
| `FermatCoarseDiscreteBridge` | Witness empty under the coarse threshold |
| `AbcAdmissibleBridge` | False (`AbcAdmissibleBridge_false`), from the triple `1 + 8 = 9` |
| `BealCGADilationNoGo`, `BealModularBridge`, `BealWindingBridge` | Not in the tree. `Algebra/CGA` is not on the algebra barrel. `Algebra.lean` does not import `Algebra/CGA` |

## Index revision

The previous index counted 69 `sorry`s. That count mixed four different
things. The split is why twelve remain. The sections above hold the surviving
leaves and the closed theorems. Rows that leave the work order stay in this
log, and the `sorry`s stay.

| What changed | Why it left |
| --- | --- |
| Eight headline conjectures | The main library already proves each one from a named leaf or bridge. `Headlines.lean` applies that proof. The `sorry` stays on the leaf |
| Nineteen coarser `*Residual` props | Two are already theorems. Thirteen follow from the six Beal leaves. Three sit off that path: the even-difference factor and perfect-power packagings, and `BealMordellCubeAddTwoResidual`. `BealCGADilationNoGo` left with the conformal probe |
| Six diagnostic bridges | `BealAdmissibleBridge`, `FermatAdmissibleBridge`, `FermatCoarseDiscreteBridge`, and `FermatModularBridge` remain in the main library as diagnostic, demoted, or vacuous. `BealModularBridge` and `BealWindingBridge` left with the conformal probe. `AbcAdmissibleBridge` is false and was already absent |
| Twenty-four gravity, logic, and PGA entries | Each statement was `True`, or an existence claim whose witness does not use a library definition. They are indexed as not yet stateable |
| Mercury and the charged-pion selector | Recorded as frontiers, then proved in the main library and removed from Goals |
| Five exponent leaves | `IsSharedExpCubeOrFifth` was cut by theorems already in the main library. No new axiom. The `sorry` stays on the narrower statement |
| Hydrogen ladder, Newton–Wigner, Kerr chart, written action | Recorded as closed or refused. No new `sorry`. The Kerr window stays definition-first |
| `Algebra/CGA` | Off the algebra barrel. Do not restore those props as Goals |
| Fifth-power pairs at `11`, `13`, and `17` | `sumTwoFifthsNotStollPrime`, Stoll's unconditional range. The `sorry` stays on the narrower leaf. `(5,5,11)` and `(10,10,11)` leave the open column. Primes `p ≥ 23`, and `(7,7,11)`, stay open |
| Odd cube-pair companions past `10^9` that have a factor in the two-cube range | `sumTwoCubesNotPerfectPower`, by dividing the hypotenuse. No new axiom. `(3,3,10^9+1)` and `(9,9,10^9+1)` leave the open column because `7` divides `10^9+1`. A prime hypotenuse past `10^9` stays open (`not_cubePair_three_three_large_prime`) |
| Even sums `x^{2ℓ} + y^{2m} = z^p` for primes `ℓ, m ≥ 5` and `p ∈ {7,11,13}`, and the equal case at hypotenuse `17` for primes other than `5` | `anniSiksekDoublePrimeSum` and `michaudJacobsPrimeSeventeenth`. The `sorry` stays on the narrower leaf. `(22,22,7)`, `(14,14,13)`, and `(14,14,17)` leave the open column. `(10,10,23)` and `(14,14,19)` stay open |
| Cube-pair companions divisible by a prime `p ≥ 17` with `p ≡ 2 (mod 3)`, including a prime hypotenuse past `10^9` | `freitasSumTwoCubesPrime`, Freitas, Comment. Math. Helv. 91 (2016), Theorem 3. The shape `IsCubePairPowerShape` grows, so every leaf that excludes it loses those companions. The `sorry` stays on the narrower leaf. A prime past `10^9` with `p ≡ 1 (mod 3)` stays open (`not_cubePair_three_three_large_prime`) |
| Identity budget on `ℓ` and `a₀` | The active order. Scattering signs, `layerRadius`, `thresholdRadius`, `pairChannelForce`, the electromagnetic ratio, and `gammaSEqual` are uniqueness refusals. `GalaxyCurve` refuses `dst_derives_a0`. The charged-pion selector does not remove `r₁` from the channel. Those rows stay under Not yet stateable, untagged |
| Six Beal leaves as the amplification breakthrough | The work order. Each leaf is a classical exponent statement. Cuts by Freitas, Anni–Siksek, Michaud-Jacobs, and Stoll are imported axioms, which the breakthrough rule excludes. The DST-native reduction already stated is `FermatMixedMotorResidual` |
| Collatz ahead of the other bridges | The work order. `collatzAdmissibleBridge_iff` is an equivalence, as are the Goldbach and Polignac bridges. They stay in the catalogue |
| Gravity-only N-body layer | Proved in `LayerForce`. The term, the push along the separation, and the finite sum are theorems. `ℓ` and `G` stay inputs. An integrator stays outside the library. No new `sorry` |
| `FermatMixedMotorResidual` split | The full residual follows from `FermatMixedMotorOddPrimeResidual` by mathlib's exponents `3` and `4`. The `sorry` moves to the odd prime `n ≥ 5`. The sandwich locates mixedness. Excess `1` meets the polar radial factor |
| Gravitational control and warp | The kinematic domain is already proved and is recorded under Closed and refused. The open aims are a forced trajectory that changes `J` and stays admissible, then a phase velocity of a massive configuration that exceeds the null speed while every signal stays luminal. Neither `Prop` exists. No new `sorry`. The two rows do not outrank the P0 aims |
| Three readings of one motor | The work order. `MotorForce`, `MotorAdvance`, `RelationalMotor`, `RepulsionMomentum`, `PositionLaw`, `MasslessSpeed`, and `ShellPosition` separate the commutator against the unit, the separation's body velocity, and the packet's Euclidean scalar. The odd-prime Fermat face, the Beal leaves, the bridges, the Kerr window, the closed-form evolution, the dual Hilbert lift, gravitational control, and warp leave the breakthrough list. The twelve `sorry`s stay in the catalogue. No new `sorry`. A later `Prop` that uses one of the three objects as another is a refusal |
