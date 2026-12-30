> [!IMPORTANT]
> **Development of this repository has ended.**
>
> The dual spacetime theory has been revised, and its current papers and Lean proofs are maintained at [hypernumbernet/double-spacetime-theory](https://github.com/hypernumbernet/double-spacetime-theory). This repository is kept as a historical record.
>
> **このリポジトリの開発は終了しました。**
>
> 二重時空理論は修正され、現在の論文と Lean による証明は [hypernumbernet/double-spacetime-theory](https://github.com/hypernumbernet/double-spacetime-theory) で管理しています。このリポジトリは過去の記録として残しています。

# DoubleSpacetime

This repository is the Lean 4 record of **Double Spacetime Theory**. The shared
object is a motor in the 16-real-dimensional biquaternion algebra
$\mathbb{H} \otimes_{\mathbb{R}} \mathbb{H} \cong \mathrm{Cl}(3,1)$
(not the eight-dimensional direct sum $\mathbb{H}\oplus\mathbb{H}$): a torsion
rotor times a truncated null translator. The library reads that motor in three
ways, and the current development is the separation of those readings.

- Against the group unit, body-frame acceleration is the commutator of the two factors.
- Between two particles, the relative motor is the space, and its body velocity is the momentum.
- For a shell packet, the Euclidean scalar of the translator is a different number from the Minkowski scalar the rotor preserves.

The same motor embeds integer power sums. Unconditional Fermat, Beal, abc, the
Riemann Hypothesis, Goldbach, Polignac, and Collatz remain open. Open work is
named as a residual or a `*Bridge`. Thirteen classical theorems that mathlib
does not supply at this pin are explicit `axiom`s. The main library has no
`sorry`. Open targets that still use `sorry` live in [`Goals/`](Goals/), which
the main library does not import. The work order is
[`Goals/README.md`](Goals/README.md).

Where a note in the companion repository and this library disagree, the
library is the record. Checked local boundaries live in the module docstrings.
This file is the map.

Entry point for the Diophantine path:
[`DoubleSpacetime/Basic.lean`](DoubleSpacetime/Basic.lean)
(`import DoubleSpacetime.Basic`). Gravity and four-valued logic are parallel
tracks. Their barrels are not re-exported from `Basic`. The root
[`DoubleSpacetime.lean`](DoubleSpacetime.lean) imports `Basic` and `Gravity`
together.

## The motor

A motor is a torsion rotor times a truncated null translator,
$M = R\,(1 + \Omega_{\mathrm{trans}})$.
Translators truncate,
$\exp(\Omega_{\mathrm{trans}}) = 1 + \Omega_{\mathrm{trans}}$,
and they multiply by adding coefficients. The group unit is the reference of
this factorization. Its unsigned mass vanishes. It is the reference, and the
translator coefficient reads one motor against that reference.

On the written flow the mismatch is the product $J = \delta\sigma/2$.
Stiffness, unsigned mass, and free fall are three quantities. The written lag
$-m\delta$ grows linearly because the written mismatch accelerates by zero.
The written action refuses $\ddot\delta + m\delta = 0$. The flow stays in the
admissible cone for every time only at a resting aligned rapidity in
$[0, \pi/2]$.

### Against the unit

[`MotorForce.lean`](DoubleSpacetime/Gravity/MotorForce.lean).
Position and movement of one motor against the unit are the path `motorPath`,
a torsion rotor times $1 + t\,\Omega_{\mathrm{trans}}$. The translator
coefficient is linear in the flow parameter, so its acceleration vanishes.
The body velocity is $\tilde M \dot M$. Its derivative, the commutator
$[\Omega_{\mathrm{torsion}}, \Omega_{\mathrm{trans}}]$,
is the body-frame acceleration. That bivector does not depend on the flow
parameter, and it is not the particle's torsional mismatch $J$. The Minkowski
square of the body velocity is quadratic in the parameter. The field law still
selects the generator from the separation. Once the generator is fixed, the
motor clock does not multiply the commutator. Reading the exterior rate
$r_s/(2r^2)$ off the translator clock applies the field law a second time.

[`MotorWorldline.lean`](DoubleSpacetime/Gravity/MotorWorldline.lean).
The same path does not carry the origin on a causal curve. A pure time
translator keeps the origin on $\tau e_0$, with interval $-\tau^2$ and
vanishing acceleration. A pure spatial translator is the translator
coefficient of `boostShift`. With the unit boost on that same parameter the
origin goes to $(\tau\sinh\tau,\ \tau\cosh\tau)$. The interval from the
initial event is $\tau^2$, so every nonzero parameter lies outside the light
cone. The tangent has square $1-\tau^2$, the same square as the body
translational coefficient, and it is spacelike at $0$, null at $1$, and
timelike at $2$. The time coordinate has second derivative $2$ at the origin,
while the translator coefficient accelerates by zero. The flow parameter is
not the history of a massive body and not a signal.

[`MotorAdvance.lean`](DoubleSpacetime/Gravity/MotorAdvance.lean).
Time advance keeps that generator. On axis 0 the accumulated common rapidity
and the accumulated mismatch are linear, and both accelerations vanish. The
body velocity keeps the unscaled torsion. The written flow agrees on the free
mismatch and sources the common rapidity. The two common accelerations agree
at every parameter only when the lag vanishes. Reading the advanced rotor back
as a torsion rate multiplies the commutator by the parameter. Reading the
advanced rotor and the advanced translator back as a new generator multiplies
it by the square of the parameter.

### Between two particles

[`RelationalMotor.lean`](DoubleSpacetime/Gravity/RelationalMotor.lean).
One `motorPath` cannot place two particles, because the unit is not a massive
particle. A particle off the unit is the same rotor times a translator that
carries an initial coefficient. Space between two particles is
$\mathrm{reverse}(M_a)\, M_b$.
A shared rotor cancels in that motor, and each particle keeps its own
mismatch. The translator that remains is the difference of the initial
coefficients plus the flow parameter times the difference of the velocity
coefficients. Particles that share a velocity keep that difference fixed,
while each coefficient against the unit keeps moving. The commutator of the
joining translator vanishes. That zero leaves both mismatches in place. The
two commutators against the unit may differ.

Distinct torsions do not cancel. Two pure boosts leave the rotor of the
rapidity difference, and its mismatch is not the difference of the two
mismatches. The body velocity of a shared relative motor is the translator of
the velocity difference, so the commutator in that space is zero. The
difference of the body velocities against the unit keeps the commutator of the
cancelled shared torsion with the relative velocity. That commutator is the
difference of the commutators against the unit, and it is not a generator of
the space. Relations compose through a third particle. On one worldline, the
translator that joins two parameters is the earlier translation conjugated by
the relative rotor.

[`RepulsionMomentum.lean`](DoubleSpacetime/Gravity/RepulsionMomentum.lean).
On that relative motor the separation coefficient is the position and the
body velocity is the momentum. Speeds `1` and `3` on one boost give
coefficient `2t`. The input $\ell = 4$ reads the phases `1` and `1/2`, which
lie on opposite sides of the first equal-scale node, so the chart term
changes sign. The relational momentum keeps Minkowski square `4` and does not
accelerate. The commutator is the time translation $N_0$, and $1 + s N_0$
fixes the spatial legs, so the torsion-star labels at radii `2` and `4` stay.
The witness momentum is null at parameter `1` and timelike at the first node,
where the coasting phase arrives with acceleration zero.

[`TranslatorStep.lean`](DoubleSpacetime/Gravity/TranslatorStep.lean).
The offset of one body advances by that translator. A body is a torsion, an
offset translator, and a velocity translator. The step of duration $h$ replaces the
offset coefficient by the offset plus $h$ times the velocity, and it leaves
the torsion and the velocity fixed. Steps add. On one shared torsion the
relative motor of the updated bodies, read at parameter $0$, is the relative
motor of the original bodies at parameter $h$. Through a third body the motors
of those updated offsets still compose. Those motors are the pairwise spaces
while the torsion is shared. The separation coefficient accelerates by zero.
The stored offset is
not the absolute motor: discarding the accumulated rotor is a different
element. A unit rotation on axis $1$ sends the body-frame translational
coefficient onto $e_3$. One Euler step that adds that coefficient leaves the
$e_1$ axis, and the translator coefficient stays on it.

[`FamilyStep.lean`](DoubleSpacetime/Gravity/FamilyStep.lean).
The free step of a family replaces the motor $M$ by
$\exp(h\Omega_{\mathrm{torsion}})\, M\, (1 + h\Omega_{\mathrm{velocity}})$.
The torsion and the velocity translator stay, and two steps add because the
parameter adds. The pairwise spaces of the updated motors still compose. On
one shared torsion this motor agrees with the offset ledger. Three boosts of
rapidities $1$, $2$, and $3$, with one common velocity along $e_1$, have one
offset after any duration, so the ledger reads the unit through the middle
body. The motors at parameter $1$ leave the rotor of rapidity $2$ plus the
commutator of that rotor with the common translator, and the commutator does
not vanish. The common duration is the reading parameter. On this sample both
translators have time coefficient $0$. No mass is assigned, and the chart
term is not a step.

[`FamilyCoast.lean`](DoubleSpacetime/Gravity/FamilyCoast.lean).
The same free step, read on one parameter for every body. Every velocity
translator stays, so the sum of the velocity coefficients is unchanged. No
mass is stored, and that sum is not the body velocity of a pair. Two bodies
released from the unit, on boosts of rapidities $\theta$ and $\varphi$ and
speeds $c$ and $d$ along $e_1$, have ledger space $1 + \Omega(h(d - c))$.
The motors leave the rotor of rapidity $h(\varphi - \theta)$ between those
translators. The spaces agree when that rotor is the unit. On rapidities
$1$ and $3$ and speeds $1$ and $3$ the ledger is the translator of
coefficient $2$, and the motors are not that translator. Both readings
compose through the middle body, and composition does not identify them.
An equal and opposite increment of the outer velocities keeps their
coefficient sum and changes their difference. The coast changes neither.
The common duration is the reading parameter, not a proper time. On this
sample every velocity has time coefficient $0$.

The repulsive layer is the sign of $\gamma_s$. A positive chart term labels
the radius. On this sample the separation accelerates by zero, so the label
is not a push of the separation. The coast from coefficient $2$ to $4$ is not
the Verlet update that adds half the chart term. Opposite chart kicks keep
the sum of the two velocity coefficients and change their difference, so that
cancellation is not the translator step. Length `1` selects the reversal
$1/(2x_1)$ inside $(1/2, 1)$. The quoted core `1/2` lies strictly inside that
node. A spatial translator reaches both radii with acceleration zero, and its
commutator with the unit boost time-shifts the event at the core while the
spatial coordinate stays. The chart term is larger than that amplitude. The
core is not a turning point and not the chart pole. Two comoving particles on
the shared one-axis freeze have translator coefficient `1`, not that gap, and
body velocity `0`. Distinct admissible shell boosts leave a rotor, whose
mismatch is not $\gamma_s$. No angular momentum is assigned, and $\ell$ stays
an input.

### What a packet reads

The quantum layer of [`Logic.lean`](DoubleSpacetime/Logic.lean) reads the same
split. A shell packet reads the Euclidean sum $\sum \delta_\mu \lambda^\mu$.
`translatorInformation` is the phase Fisher information times the square of
that sum. The rotor's sandwich preserves the Minkowski contraction
$\eta(\delta, \lambda)$ and the square $Q(\lambda)$. The signed scalars agree
for every translator exactly when the time slot $\delta^0\lambda^0$ vanishes.
$J$ and $M$ are neither scalar.

[`PositionLaw.lean`](DoubleSpacetime/Logic/Quantum/PositionLaw.lean)
reverses the translator's time coefficient. That reversal swaps the two
scalars and preserves $Q$. The biquaternion dual sends a boost to a rotation
and does not preserve the null ideal, so it does not act on the positional
scalar. Translators add their positional scalars, and the information gains
the cross term.

[`MasslessSpeed.lean`](DoubleSpacetime/Logic/Quantum/MasslessSpeed.lean).
Coordinate speed equals `1` exactly when the time coefficient is nonzero and
$Q$ vanishes. Unsigned mass $M = 0$ is the identity rotor and does not
constrain $\lambda$. A pure time translator on that rotor is at rest. The
mass that sets a carrier's speed is the Minkowski mass of a four-momentum on
the Dirac shell $Q(p) = -m^2$. For $p^0 \ne 0$ that speed is `1` exactly when
$m = 0$. The packet does not read this ratio. It reads the Euclidean phase of
the relative momentum. Two future momenta on one shell have a relative
momentum that is never timelike. For $m \ne 0$ and $p \ne q$ the positional
fringe stays below light speed. For $m = 0$ the fringe has speed `1` exactly
when the two momenta are distinct positive multiples of one null vector.

[`ShellPosition.lean`](DoubleSpacetime/Logic/Quantum/ShellPosition.lean).
An equal-scale shell is the node $\tanh x \cdot \tan x = 1$. On one axis that
node is a torsion rotor with $J = 0$, and the unsigned mass is the square of
the rapidity. The length $\ell$ is not derived, and the node is not a Bohr
radius. Vanishing $J$ is not agreement of the two sectors on position. The
dual factor fixes $N_0$ and $N_1$, so it leaves the positional scalar of every
translator fixed. The usual factor is the boost in that plane, and it moves
the scalar. At the first node the rapidity is nonzero. On the mass-3
mean-rest packet the unit $N_1$ translator is read as $-8$ by the dual factor
and as $-8\cosh\alpha$ by the shell motor. A pure time translator is unread
by the packet, and the shell motor reads it as $-8\sinh\alpha$.

The chain of Fisher readings that leads here is indexed in
[`Goals/README.md`](Goals/README.md) under closed items, from
`PositionInformation` through `MotorReading`.

## Open order

[`Goals/README.md`](Goals/README.md) is the work order. The current development
reads one motor in three ways, and each reading is a theorem, so none of the
three is an open Goal. Against the unit, body-frame acceleration is the
commutator. Between two particles, the relative motor is the space and its
body velocity is the momentum; the chart term labels the radius, and the
quoted core is not a turning point of that separation. A free family advances each
motor by its own torsion and its own velocity translator, and the offset
ledger agrees with that step on one shared torsion. A shell packet reads
the Euclidean scalar of the translator, a different number from the Minkowski
scalar the rotor preserves. A later statement that uses one of these objects
as another is a refusal.

Twelve `sorry`s remain, all Diophantine. They are a catalogue, not this
development. Inside it, `FermatMixedMotorOddPrimeResidual` is still the
DST-native reduction: the odd prime face $n \ge 5$ of the mixed-motor
residual. Exponents divisible by `3` or by `4` are mathlib, so the full
residual follows from that face. The six Beal leaves follow it. Importing a
further classical theorem to narrow a leaf updates the index.
`AbcModularBridge` and `RiemannAdmissibleBridge` sit behind the motor
residual. The Collatz, Goldbach, and Polignac bridges are equivalent to their
conjectures, so the finite certificates do not shrink them.

A physics aim is not a Lean goal until the main library defines its `Prop`,
and that object has to be none of the three readings. A Kerr window, a
closed-form evolution, a dual Hilbert lift beyond the packet reading, a
forced trajectory of $J$, and a phase velocity stay off the work order.
`massive_fringe_below_light` keeps the positional fringe of a massive packet
below light speed, so that fringe is not the phase velocity. Channel length
and $a_0$ stay refused. $G$ and $\alpha$ stay underived.

## Double Spacetime Theory

DST refuses a single shared spacetime continuum. Each massive particle
carries its own pair of Minkowski structures inside $\mathrm{Cl}(3,1)$:

- **usual** spacetime, basis $(j, kI, kJ, kK)$, hyperbolic and not compact
- **dual** spacetime, basis $(k, jI, jJ, jK)$, compact

The dual map reverses the arrow of time and preserves the Minkowski norm.
Lorentz transformations are rotors on each sector. The internal mismatch of
one particle is

$$
\Omega = R_{\mathrm{usual}}^{\dagger}\, R_{\mathrm{dual}},
\qquad
J = \tfrac12\sum_{a=1}^{3}(\alpha_a^2 - \beta_a^2).
$$

$J$ is dimensionless. Its mass partner is
$M = \tfrac12\sum_a(\alpha_a^2 + \beta_a^2)$. The normalised height is
$J_{\mathrm{norm}} = J / (3\pi^2/8)$, so $|J_{\mathrm{norm}}| \le 1$ is
the same statement as $|J| \le 3\pi^2/8$. Vanishing $J$ does not force
$\Omega = 1$: there is a balanced massive seed with $J = 0$, $M > 0$, and
$\Omega \ne 1$.

Translation comes from projective geometric algebra $G(3,1,1)$: one null
vector, ten bivector generators, and motors $M = RT$. The ten bivectors are
the Poincaré algebra under the commutator. The ordered product equals the
Banach exponential when torsion and translation commute, and there are
motors for which the two disagree. They share a 3-jet with the third-order
Baker–Campbell–Hausdorff exponential. PGA keeps $J$ as the internal
mismatch and puts the direction of gravity on a motor.

The static Killing element is a pure boost of rate $\kappa$ displaced by a
null translator of coefficient $\nu$, so the axis sits at $\ell = \nu/\kappa$.
A body released from rest accelerates toward that axis. Conjugation by a
translator leaves the Lorentz part fixed, and therefore leaves $J$ fixed,
while the translator coefficient shifts by the Lorentz action of the
displacement. The same value of $J$ does not determine the teleparallel
scalar $T$, and $J$ is not a dimensionful coupling. The extended scalar
$J_5 = J + \tfrac12\,\eta(\lambda,\lambda)$ adds the Minkowski square of the
translator. A spatial translation makes $|J_5|$ arbitrarily large, so $J_5$
is not a gravitational charge. It equals $J$ when the translator vanishes.

The parent note and the projective note live in the companion repository
named under [Sources](#sources).

## Tracks

| Import | Gets |
| --- | --- |
| `DoubleSpacetime.Basic` | Diophantine path: algebra, integer embedding, amplification, problem layers |
| `DoubleSpacetime.Algebra` | Algebra only. Gravity and logic stay out |
| `DoubleSpacetime.Gravity` | Chart, scales, the motor readings above, dual-rotor dynamics, Faraday, control |
| `DoubleSpacetime.Logic` | Four-valued logic (D4L) and the dual Hilbert layer, including the packet reading |

`Theorems.BealRegime` is compiled through
[`FoundationRegression.lean`](DoubleSpacetime/FoundationRegression.lean)
and is not re-exported from `Basic`. A `.U → .T` edit of an atlas atom
belongs in `Logic.Example.BealRegime` and does not promote classical Beal.

## Algebraic core

Proved in [`DoubleSpacetime/Algebra.lean`](DoubleSpacetime/Algebra.lean).
The companion note is `discrete-dual-spacetime`.

- Duality is a complex structure on the Lorentz sector: every boost is the
  dual of a rotation, and duality reverses $J$ while preserving $M$.
- A null translator truncates, and translators multiply by adding
  coefficients. Sandwich conjugation sends translators to translators. A
  pure boost scales the null coefficients diagonally.
- The admissible cone is nonnegative rapidities with
  $\alpha_a + \beta_a \le \pi/2$ on each axis, and
  $|J_{\mathrm{norm}}| \le 1$ on that cone. The bound is sharp.
- Cyclic exponentials are $2\pi$-periodic. Hyperbolic exponentials are not.
  Putting boosts on a $2\pi$-torus is a modelling choice. Admissibility is
  a further hypothesis, not a consequence of discretising the torus.
- The torsion-rotor image of $(\mathbb{Z}/N\mathbb{Z})^6$ is finite. It
  factorises on one axis, and it is not a product of three one-axis images.

The amplification no-go is in
[`Framework/Amplification.lean`](DoubleSpacetime/Framework/Amplification.lean).
A seed that amplifies past the admissible ceiling cannot exist. The
argument does not depend on which equation produced the seed.

## Diophantine programme

Integers embed into PGA motors by rotors and null translators. A power-sum
relation becomes `powerSumMotor = 1`. Dual-spacetime rapidities are
discretised to $(\mathbb{Z}/N\mathbb{Z})^6$, so each problem is a search
over an admissible lattice. The live Fermat route is the mixed motor of the
section above: a positive solution of degree $n \ge 3$ is mixed, and the open
face says a mixed motor is not a positive power sum. Sources:
[`DoubleSpacetime/Framework/`](DoubleSpacetime/Framework/). The companion note
is `dst-diophantine`.

| Layer | Content | Status |
| --- | --- | --- |
| 1. Faithful encoding | Additive relations as null-translator motors | Proved |
| 2. Amplification no-go | No seed amplifies past the admissible ceiling | Proved |
| 3. Bridge or residual | A classical solution would produce such a witness, or a named leaf after a closed case split | Open |

The proof challenge is layer 3. Diagnostic bridges are recorded so they
can be told apart from the live route. `FermatAdmissibleBridge`,
`FermatModularBridge`, and `BealAdmissibleBridge` are diagnostic.
`AbcAdmissibleBridge` is false: $(1,8,9)$ has quality greater than $1$
and an admissible mismatch. PGA integer-rotor height is not globally
bounded.

### Live status

| Conjecture | Live layer | Status |
| --- | --- | --- |
| Fermat | [`FermatMixed.lean`](DoubleSpacetime/Theorems/FermatMixed.lean), [`FermatMotor.lean`](DoubleSpacetime/Embedding/FermatMotor.lean) | Dual-axis motor: boost $\alpha = \log(\sqrt{a^2+b^2}/\|c\|)$ on axis 0, cyclic angle $\beta = \arctan(\|b\|/\|a\|)$ on axis 1. Degree $2$ is pure cyclic. For $n \ge 3$ every positive solution is mixed. On a positive integer solution the excess $a^2+b^2-c^2$ is a positive integer, and the boost is at least $\tfrac12\log(1+1/c^2)$. An odd prime exponent dividing none of three coprime positive bases factorises the third base, and those pure powers rebuild the bases. Excess `1` makes the boost lower bound meet the polar radial factor. The full residual follows from `FermatMixedMotorOddPrimeResidual`. The open face is an odd prime `n ≥ 5`. Exponents divisible by `3` or by `4` are mathlib. Classical Fermat is not claimed, and this route does not assume `fermatLastTheorem`. |
| Beal | [`Beal.lean`](DoubleSpacetime/Theorems/Beal.lean) and the slice files | Furthest along. `beal_conjecture_pos_of_fine_residuals_even_split` reduces positive Beal to the FLT axiom and six residuals. Classical Beal remains open. |
| abc | [`Abc.lean`](DoubleSpacetime/Theorems/Abc.lean) | The continuous bridge is false. The live statement is `AbcModularBridge`. |
| Riemann | [`Riemann.lean`](DoubleSpacetime/Theorems/Riemann.lean) | `RiemannAdmissibleBridge`, with rational-grid certificates of denominator $\le 20$. This is not mathlib's `riemannZeta`. |
| Goldbach | [`Goldbach.lean`](DoubleSpacetime/Theorems/Goldbach.lean) | `GoldbachAdmissibleBridge`. Even targets $4 \le n \le 100$ are certified. The integer height of a target does not depend on a prime pair. |
| Polignac | [`Polignac.lean`](DoubleSpacetime/Theorems/Polignac.lean) | `PolignacAdmissibleBridge`. The gap $2k$ lies on the phase iff $k = 1$. Twin pairs have an admissible relative rotor. The normalised mismatch falls under every positive tolerance. |
| Collatz | [`Collatz.lean`](DoubleSpacetime/Theorems/Collatz.lean) | `CollatzAdmissibleBridge`. The admissible integer-boost cone contains only $1$ and $2$. Every start $n \le 2^{20}$ reaches $1$. Any other cycle has normalised height greater than $100$. |

Goldbach and Polignac share one phase, the hyperbola
$(n/2)^2 - k^2 = pq$
([`AdditivePhase.lean`](DoubleSpacetime/Theorems/AdditivePhase.lean)).
Neither conjecture is claimed there.

### Beal frontier

Positive classical Beal follows from `fermatLastTheorem` together with six
residuals. The slices below are closed. What remains is the leaf column.
Finite coprime-free boxes in
[`BealFinite.lean`](DoubleSpacetime/Theorems/BealFinite.lean) do not close
an infinite leaf. Window winding produces a modular witness from a
fractional gap in $[2\pi/k, 4\pi/k)$. The balanced regime sits below that
window, so winding does not close it.

| Closed | By |
| --- | --- |
| Exponent gcd $d \ge 3$ | `fermatLastTheorem`. If $3 \mid d$ or $4 \mid d$, mathlib's Fermat theorems for exponents $3$ and $4$ close the slice with no extra axiom |
| Positive unit base | `mihailescu` |
| Two-equal cubes, and a shared exponent $n \ge 4$ whose third exponent is a multiple of $3$ | `darmonMerelCube` |
| Even-sum slice at hypotenuse exponent $5$, and a shared exponent whose third exponent is a multiple of $5$ | `fermatSignatureNN5` |
| Gaussian leaf $\alpha^3 + 2\beta^3 = \gamma^3$ | `eulerAffineCubeAddTwo` |
| Coprime sum of two cubes equal to an $n$th power, for $3 \le n \le 10^9$, every even $n \ge 4$, and every multiple of such an exponent, together with every cube-pair shape of that form. $(3,3,10^9+1)$ is this closure because $7$ divides the hypotenuse. A prime exponent past $10^9$ is not this closure | `sumTwoCubesNotPerfectPower` |
| Coprime sum of two cubes equal to a prime power $p \ge 17$ with $p \equiv 2 \pmod 3$, and every exponent divisible by such a prime, on a cube-pair seat. A prime past $10^9$ with $p \equiv 1 \pmod 3$ stays open | `freitasSumTwoCubesPrime` |
| Signature $(3,4,5)$ in every order | `siksekStoll345` |
| A repeated five beside $7$ or $19$, and two exponents divisible by $5$ with the third divisible by $7$ or $19$ | `sumTwoFifthsNotSeventhOrNineteenth` |
| Two exponents divisible by $5$, the third by $11$, $13$, or $17$ | `sumTwoFifthsNotStollPrime`. Stoll's chapter removes the GRH hypothesis for these three primes. Primes $p \ge 23$ stay conditional there and are not axioms. $(7,7,11)$ is not this statement |
| Even two-equal sum whose common exponent is divisible by $4$, hypotenuse at least $4$ | `bennettEllenbergNg` |
| Equal exponents $2\ell$ and $2m$, with primes $\ell,m\ge 5$, and hypotenuse divisible by $7$, $11$, or $13$ | `anniSiksekDoublePrimeSum`. Anni–Siksek for $7$ and $11$; Billerey–Chen–Dembélé–Dieulefait–Freitas remove the $\ell,m\neq 7$ exception at $13$. $(22,22,7)$ is this shape |
| Equal exponents $2\ell$ and $2m$, with primes $\ell,m\neq 5$, and hypotenuse divisible by $17$ | `michaudJacobsPrimeSeventeenth`. The case $\ell=m=5$ stays with `sumTwoFifthsNotStollPrime`. $(14,14,17)$ is this shape |
| Pythagorean slice in which $4$ divides at least two reduced exponents | Internal, from coprime Pythagorean triples |

| Live leaf | Still open |
| --- | --- |
| `BealEqualOddTwoFactorExpGeFiveResidual` | Odd Gaussian exponent $e \ge 5$. The case $e = 3$ is the Euler leaf |
| `BealTwoEqualEvenSumExpGeSevenOutsideAnniSeventeenthResidual` | Even common exponent, hypotenuse $z \ge 7$, outside the closed shapes. $(10,10,23)$ and $(14,14,19)$ remain. $(22,22,7)$ is an Anni–Siksek even sum |
| `BealTwoEqualEvenDiffOutsideFifthPairResidual` | Even-difference two-equal body outside the closed shapes |
| `BealTwoEqualOddOutsideFifthPairResidual` | Odd two-equal body outside the closed shapes. $(5,5,23)$ and $(7,7,11)$ remain. $(5,5,11)$ is a fifth-power pair. A prime hypotenuse past $10^9$ with $p \equiv 2 \pmod 3$ is Freitas; $p \equiv 1 \pmod 3$ stays |
| `BealAllDistinctOutsideFifthPairResidual` | Pairwise distinct exponents outside the closed shapes. $(3,5,7)$ remains |
| `BealPythagoreanUnequalOddOutsideAnniSeventeenthResidual` | Exponent gcd $2$, at least two reduced exponents odd, outside the closed shapes. $(22,22,14)$ is an Anni–Siksek even sum |

### Explicit axioms

mathlib at this pin (`v4.35.0`) does not contain these theorems. Each one
is an `axiom` in `Theorems/`, used by the Beal reduction. None of them is
a Lean proof of the cited theorem, and none of them is the live Fermat
route.

| Declaration | File | Statement used here |
| --- | --- | --- |
| `fermatLastTheorem` | [`FermatLast.lean`](DoubleSpacetime/Theorems/FermatLast.lean) | Wiles. Closes Beal exponent gcd $d \ge 3$ |
| `mihailescu` | [`Mihailescu.lean`](DoubleSpacetime/Theorems/Mihailescu.lean) | The only perfect-power difference of $1$ with exponents greater than $1$ is $3^2 - 2^3 = 1$ |
| `darmonMerelCube` | [`DarmonMerel.lean`](DoubleSpacetime/Theorems/DarmonMerel.lean) | No coprime nonzero solution of $a^n + b^n = c^3$ for $n \ge 4$ |
| `fermatSignatureNN5` | [`FermatNN5.lean`](DoubleSpacetime/Theorems/FermatNN5.lean) | No coprime nonzero solution of $a^n + b^n = c^5$ for $n \ge 4$ |
| `eulerAffineCubeAddTwo` | [`EulerCube.lean`](DoubleSpacetime/Theorems/EulerCube.lean) | The only rational points of $X^3 + 2Y^3 = 1$ are $(1,0)$ and $(-1,1)$ |
| `sumTwoCubesNotPerfectPower` | [`Bruin.lean`](DoubleSpacetime/Theorems/Bruin.lean) | No coprime nonzero solution of $a^3 + b^3 = c^n$ in the range above |
| `freitasSumTwoCubesPrime` | [`Bruin.lean`](DoubleSpacetime/Theorems/Bruin.lean) | No coprime nonzero solution of $a^3 + b^3 = c^p$ for a prime $p \ge 17$ with $p \equiv 2 \pmod 3$ |
| `siksekStoll345` | [`SiksekStoll.lean`](DoubleSpacetime/Theorems/SiksekStoll.lean) | Every coprime integer solution of $x^3 + y^4 + z^5 = 0$ has a vanishing coordinate |
| `sumTwoFifthsNotSeventhOrNineteenth` | [`DahmenSiksek.lean`](DoubleSpacetime/Theorems/DahmenSiksek.lean) | No coprime nonzero solution of $a^5 + b^5 = c^l$ for $l = 7$ or $l = 19$ |
| `sumTwoFifthsNotStollPrime` | [`DahmenSiksek.lean`](DoubleSpacetime/Theorems/DahmenSiksek.lean) | No coprime nonzero solution of $a^5 + b^5 = c^l$ for $l = 11$, $13$, or $17$ |
| `bennettEllenbergNg` | [`BennettEllenbergNg.lean`](DoubleSpacetime/Theorems/BennettEllenbergNg.lean) | No coprime nonzero solution of $A^4 + B^2 = C^n$ for $n \ge 4$ |
| `anniSiksekDoublePrimeSum` | [`AnniSiksek.lean`](DoubleSpacetime/Theorems/AnniSiksek.lean) | No coprime nonzero solution of $a^{2\ell}+b^{2m}=c^p$ for primes $\ell,m\ge 5$ and $p\in\{7,11,13\}$ |
| `michaudJacobsPrimeSeventeenth` | [`AnniSiksek.lean`](DoubleSpacetime/Theorems/AnniSiksek.lean) | No coprime nonzero solution of $a^{2\ell}+b^{2m}=c^{17}$ for primes $\ell,m\neq 5$ |

### Finite certificates

`native_decide` searches. Each certificate is exhaustive inside its box
and says nothing about the complement.

| Search | Bound |
| --- | --- |
| Beal, coprime perfect powers | Bases $\le 24$, exponents $3,\ldots,8$ |
| Beal, open-residual filter | Bases $\le 80$, exponents $3,\ldots,7$ |
| Primitive kernel $\alpha^3 + 2\beta^3 = \gamma^3$ | $\alpha,\beta \le 400$ |
| abc | $c \le \mathrm{rad}(abc)^2$ for primitive triples with $c \le 100$; $c \le 2\,\mathrm{rad}(abc)$ for $c \le 80$. The triples $(1,80,81)$ and $(3,125,128)$ lie outside the admissible cone |
| Goldbach | Even sums $4 \le n \le 100$ |
| Polignac | Gap $2k$ on the phase iff $k = 1$; $(3,7)$ outside the cone, $(7,11)$ inside |
| Collatz | Every $n \le 2^{20}$ reaches $1$ |
| Riemann rational grid | Denominator $\le 20$ |

## The rest of the gravity barrel

Parallel track, barrel [`DoubleSpacetime/Gravity.lean`](DoubleSpacetime/Gravity.lean).
The module docstring there is the index of every submodule. The motor
readings are the section above. Regression examples live in
[`Gravity/Regression.lean`](DoubleSpacetime/Gravity/Regression.lean) and
add no claim. Algebraic $J$ is the internal mismatch of one particle. The
direction of free fall is the displaced Killing motor, and the body-frame
commutator along a fixed generator is a third object. $J$ is not the
Weitzenböck density $T$ and not a dimensionful coupling.

### Chart and checked windows

On the diagonal radial coframe the vacuum condition freezes the
teleparallel quadratic at the flat spherical value $-2/r^2$ and selects
$A = 1 - r_s/r$. The same value of $J$ does not determine $T$. On the
exterior the powers of the speed cancel and $d^2 r/d\tau^2 = -r_s/(2r^2)$.
One integration recovers $(dr/d\tau)^2 = E^2 - A$.

Two classical windows are proved from external elements, and they do not
derive $G$:

- Mercury's exterior radial return lies in $(42, 44)$ arcseconds per
  Julian century (`Mercury`).
- An exterior null ray that turns at the nominal solar radius has
  azimuthal excess in $(17/10, 9/5)$ arcseconds (`SolarDeflection`).
  No eclipse residual is claimed. This is not `Lensing.interiorDeflection`.

A ray below the photon-sphere value has no turning point on the classical
exterior. On either recorded admissible ceiling the same ray turns inside
the freeze and returns (`PhotonReturn`).

[`Kerr.lean`](DoubleSpacetime/Gravity/Kerr.lean) induces the Kerr metric on
$\Sigma > 0$ and $\Delta > 0$. Zero spin returns exterior Schwarzschild.
The cross term is not a pure azimuthal boost. The horizon $\Delta = 0$ is
not claimed. A named window on that chart, frame dragging or equatorial
perihelion, would be a chart window and stays off the work order.

### Scales that stay inputs

`SI` holds external rational stand-ins. Comparing $c$ with $G$ does not
derive $G$. The admissible ceiling, read as a redshift floor, does not
form a one-way horizon $A = 0$ on that chart.

Scattering signs fix a window and refuse a point. A negative sign at $1/2$ and
a positive sign on $[1, 2]$ are exactly $1/2 < r_1 < 1$, so
$14/15 < \ell < 19/10$. The sign labels the radius. Length $1$ selects
$r_1 = 1/(2x_1)$. Channel theorems still take $r_1$ as an
input (`SignReversal`, `ScatteringScale`, `StrongChannel`, `LengthRule`).

On the three-sphere, $v^2 = (GM/R)\, f(r/R)$ (`CompactS3`). Laying the
same period along the dual direction gives
$g = \sqrt{a_0 g_N}\,\coth\sqrt{a_0/g_N}$ and $v^4 = GMa_0$
(`DualImage`). The acceleration $a_0$ is an input. $G$, $a_0$, $\alpha$,
and one value of $\ell$ stay underived. No numerical baryon yield is
derived. `GalaxyCurve` refuses `dst_derives_a0`.

### Channels and shells

[`DualRotorDynamics.lean`](DoubleSpacetime/Gravity/DualRotorDynamics.lean)
is the Euler–Lagrange system of the written opposite-sign density. In the
sum and difference channels the mismatch is free and the common rapidity
is sourced. The companion note is `dst-dynamic-equation`.

On the equal-scale locus the electromagnetic force is the Coulomb force
divided by the interference factor $\gamma_s$. The sign of $\gamma_s$ is
the repulsion. The length $\ell$ is an input. No angular momentum is
assigned, and $\alpha$ is not derived. The constant factor $1$ puts the
gross-structure ladder on the rational Rydberg ratios, so the Balmer and
Lyman ratios are those rationals (`HydrogenRepulsion`). The factor
$\gamma_s$ is a repulsive correction on the outer well. Reading energies
off its nodes does not recover those ratios. No fine structure is claimed.

An unlike pair exerts both channel terms at every separation. Vanishing
of that pair force does not depend on the separation (`BothChannels`).
The counts $2$, $8$, $18$, and $32$ are two chiral seats on directional
patterns through degrees $0$ through $3$. They are not indices of the
nodes of $\gamma_s$, and they are not spectroscopic labels. The gravity-only
term on a finite set is `LayerForce`: positive where $\gamma_s < 0$, summed
along the separations. $\ell$ and $G$ stay inputs. The companion notes are
`dst-electron-shell` and `dst-strong-interaction`.

### Faraday and dual-only control

Faraday coefficients occupy the same six generators as the torsional
bivector: electric on the boosts, magnetic on the rotations. Duality
sends $(E, B)$ to $(B, -E)$. Compact $\mathrm{SU}(2)$ in this development
is the dual rotor. It is not a symmetry of one fixed projector.

Dual-only motion conserves $J + M$ and cannot raise $J$. The mass ceiling
on $|J| \le \pi^2/8$ is

$$
M_{\mathrm{norm}} \le \tfrac56 + \tfrac32 J_{\mathrm{norm}}^2.
$$

The exact image of the cone is the three-lobed envelope of
[`ControlDomain.lean`](DoubleSpacetime/Gravity/ControlDomain.lean). A
dual-only motion meets that envelope at most once. A neutral configuration
weighs at most $5\pi^2/16$. Past the free-sitting mass $3\pi^2/16$ the
cheapest neutral hold is $2m$ times the excess. A circular potential lowers
the mean of $J$ by a helicity-even ponderomotive, at most $\pi^2/32$ on a
cycle that stays in the cone. No helicity-odd drive of $J$ is derived.

No theorem in this track asserts `dst_derives_G`, `dst_derives_a0`,
`dst_derives_alpha_s`, `dst_derives_lambda`, Maxwell's equations, a
Weinberg angle, $W$ or $Z$ masses, a chiral $\mathrm{SU}(2)$ symmetry of
a fixed projector, a $V$–$A$ coupling, a helicity-odd drive of $J$, a
phase velocity, or a numerical baryon yield.

## Four-valued logic

Parallel track, barrel [`DoubleSpacetime/Logic.lean`](DoubleSpacetime/Logic.lean).
The companion note is `dst-4-valued-logic`.

A proposition is an admissible torsion configuration. Collapse of
$J_{\mathrm{norm}} \in [-1,1]$ yields four labels
([`TruthValue.lean`](DoubleSpacetime/Logic/TruthValue.lean)):
$|T\rangle$ at $0$ (perfect balance), $|U\rangle$ on $(0,1)$
(boost-dominant), $|F\rangle$ at $+1$ (pure boost), and $|B\rangle$ on
$[-1,0)$ (rotation-dominant). Outside $[-1,1]$ classification is refused.
Conjunction with negation never saturates the negative wall, so
$\{P, \neg P\}$ does not explode. The Gödel residuum of $\min$ and the
regime implication disagree at $U \to T$ and at $B \to T$.

Vacuum and a balanced massive seed can share the label $T$, because the
amplitude layer carries a second observable, the mass. The Killing form
is indefinite, so self-overlap is not a Born probability. Beal and Fermat
status boards in `Logic/Example/` label closed slices, diagnostic
bridges, and live residuals differently. The boards do not entail the
classical conjectures.

`Logic/Quantum/` is the same logic. The packet reading of a motor is the
section [What a packet reads](#what-a-packet-reads). The dual rotor is
$\mathrm{SU}(2)$. A unit-determinant total rotor preserves the mass. A joint
state of two dual spinors has invariant $\det\Psi$, which vanishes exactly
on product states, and the singlet reaches the CHSH value $2\sqrt{2}$. The
layer does not produce a mass from torsion. A finite discrete rotor image
is not a count of generations. The companion notes are `dst-de-broglie-wave`
and `dst-quantum-gravity`.

## Repository layout

```
DoubleSpacetime.lean            Root: Basic and Gravity
DoubleSpacetime/
  Basic.lean                   Diophantine public API
  Algebra.lean                 Algebra barrel
  Algebra/                     PGA, Cl(3,1), Cl(9,1), motors, J, discrete torus
  Embedding/                   Integer rotors, translators, Fermat motor, height
  Framework/                   Power sums, lattice, descent, amplification
  Theorems/                    Problem layers, thirteen axioms, finite certificates
  FoundationRegression.lean    CI-facing examples, including the Beal atlas
  Gravity.lean                 Gravity barrel and module index
  Gravity/                     Chart, the motor readings, scales, dynamics, Faraday, control
  Logic.lean                   D4L barrel
  Logic/                       D4L, and Logic/Quantum (the packet reading)
Goals/                         Open targets. Sorry allowed. Not imported by the library
```

English and Japanese notes live in the companion repository, not in this tree.

## Sources

Notes live in
[hypernumbernet/double-spacetime-doc](https://github.com/hypernumbernet/double-spacetime-doc).
English sources are at the repository root. Each one has a Japanese
counterpart in `japanese/`, with the same claims and the file name
`<stem>-ja.tex`. Both languages compile with LuaLaTeX from the directory
that contains the source. Japanese sources load `luatexja`. A title there
is the title of that note. This library is the record when the two disagree.

The notes below are the ones this map refers to. Further notes in that
repository, including astrophysical readings and arithmetic sketches, are
not theorems of this library and are not indexed here.

| Track | Source | Subject |
| --- | --- | --- |
| Gravity | [`double-spacetime-theory.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/double-spacetime-theory.tex) | Gravity as torsion between usual and dual spacetime |
| Gravity | [`discrete-dual-spacetime.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/discrete-dual-spacetime.tex) | Admissible ceiling and the finite discrete rotor image |
| Gravity | [`dst-pga.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-pga.tex) | Duality, null translations, motors, and the direction of gravity |
| Gravity | [`dst-galactic-rotation.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-galactic-rotation.tex) | Dual-direction images of a spherical source. The acceleration $a_0$ is an input |
| Gravity | [`dst-3-sphere-log.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-3-sphere-log.tex) | Log chart of the three-sphere |
| Gravity | [`dst-dynamic-equation.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-dynamic-equation.tex) | Written action, free mismatch, neighbouring oscillator |
| Gravity | [`dst-electron-shell.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-electron-shell.tex) | Signed electrostatic force, seats, bonds, and the enclosure spectrum |
| Gravity | [`dst-strong-interaction.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-strong-interaction.tex) | Repulsive layer, the rapidity threshold, and seat counts |
| Gravity | [`dst-cold-fusion.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-cold-fusion.tex) | Restoring seat of a like pair in an octahedral cage |
| Gravity | [`dst-beta-decay.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-beta-decay.tex) | Neutron $\beta$ decay as replacement of rotor class |
| Gravity | [`dst-gravitational-lensing.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-gravitational-lensing.tex) | Torsion stars and the return of a captured ray |
| Gravity | [`dst-warp.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-warp.tex) | A phase velocity above the null speed. The sentence is not a theorem. No phase velocity is defined in this library |
| Diophantine | [`dst-diophantine.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-diophantine.tex) | Amplification programme. The live residuals and bridges above remain open |
| Logic | [`dst-4-valued-logic.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-4-valued-logic.tex) | Four labels, amplitudes, and the dual Hilbert layer |
| Logic | [`dst-de-broglie-wave.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-de-broglie-wave.tex) | Dual-rotor phase lag |
| Logic | [`dst-quantum-gravity.tex`](https://github.com/hypernumbernet/double-spacetime-doc/blob/main/dst-quantum-gravity.tex) | Dirac spinor, two-spinor invariant, and torsional mismatch |

## Build

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) at
`leanprover/lean4:v4.35.0`. mathlib is the matching revision in
[`lakefile.toml`](lakefile.toml). Install [elan](https://github.com/leanprover/elan),
then from the repository root:

```bash
lake build
```

That builds the root (Diophantine path and gravity) and the logic barrel.
`Basic` does not re-export the parallel barrels. A module can still be
built on its own:

```bash
lake build DoubleSpacetime.Gravity
lake build DoubleSpacetime.Logic
```

Open targets are a separate library. `sorry` is allowed there, and the
default build does not include it:

```bash
lake build Goals
```

Continuous integration
([`.github/workflows/lean_action_ci.yml`](.github/workflows/lean_action_ci.yml))
on a pull request rejects `sorry` and any axiom outside the thirteen names
above ([`scripts/check_main_library.sh`](scripts/check_main_library.sh)) and
reports the open goal count. It does not build Lean. A full build, including
`Goals`, runs only from a manual workflow dispatch, using
[lean-action](https://github.com/leanprover/lean-action). A toolchain change
on `main` or `master` is tagged by
[`.github/workflows/create-release.yml`](.github/workflows/create-release.yml).
Dependency updates are manual, through
[`.github/workflows/update.yml`](.github/workflows/update.yml).

`FoundationRegression` is the CI-facing sample of the Diophantine path,
including the Beal and Fermat atlases. The priority of open aims is
recorded in [`Goals/README.md`](Goals/README.md).
