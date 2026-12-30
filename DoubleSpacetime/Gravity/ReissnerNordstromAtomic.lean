import DoubleSpacetime.Gravity.CosmicSignTransition
import DoubleSpacetime.Gravity.Mercury
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option linter.style.native false

/-!
# Reissner–Nordström charge length and the exterior metric function

The charge spacetime length `r_Q = √(G k e² / c⁴)` is an external SI stand-in built
only from `G`, the Coulomb prefactor, `c`, and the elementary charge. The metric
function `f(r) = 1 − 2M/r + r_Q²/r²` is the classical Reissner–Nordström mass
factor in geometric units (`M = GM/c²`, `r_Q` the charge length). No identification
of `f` with the equal-scale interference factor `gammaSEqual` is claimed. The
DST signed Coulomb law remains `coulombForce` divided by `gammaSEqual`.
-/

namespace DoubleSpacetime

namespace Gravity

open Real SI Mercury

/-! ### SI charge spacetime length -/

/-- Squared charge length \(r_Q^2 = G\alpha\hbar / c^3\) (m²). -/
def chargeSpacetimeLengthSq : ℚ :=
  GApprox * fineStructureApprox * hbarApprox / speedOfLight ^ 3

def chargeSpacetimeLengthSq_num : ℕ :=
  GMantissa * fineStructureMantissa * hbarMantissa

def chargeSpacetimeLengthSq_den : ℕ :=
  10 ^ (GScale + fineStructureScale + hbarScale) * speedOfLightNat ^ 3

theorem chargeSpacetimeLengthSq_eq_num_div_den :
    chargeSpacetimeLengthSq =
      (chargeSpacetimeLengthSq_num : ℚ) / chargeSpacetimeLengthSq_den := by
  unfold chargeSpacetimeLengthSq chargeSpacetimeLengthSq_num chargeSpacetimeLengthSq_den
  unfold GApprox fineStructureApprox hbarApprox speedOfLight
  unfold GMantissa GScale fineStructureMantissa fineStructureScale
    hbarMantissa hbarScale speedOfLightNat
  field_simp
  ring

private theorem chargeSpacetimeLengthSq_den_pos :
    (0 : ℚ) < (chargeSpacetimeLengthSq_den : ℚ) := by
  unfold chargeSpacetimeLengthSq_den GScale fineStructureScale hbarScale speedOfLightNat
  norm_num

theorem chargeSpacetimeLengthSq_pos : (0 : ℚ) < chargeSpacetimeLengthSq := by
  rw [chargeSpacetimeLengthSq_eq_num_div_den]
  unfold chargeSpacetimeLengthSq_num GMantissa fineStructureMantissa hbarMantissa
  exact div_pos (by norm_num) chargeSpacetimeLengthSq_den_pos

/-- Electron geometric mass \(Gm_e/c^2\) in metres. -/
def electronGeometricMass : ℚ :=
  GApprox * electronMassApprox / speedOfLight ^ 2

def electronGeometricMass_num : ℕ :=
  GMantissa * electronMassMantissa

def electronGeometricMass_den : ℕ :=
  10 ^ (GScale + electronMassScale) * speedOfLightNat ^ 2

theorem electronGeometricMass_eq_num_div_den :
    electronGeometricMass =
      (electronGeometricMass_num : ℚ) / electronGeometricMass_den := by
  unfold electronGeometricMass electronGeometricMass_num electronGeometricMass_den
  unfold GApprox electronMassApprox speedOfLight
  unfold GMantissa GScale electronMassMantissa electronMassScale speedOfLightNat
  field_simp
  ring

theorem electronGeometricMass_pos : (0 : ℚ) < electronGeometricMass := by
  rw [electronGeometricMass_eq_num_div_den]
  unfold electronGeometricMass_num electronGeometricMass_den
    GMantissa electronMassMantissa GScale electronMassScale speedOfLightNat
  norm_num

noncomputable def chargeSpacetimeLength : ℝ :=
  Real.sqrt (chargeSpacetimeLengthSq : ℝ)

theorem chargeSpacetimeLength_sq :
    chargeSpacetimeLength ^ 2 = chargeSpacetimeLengthSq := by
  unfold chargeSpacetimeLength
  exact Real.sq_sqrt (by exact_mod_cast chargeSpacetimeLengthSq_pos.le)

theorem chargeSpacetimeLength_pos : 0 < chargeSpacetimeLength := by
  unfold chargeSpacetimeLength
  exact Real.sqrt_pos.mpr (by exact_mod_cast chargeSpacetimeLengthSq_pos)

theorem chargeSpacetimeLengthSq_bounds :
    ((1379 : ℚ) / 10 ^ 39) ^ 2 < chargeSpacetimeLengthSq ∧
      chargeSpacetimeLengthSq < ((1381 : ℚ) / 10 ^ 39) ^ 2 := by
  rw [chargeSpacetimeLengthSq_eq_num_div_den]
  unfold chargeSpacetimeLengthSq_num chargeSpacetimeLengthSq_den GMantissa
    fineStructureMantissa hbarMantissa GScale fineStructureScale hbarScale speedOfLightNat
  constructor <;> native_decide

theorem chargeSpacetimeLength_bounds :
    (1379 : ℝ) / 10 ^ 39 < chargeSpacetimeLength ∧
      chargeSpacetimeLength < (1381 : ℝ) / 10 ^ 39 := by
  have hsq := chargeSpacetimeLengthSq_bounds
  have hsq₁ : ((1379 : ℚ) / 10 ^ 39) ^ 2 < (chargeSpacetimeLengthSq : ℝ) :=
    by exact_mod_cast hsq.1
  have hsq₂ : (chargeSpacetimeLengthSq : ℝ) < ((1381 : ℚ) / 10 ^ 39) ^ 2 :=
    by exact_mod_cast hsq.2
  have hlo : (1379 : ℝ) / 10 ^ 39 <
      Real.sqrt (chargeSpacetimeLengthSq : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1379 : ℝ) / 10 ^ 39)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq₁
  have hhi : Real.sqrt (chargeSpacetimeLengthSq : ℝ) <
      (1381 : ℝ) / 10 ^ 39 := by
    have hsqnonneg : 0 ≤ (chargeSpacetimeLengthSq : ℝ) :=
      by exact_mod_cast chargeSpacetimeLengthSq_pos.le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1381 : ℝ) / 10 ^ 39)]
    exact Real.sqrt_lt_sqrt hsqnonneg hsq₂
  simpa [chargeSpacetimeLength] using ⟨hlo, hhi⟩

/-! ### Classical RN metric function -/

/-- Reissner–Nordström metric factor `f(r) = 1 − 2M/r + r_Q²/r²` in geometric units. -/
noncomputable def reissnerNordstromF (M rQ r : ℝ) : ℝ :=
  1 - 2 * M / r + rQ ^ 2 / r ^ 2

theorem reissnerNordstromF_eq_quadratic {M rQ r : ℝ} (hr : r ≠ 0) :
    reissnerNordstromF M rQ r = (r ^ 2 - 2 * M * r + rQ ^ 2) / r ^ 2 := by
  unfold reissnerNordstromF
  field_simp [hr]

theorem reissnerNordstrom_no_horizon {M rQ : ℝ} (hM : 0 ≤ M) (hrQ : 0 < rQ) (hdom : M < rQ) :
    ∀ r > 0, 0 < reissnerNordstromF M rQ r := by
  intro r hr
  have hneq : r ≠ 0 := hr.ne'
  rw [reissnerNordstromF_eq_quadratic hneq]
  have hr2 : 0 < r ^ 2 := by positivity
  apply div_pos ?_ hr2
  have hpos : 0 < r ^ 2 - 2 * M * r + rQ ^ 2 := by
    have h : r ^ 2 - 2 * M * r + rQ ^ 2 = (r - M) ^ 2 + (rQ ^ 2 - M ^ 2) := by ring
    rw [h]
    nlinarith [sq_nonneg (r - M), hdom, hM, hrQ]
  exact hpos

private theorem electronGeometricMass_den_pos :
    (0 : ℚ) < (electronGeometricMass_den : ℚ) := by
  unfold electronGeometricMass_den GScale electronMassScale speedOfLightNat
  norm_num

theorem electronGeometricMass_lt_1379_over_10_50 :
    electronGeometricMass < (1379 : ℚ) / (10 : ℚ) ^ 50 := by
  rw [electronGeometricMass_eq_num_div_den]
  have hden := electronGeometricMass_den_pos
  rw [div_lt_iff₀ hden]
  have h50 : (0 : ℚ) < (10 : ℚ) ^ 50 := by norm_num
  field_simp [h50]
  unfold electronGeometricMass_num electronGeometricMass_den
    GMantissa electronMassMantissa GScale electronMassScale speedOfLightNat
  native_decide

theorem electron_geometric_mass_lt_charge_length :
    (electronGeometricMass : ℝ) < chargeSpacetimeLength := by
  have hMhi : (electronGeometricMass : ℝ) < (1379 : ℝ) / (10 : ℝ) ^ 50 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr electronGeometricMass_lt_1379_over_10_50
  have hrq := chargeSpacetimeLength_bounds.1
  linarith

theorem electron_rn_horizon_free :
    ∀ r > (0 : ℝ), 0 < reissnerNordstromF (electronGeometricMass : ℝ) chargeSpacetimeLength r := by
  have hM : (0 : ℝ) ≤ (electronGeometricMass : ℝ) := by exact_mod_cast electronGeometricMass_pos.le
  have hrQ : 0 < chargeSpacetimeLength := chargeSpacetimeLength_pos
  exact reissnerNordstrom_no_horizon hM hrQ electron_geometric_mass_lt_charge_length

/-! ### Balance radius of mass and charge terms -/

/-- Radius where gravitational and charge terms in `f` have equal magnitude: `r = r_Q²/(2M)`. -/
noncomputable def reissnerBalanceRadius (M rQ : ℝ) : ℝ :=
  rQ ^ 2 / (2 * M)

theorem reissnerBalanceRadius_equilib {M rQ r : ℝ} (hM : M ≠ 0) (hr : r ≠ 0)
    (hbal : r = reissnerBalanceRadius M rQ) :
    2 * M / r = rQ ^ 2 / r ^ 2 := by
  unfold reissnerBalanceRadius at hbal
  rw [hbal]
  field_simp [hM, hr, (show (2 : ℝ) * M ≠ 0 from mul_ne_zero (by norm_num) hM)]

end Gravity

end DoubleSpacetime