import DoubleSpacetime.Gravity.LayerForce
import DoubleSpacetime.Gravity.ScatteringScale
import DoubleSpacetime.Gravity.TorsionalLayer
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.native false

/-!
# Attraction–repulsion crossover on the first equal-scale shell

The gravity-only chart label `gravityLayerTerm` is attractive when the equal-scale
interference factor is positive and repulsive when it is negative (`LayerForce`).
At fixed channel length `ℓ`, the phase `ℓ/(2r)` decreases as the separation `r`
grows. Crossing the first node `resonanceRoot1` therefore flips the sign once on
the interval where the phase stays below `π`. The crossover radius is
`ℓ/(2·resonanceRoot1)`. No cosmological constant, no dark-energy term, and no
identification with `CompactS3` cotangent zeros is claimed.
-/

namespace DoubleSpacetime

namespace Gravity

open Real Set

/-- Equal-scale phase `ℓ/(2r)` used by `gammaSEqual` in `gravityLayerTerm`. -/
noncomputable def equalScalePhase (ℓ r : ℝ) : ℝ :=
  ℓ / (2 * r)

/-- First-shell crossover radius: phase equals `resonanceRoot1`. -/
noncomputable def firstShellCrossoverRadius (ℓ : ℝ) : ℝ :=
  ℓ / (2 * resonanceRoot1)

theorem equalScalePhase_pos {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    0 < equalScalePhase ℓ r := by
  unfold equalScalePhase
  exact div_pos hℓ (mul_pos (by norm_num) hr)

theorem phase_lt_root1_iff_crossover {ℓ r : ℝ} (_hℓ : 0 < ℓ) (hr : 0 < r) :
    ℓ / (2 * r) < resonanceRoot1 ↔ firstShellCrossoverRadius ℓ < r := by
  unfold firstShellCrossoverRadius
  have hxpos : (0 : ℝ) < resonanceRoot1 :=
    lt_trans (by norm_num) firstNode_num_window.1
  have h2r : (2 : ℝ) * r ≠ 0 := by positivity
  have h2x : (2 : ℝ) * resonanceRoot1 ≠ 0 := by positivity
  field_simp

theorem phase_gt_root1_iff_below_crossover {ℓ r : ℝ} (_hℓ : 0 < ℓ) (hr : 0 < r) :
    resonanceRoot1 < ℓ / (2 * r) ↔ r < firstShellCrossoverRadius ℓ := by
  unfold firstShellCrossoverRadius
  have hxpos : (0 : ℝ) < resonanceRoot1 :=
    lt_trans (by norm_num) firstNode_num_window.1
  have h2r : (2 : ℝ) * r ≠ 0 := by positivity
  have h2x : (2 : ℝ) * resonanceRoot1 ≠ 0 := by positivity
  field_simp

theorem phase_lt_pi_iff_outer {ℓ r : ℝ} (_hℓ : 0 < ℓ) (hr : 0 < r) :
    ℓ / (2 * r) < π ↔ ℓ / (2 * π) < r := by
  have h2r : (2 : ℝ) * r ≠ 0 := by positivity
  have h2π : (2 : ℝ) * π ≠ 0 := by positivity
  field_simp

/-- Phase stays on the first repulsive branch `resonanceRoot1 < x < π`. -/
def inFirstRepulsiveShell (ℓ r : ℝ) : Prop :=
  resonanceRoot1 < equalScalePhase ℓ r ∧ equalScalePhase ℓ r < π

theorem inFirstRepulsiveShell_iff {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r) :
    inFirstRepulsiveShell ℓ r ↔
      r < firstShellCrossoverRadius ℓ ∧ ℓ / (2 * π) < r := by
  unfold inFirstRepulsiveShell
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨
      (phase_gt_root1_iff_below_crossover hℓ hr).mp hlo,
      (phase_lt_pi_iff_outer hℓ hr).mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨
      (phase_gt_root1_iff_below_crossover hℓ hr).mpr hlo,
      (phase_lt_pi_iff_outer hℓ hr).mpr hhi⟩

theorem slowPairAttracts_of_above_crossover {ℓ r : ℝ} (hℓ : 0 < ℓ) (hr : 0 < r)
    (habove : firstShellCrossoverRadius ℓ < r) :
    slowPairAttracts ℓ r := by
  unfold slowPairAttracts
  have hlt := (phase_lt_root1_iff_crossover (ℓ := ℓ) (r := r) hℓ hr).mpr habove
  have hpos : 0 < ℓ / (2 * r) := div_pos hℓ (mul_pos (by norm_num) hr)
  exact gammaSEqual_pos_left_of_first_node ⟨hpos, hlt⟩

theorem slowPairRepels_of_inFirstRepulsiveShell {ℓ r : ℝ} (hshell : inFirstRepulsiveShell ℓ r) :
    slowPairRepels ℓ r := by
  unfold slowPairRepels
  unfold inFirstRepulsiveShell at hshell
  rcases hshell with ⟨hlo, hhi⟩
  exact gammaSEqual_neg_right_of_first_node ⟨hlo, hhi⟩

theorem slowPairAttracts_of_below_first_node {ℓ r : ℝ}
    (hx : ℓ / (2 * r) ∈ Ioo (0 : ℝ) resonanceRoot1) :
    slowPairAttracts ℓ r :=
  gammaSEqual_pos_left_of_first_node hx


theorem exists_crossover_radius {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ r : ℝ, 0 < r ∧ equalScalePhase ℓ r = resonanceRoot1 := by
  refine ⟨firstShellCrossoverRadius ℓ, ?_, ?_⟩
  · unfold firstShellCrossoverRadius
    have hx : (0 : ℝ) < resonanceRoot1 :=
      lt_trans (by norm_num) firstNode_num_window.1
    exact div_pos hℓ (mul_pos (by norm_num) hx)
  · unfold equalScalePhase firstShellCrossoverRadius
    have hx : resonanceRoot1 ≠ 0 :=
      (lt_trans (by norm_num) firstNode_num_window.1).ne'
    field_simp [hx]

theorem crossover_unique {ℓ : ℝ} (hℓ : 0 < ℓ) {r₁ r₂ : ℝ}
    (h₁ : equalScalePhase ℓ r₁ = resonanceRoot1) (h₂ : equalScalePhase ℓ r₂ = resonanceRoot1) :
    r₁ = r₂ := by
  unfold equalScalePhase at h₁ h₂
  have hxpos : (0 : ℝ) < resonanceRoot1 :=
    lt_trans (by norm_num) firstNode_num_window.1
  have hr₁ : r₁ ≠ 0 := by
    intro h0
    rw [h0] at h₁
    simp at h₁
    linarith [hxpos]
  have hr₂ : r₂ ≠ 0 := by
    intro h0
    rw [h0] at h₂
    simp at h₂
    linarith [hxpos]
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have heq : ℓ / (2 * r₁) = ℓ / (2 * r₂) := h₁.trans h₂.symm
  have hmul₁ : ℓ * (2 * r₂) = ℓ * (2 * r₁) := by
    rw [div_eq_div_iff (mul_ne_zero htwo hr₁) (mul_ne_zero htwo hr₂)] at heq
    exact heq
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  have hr_eq : 2 * r₂ = 2 * r₁ := by
    exact mul_left_cancel₀ hℓne hmul₁
  exact (mul_left_cancel₀ htwo hr_eq).symm

theorem attraction_below_repulsion_above {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    {r : ℝ} (hr : 0 < r) (habove : firstShellCrossoverRadius ℓ < r) :
    gravityLayerTerm κ ℓ r < 0 := by
  exact gravityLayerTerm_neg_of_attractive hκ hr
    (slowPairAttracts_of_above_crossover hℓ hr habove)

theorem repulsion_inside_first_shell {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    {r : ℝ} (hr : 0 < r)
    (hbelow : r < firstShellCrossoverRadius ℓ)
    (houter : ℓ / (2 * π) < r) :
    0 < gravityLayerTerm κ ℓ r := by
  have hshell :=
    (inFirstRepulsiveShell_iff (ℓ := ℓ) (r := r) hℓ hr).mpr ⟨hbelow, houter⟩
  have hrep := slowPairRepels_of_inFirstRepulsiveShell hshell
  exact gravityLayerTerm_pos_of_repulsive hκ hr hrep

theorem sign_change_once_on_shell {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) :
    let rStar := firstShellCrossoverRadius ℓ
    (∀ r : ℝ, 0 < r → rStar < r → gravityLayerTerm κ ℓ r < 0) ∧
      (∀ r : ℝ, 0 < r → ℓ / (2 * π) < r → r < rStar → 0 < gravityLayerTerm κ ℓ r) ∧
      (∃ r : ℝ, 0 < r ∧ equalScalePhase ℓ r = resonanceRoot1) ∧
      (∀ r₁ r₂ : ℝ, equalScalePhase ℓ r₁ = resonanceRoot1 →
        equalScalePhase ℓ r₂ = resonanceRoot1 → r₁ = r₂) := by
  intro rStar
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr habove
    exact attraction_below_repulsion_above hκ hℓ hr habove
  · intro r hr hrπ hbelow
    exact repulsion_inside_first_shell hκ hℓ hr hbelow hrπ
  · obtain ⟨r, hrpos, heq⟩ := exists_crossover_radius hℓ
    exact ⟨r, hrpos, heq⟩
  · intro r₁ r₂ h₁ h₂
    exact crossover_unique hℓ h₁ h₂

end Gravity
end DoubleSpacetime