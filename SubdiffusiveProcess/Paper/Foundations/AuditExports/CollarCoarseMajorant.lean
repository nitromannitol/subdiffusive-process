module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Tactic

@[expose] public section

/-! A finite measurable selection dominated by a coarse random majorant. -/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section
namespace SubdiffusiveProcess.Paper

/-- A finite family of selected constants has a positive measurable majorant whose
pathwise and uniform moment bounds are inherited from an existing common majorant. -/
theorem finite_selection_coarse_majorant
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : ι → ℕ → Ω → ℝ) (F : Finset ι) (B : ℕ → Ω → ℝ)
    (G : Set Ω) (hG : P Gᶜ = 0)
    (hc : ∀ i ∈ F, ∀ n, Measurable (c i n))
    (hB : ∀ n ω, 1 ≤ B n ω)
    (hdom : ∀ ω ∈ G, ∀ n i, i ∈ F → c i n ω ≤ B n ω)
    (hbdd : ∀ ω ∈ G, BddAbove (Set.range (fun n => B n ω)))
    (orders : Finset ℝ)
    (hmom : ∀ p ∈ orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (B n) (ENNReal.ofReal p) P ∧
        eLpNorm (B n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C) :
    ∃ K : ℕ → Ω → ℝ,
      (∀ n, Measurable (K n)) ∧
      (∀ n ω, 1 ≤ K n ω) ∧
      (∀ ω ∈ G, ∀ n i, i ∈ F → c i n ω ≤ K n ω) ∧
      (∀ ω ∈ G, ∀ n, K n ω ≤ (1 + (F.card : ℝ)) * B n ω) ∧
      (∀ ω ∈ G, BddAbove (Set.range (fun n => K n ω))) ∧
      (∀ p ∈ orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        MemLp (K n) (ENNReal.ofReal p) P ∧
          eLpNorm (K n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C) := by
  classical
  let K : ℕ → Ω → ℝ := fun n ω => 1 + ∑ i ∈ F, max 0 (c i n ω)
  have hKmeas : ∀ n, Measurable (K n) := by
    intro n
    exact measurable_const.add (Finset.measurable_sum F (fun i hi =>
      measurable_const.max (hc i hi n)))
  have hKone : ∀ n ω, 1 ≤ K n ω := by
    intro n ω
    have hs : 0 ≤ ∑ i ∈ F, max 0 (c i n ω) :=
      Finset.sum_nonneg (fun i _ => le_max_left _ _)
    dsimp [K]
    linarith
  have hKdom : ∀ ω ∈ G, ∀ n i, i ∈ F → c i n ω ≤ K n ω := by
    intro ω _ n i hi
    have hs : max 0 (c i n ω) ≤ ∑ j ∈ F, max 0 (c j n ω) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (c j n ω)) hi
    have hm := le_max_right (0 : ℝ) (c i n ω)
    dsimp [K]
    linarith
  have hKupper : ∀ ω ∈ G, ∀ n, K n ω ≤ (1 + (F.card : ℝ)) * B n ω := by
    intro ω hω n
    have hs : (∑ i ∈ F, max 0 (c i n ω)) ≤ ∑ _i ∈ F, B n ω :=
      Finset.sum_le_sum (fun i hi => max_le (by linarith [hB n ω]) (hdom ω hω n i hi))
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    dsimp [K]
    nlinarith [hB n ω]
  refine ⟨K, hKmeas, hKone, hKdom, hKupper, ?_, ?_⟩
  · intro ω hω
    obtain ⟨M, hM⟩ := hbdd ω hω
    refine ⟨(1 + (F.card : ℝ)) * M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hKupper ω hω n).trans
      (mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (by positivity))
  · intro p hp
    obtain ⟨C, hC, hCbound⟩ := hmom p hp
    refine ⟨(1 + (F.card : ℝ)) * C, by positivity, fun n => ?_⟩
    have hGae : ∀ᵐ ω ∂P, ω ∈ G :=
      (measure_eq_zero_iff_ae_notMem.1 hG).mono (fun ω h => not_not.1 h)
    have hae : ∀ᵐ ω ∂P, ‖K n ω‖ ≤ (1 + (F.card : ℝ)) * B n ω := by
      filter_upwards [hGae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (hKone n ω))]
      exact hKupper ω hω n
    have hmeas : AEStronglyMeasurable (K n) P := (hKmeas n).aestronglyMeasurable
    refine ⟨((hCbound n).1.const_mul (1 + (F.card : ℝ))).mono' hmeas hae, ?_⟩
    calc eLpNorm (K n) (ENNReal.ofReal p) P
        ≤ eLpNorm (fun ω => (1 + (F.card : ℝ)) * B n ω) (ENNReal.ofReal p) P :=
          eLpNorm_mono_ae_real hmeas hae
      _ = ENNReal.ofReal (1 + (F.card : ℝ)) * eLpNorm (B n) (ENNReal.ofReal p) P := by
          change eLpNorm ((1 + (F.card : ℝ)) • B n) (ENNReal.ofReal p) P = _
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
      _ ≤ ENNReal.ofReal (1 + (F.card : ℝ)) * ENNReal.ofReal C :=
          mul_le_mul_of_nonneg_left (hCbound n).2 bot_le
      _ = ENNReal.ofReal ((1 + (F.card : ℝ)) * C) :=
          (ENNReal.ofReal_mul (by positivity)).symm

end SubdiffusiveProcess.Paper
