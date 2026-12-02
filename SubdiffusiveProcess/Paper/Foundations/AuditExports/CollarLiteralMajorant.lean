module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.CollarCoarseMajorant
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.CollarCoefficientNorm

@[expose] public section

/-! A two-term majorant for selected coarse constants and the microscopic coefficient. -/

open MeasureTheory Set
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace SubdiffusiveProcess.Paper

/-- The selected coarse constants and the literal spatial coefficient norm have a common
measurable majorant with moments and pathwise bounds inherited from `B`. -/
theorem finite_selection_collar_majorant
    {d : ℕ} [MeasurableSpace C(SpatialCoordinates d, ℝ)]
    [BorelSpace C(SpatialCoordinates d, ℝ)]
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (hH : Measurable H)
    (N : ℕ → ℕ) (env : ℕ → Ω → BilateralField d)
    (henv : ∀ n, Measurable (env n))
    (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r) (kappa : ℝ)
    (c : ι → ℕ → Ω → ℝ) (F : Finset ι) (B Mhi : ℕ → Ω → ℝ)
    (G : Set Ω) (hG : P Gᶜ = 0)
    (hc : ∀ i ∈ F, ∀ n, Measurable (c i n))
    (hB : ∀ n ω, 1 ≤ B n ω)
    (hdom : ∀ ω ∈ G, ∀ n i, i ∈ F → c i n ω ≤ B n ω)
    (hbdd : ∀ ω ∈ G, BddAbove (Set.range (fun n => B n ω)))
    (orders : Finset ℝ)
    (hmom : ∀ p ∈ orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (B n) (ENNReal.ofReal p) P ∧
        eLpNorm (B n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C)
    (henvelope : ∀ ω ∈ G, ∀ n, ∀ x ∈ closure
      (centeredCube z r hr : Set (SpatialCoordinates d)),
      cutoffCoefficient M H (env n ω) (N n) x ≤ Mhi n ω)
    (hMK : ∀ ω ∈ G, ∀ n, Mhi n ω ≤ B n ω * (3 : ℝ) ^ (kappa * (N n : ℝ))) :
    ∃ Kcoarse : ℕ → Ω → ℝ,
      let A : ℕ → Ω → ℝ := fun n ω =>
        (SubdiffusiveProcess.RawLp.eLpNorm (cutoffCoefficient M H (env n ω) (N n)) ⊤
          (volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d)))).toReal
      let Ktotal : ℕ → Ω → ℝ := fun n ω =>
        Kcoarse n ω + (3 : ℝ) ^ (-(kappa * (N n : ℝ))) * A n ω
      (∀ n, Measurable (Kcoarse n)) ∧
      (∀ n ω, 1 ≤ Kcoarse n ω) ∧
      (∀ ω ∈ G, ∀ n i, i ∈ F → c i n ω ≤ Kcoarse n ω) ∧
      (∀ ω ∈ G, ∀ n, Kcoarse n ω ≤ (1 + (F.card : ℝ)) * B n ω) ∧
      (∀ n, Measurable (Ktotal n)) ∧
      (∀ n ω, 1 ≤ Ktotal n ω) ∧
      (∀ ω ∈ G, ∀ n i, i ∈ F → c i n ω ≤ Ktotal n ω) ∧
      (∀ ω ∈ G, ∀ n, ∀ x ∈ closure
        (centeredCube z r hr : Set (SpatialCoordinates d)),
        cutoffCoefficient M H (env n ω) (N n) x ≤ A n ω) ∧
      (∀ ω ∈ G, ∀ n, A n ω ≤ Ktotal n ω * (3 : ℝ) ^ (kappa * (N n : ℝ))) ∧
      (∀ ω ∈ G, ∀ n, Ktotal n ω ≤ (2 + (F.card : ℝ)) * B n ω) ∧
      (∀ ω ∈ G, BddAbove (Set.range (fun n => Ktotal n ω))) ∧
      (∀ p ∈ orders, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        MemLp (B n) (ENNReal.ofReal p) P ∧
        eLpNorm (B n) (ENNReal.ofReal p) P ≤ ENNReal.ofReal C ∧
        MemLp (Ktotal n) (ENNReal.ofReal p) P ∧
        eLpNorm (Ktotal n) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal ((2 + (F.card : ℝ)) * C)) := by
  classical
  obtain ⟨K, hKm, hKone, hKd, hKu, -, -⟩ :=
    finite_selection_coarse_majorant P c F B G hG hc hB hdom hbdd orders hmom
  let A : ℕ → Ω → ℝ := fun n ω =>
    (SubdiffusiveProcess.RawLp.eLpNorm (cutoffCoefficient M H (env n ω) (N n)) ⊤
      (volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d)))).toReal
  let T : ℕ → Ω → ℝ := fun n ω =>
    K n ω + (3 : ℝ) ^ (-(kappa * (N n : ℝ))) * A n ω
  have hA : ∀ n ω, 0 ≤ A n ω := fun _ _ => ENNReal.toReal_nonneg
  have hTm : ∀ n, Measurable (T n) := by
    intro n
    exact (hKm n).add (measurable_const.mul
      ((measurable_cutoffCoefficient_literal_sup_norm M H hH (N n) z hr).comp (henv n)))
  have hTge : ∀ n ω, K n ω ≤ T n ω := by
    intro n ω
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hA n ω))
  have hTupper : ∀ ω ∈ G, ∀ n, T n ω ≤ (2 + (F.card : ℝ)) * B n ω := by
    intro ω hω n
    have hz : z ∈ closure (centeredCube z r hr : Set (SpatialCoordinates d)) := by
      apply subset_closure
      change z ∈ Metric.ball z (r / 2)
      exact Metric.mem_ball_self (by positivity)
    have hhi : 0 ≤ Mhi n ω :=
      (cutoffCoefficient_pos M H (env n ω) (N n) z).le.trans (henvelope ω hω n z hz)
    have hdamp := damped_cutoff_literal_norm_le_of_envelope M H (env n ω) (N n) z hr
      kappa (Mhi n ω) hhi (henvelope ω hω n)
    change (3 : ℝ) ^ (-(kappa * (N n : ℝ))) * A n ω ≤ _ at hdamp
    have hpow : (3 : ℝ) ^ (-(kappa * (N n : ℝ))) *
        (3 : ℝ) ^ (kappa * (N n : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero]
    have hd : (3 : ℝ) ^ (-(kappa * (N n : ℝ))) * A n ω ≤ B n ω := by
      calc
        _ ≤ (3 : ℝ) ^ (-(kappa * (N n : ℝ))) * Mhi n ω := hdamp
        _ ≤ (3 : ℝ) ^ (-(kappa * (N n : ℝ))) *
              (B n ω * (3 : ℝ) ^ (kappa * (N n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hMK ω hω n) (by positivity)
        _ = B n ω := by
          calc
            _ = ((3 : ℝ) ^ (-(kappa * (N n : ℝ))) *
                (3 : ℝ) ^ (kappa * (N n : ℝ))) * B n ω := by ring
            _ = B n ω := by rw [hpow, one_mul]
    dsimp [T]
    nlinarith [hKu ω hω n]
  refine ⟨K, hKm, hKone, hKd, hKu, hTm, ?_, ?_, ?_, ?_, hTupper, ?_, ?_⟩
  · intro n ω
    exact (hKone n ω).trans (hTge n ω)
  · intro ω hω n i hi
    exact (hKd ω hω n i hi).trans (hTge n ω)
  · intro ω _ n
    exact cutoffCoefficient_le_literal_sup_norm M H (env n ω) (N n) z hr
  · intro ω _ n
    exact collarCoefficient_le_scaled_majorant (N n) kappa (K n ω) (A n ω)
      (zero_le_one.trans (hKone n ω))
  · intro ω hω
    obtain ⟨b, hb⟩ := hbdd ω hω
    refine ⟨(2 + (F.card : ℝ)) * b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hTupper ω hω n).trans
      (mul_le_mul_of_nonneg_left (hb ⟨n, rfl⟩) (by positivity))
  · intro p hp
    obtain ⟨C, hC, hCb⟩ := hmom p hp
    refine ⟨C, hC, fun n => ?_⟩
    have hGae : ∀ᵐ ω ∂P, ω ∈ G :=
      (measure_eq_zero_iff_ae_notMem.1 hG).mono (fun ω h => not_not.1 h)
    have hae : ∀ᵐ ω ∂P, ‖T n ω‖ ≤ (2 + (F.card : ℝ)) * B n ω := by
      filter_upwards [hGae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg ((zero_le_one.trans (hKone n ω)).trans (hTge n ω))]
      exact hTupper ω hω n
    have hm : AEStronglyMeasurable (T n) P := (hTm n).aestronglyMeasurable
    refine ⟨(hCb n).1, (hCb n).2,
      ((hCb n).1.const_mul (2 + (F.card : ℝ))).mono' hm hae, ?_⟩
    calc eLpNorm (T n) (ENNReal.ofReal p) P
        ≤ eLpNorm (fun ω => (2 + (F.card : ℝ)) * B n ω) (ENNReal.ofReal p) P :=
          eLpNorm_mono_ae_real hm hae
      _ = ENNReal.ofReal (2 + (F.card : ℝ)) * eLpNorm (B n) (ENNReal.ofReal p) P := by
          change eLpNorm ((2 + (F.card : ℝ)) • B n) (ENNReal.ofReal p) P = _
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity)]
      _ ≤ ENNReal.ofReal (2 + (F.card : ℝ)) * ENNReal.ofReal C :=
          mul_le_mul_of_nonneg_left (hCb n).2 bot_le
      _ = ENNReal.ofReal ((2 + (F.card : ℝ)) * C) :=
          (ENNReal.ofReal_mul (by positivity)).symm

end SubdiffusiveProcess.Paper
