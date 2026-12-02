module

public import SubdiffusiveProcess.Sobolev.HarmonicBoundaryMaximum
public import SubdiffusiveProcess.EllipticRegularity.Bridge
public import SubdiffusiveProcess.VariationalResponses.MeshGeometry
public import SubdiffusiveProcess.Analysis.RawLp
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.S10Extrema

@[expose] public section

/-! The literal spatial coefficient norm in the ultraviolet collar bound. -/

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal

set_option autoImplicit false

namespace SubdiffusiveProcess.Paper

/-- The L∞ norm on the open cube bounds the continuous coefficient on its closure. -/
theorem coefficient_le_eLpNorm_top_on_closure
    {d : ℕ} {Q : Opens (SpatialCoordinates d)}
    (a : SpatialCoordinates d → ℝ) (ha : ContinuousOn a (closure (Q : Set (SpatialCoordinates d))))
    (hm : MemLp a ∞ (volume.restrict (Q : Set (SpatialCoordinates d)))) :
    ∀ x ∈ closure (Q : Set (SpatialCoordinates d)),
      a x ≤ (eLpNorm a ∞ (volume.restrict (Q : Set (SpatialCoordinates d)))).toReal := by
  apply le_on_closure_of_continuousOn_of_ae_le Q.isOpen a ha
  have hn : eLpNormEssSup a (volume.restrict (Q : Set (SpatialCoordinates d))) < ∞ := by
    rw [← eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact hm.eLpNorm_lt_top
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := a)
    (μ := volume.restrict (Q : Set (SpatialCoordinates d)))] with x hx
  have hnorm := ENNReal.toReal_mono hn.ne hx
  exact (le_abs_self (a x)).trans (by simpa [Real.norm_eq_abs] using hnorm)

/-- The microscopic term in the paper's collar majorant supplies the finite coefficient bound. -/
theorem collarCoefficient_le_scaled_majorant (N : ℕ) (kappa K A : ℝ) (hK : 0 ≤ K) :
    A ≤ (K + (3 : ℝ) ^ (-(kappa * (N : ℝ))) * A) * (3 : ℝ) ^ (kappa * (N : ℝ)) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hpow : (3 : ℝ) ^ (-(kappa * (N : ℝ))) * (3 : ℝ) ^ (kappa * (N : ℝ)) = 1 := by
    rw [← Real.rpow_add h3, neg_add_cancel, Real.rpow_zero]
  rw [add_mul]
  calc
    A = ((3 : ℝ) ^ (-(kappa * (N : ℝ))) * (3 : ℝ) ^ (kappa * (N : ℝ))) * A :=
      by rw [hpow, one_mul]
    _ = (3 : ℝ) ^ (-(kappa * (N : ℝ))) * A * (3 : ℝ) ^ (kappa * (N : ℝ)) := by ring
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg h3.le _))


/-- The actual cutoff coefficient is bounded throughout the closed cube by
the paper's spatial essential supremum. -/
theorem cutoffCoefficient_le_literal_sup_norm
    {d : ℕ} (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (omega : BilateralField d)
    (N : ℕ) (z : SpatialCoordinates d) {r : ℝ} (hr : 0 < r) :
    let Q := centeredCube z r hr
    let a := cutoffCoefficient M H omega N
    ∀ x ∈ closure (Q : Set (SpatialCoordinates d)),
      a x ≤ (SubdiffusiveProcess.RawLp.eLpNorm a ⊤
        (volume.restrict (Q : Set (SpatialCoordinates d)))).toReal := by
  intro Q a
  have hc : Continuous a := cutoffCoefficient_continuous M H omega N
  obtain ⟨B, hB⟩ := (isCompact_closure_centeredCube z hr).exists_bound_of_continuousOn
    hc.continuousOn
  have hm : MemLp a ∞ (volume.restrict (Q : Set (SpatialCoordinates d))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    exact hB x (subset_closure hx)
  rw [SubdiffusiveProcess.RawLp.eLpNorm_eq_guarded hm.aestronglyMeasurable]
  exact coefficient_le_eLpNorm_top_on_closure a hc.continuousOn hm


/-- A proven pointwise envelope bounds the literal microscopic term in the
collar majorant. -/
theorem damped_cutoff_literal_norm_le_of_envelope
    {d : ℕ} (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (omega : BilateralField d)
    (N : ℕ) (z : SpatialCoordinates d) {r : ℝ} (hr : 0 < r) (kappa Mhi : ℝ)
    (hMhi : 0 ≤ Mhi)
    (hbound : ∀ x ∈ closure (centeredCube z r hr : Set (SpatialCoordinates d)),
      cutoffCoefficient M H omega N x ≤ Mhi) :
    (3 : ℝ) ^ (-(kappa * (N : ℝ))) *
        (SubdiffusiveProcess.RawLp.eLpNorm (cutoffCoefficient M H omega N) ⊤
          (volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d)))).toReal ≤
      (3 : ℝ) ^ (-(kappa * (N : ℝ))) * Mhi := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (SubdiffusiveProcess.AuditExports.rawSupNorm_toReal_le _ hMhi ?_).1
  filter_upwards [ae_restrict_mem (centeredCube z r hr).isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (cutoffCoefficient_pos M H omega N x)]
  exact hbound x (subset_closure hx)


/-- The literal coefficient norm used by the microscopic collar estimate is measurable. -/
theorem measurable_cutoffCoefficient_literal_sup_norm
    {d : ℕ} [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (hH : Measurable H)
    (N : ℕ) (z : SpatialCoordinates d) {r : ℝ} (hr : 0 < r) :
    Measurable (fun omega =>
      (SubdiffusiveProcess.RawLp.eLpNorm (cutoffCoefficient M H omega N) ⊤
        (volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d)))).toReal) := by
  have hcm := aux_lem_extension_cell_moment_measurable_cutoffCM M H hH N
  have hm : Measurable (fun p : BilateralField d × SpatialCoordinates d =>
      cutoffCoefficient M H p.1 N p.2) :=
    continuous_eval.measurable.comp (hcm.prodMap measurable_id)
  have hsup := SubdiffusiveProcess.AuditExports.measurable_essSup_param
    (volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d))) hm.enorm
  simpa only [SubdiffusiveProcess.RawLp.eLpNorm_top_exponent, eLpNormEssSup] using!
    hsup.ennreal_toReal

end SubdiffusiveProcess.Paper

