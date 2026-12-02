module

public import SubdiffusiveProcess.Paper.lem_local_normalizations
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.PaddedVolumeResponseDilation
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryLimitResponseTransport

@[expose] public section

/-! Scaling of the limit volume-response operators on padded cubes. -/

open Filter MeasureTheory Set TopologicalSpace SubdiffusiveProcess
open SubdiffusiveProcess.EllipticRegularity SubdiffusiveProcess.CoarseGrainingVocab
open scoped Topology ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubdiffusiveProcess.Paper

/-- On the infrared event, all operator-norm limits of the actual cutoff volume
responses intertwine under the affine map with the limiting normalization. -/
theorem cutoff_volumeResponseOperator_limit_normalization
    {d : ℕ} [NeZero d]
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (HI : InfraredCharacterization M H)
    (k : ℕ) (z : SpatialCoordinates d) (rho : ℝ) (hrho : 0 < rho)
    (hratio : Tendsto (fun N : ℕ => ahom M (N - k) / ahom M N) atTop (𝓝 rho)) :
    let r : ℝ := (3 : ℝ) ^ (-(k : ℤ))
    let hr : 0 < r := zpow_pos zero_lt_three (-(k : ℤ))
    let h3 : (0 : ℝ) < 3 := by norm_num
    let Q := centeredCube z (r * 3) (mul_pos hr h3)
    let Q₁ := centeredCube (0 : SpatialCoordinates d) 3 h3
    let S := killedResponseSpace (centeredCube_killedPoincare z (mul_pos hr h3))
    let S₁ := killedResponseSpace (centeredCube_killedPoincare (0 : SpatialCoordinates d) h3)
    let P := cubeDilationL2Equiv z 0 hr h3
    ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
      ∀ (G : DomainL2 Q →L[ℝ] DomainL2 Q) (G₁ : DomainL2 Q₁ →L[ℝ] DomainL2 Q₁),
      Tendsto (fun N : ℕ => volumeResponseOperator S
        (cutoffPositiveCoefficient M H omega N z (mul_pos hr h3))) atTop (𝓝 G) →
      Tendsto (fun N : ℕ => volumeResponseOperator S₁
        (cutoffPositiveCoefficient M H (aux_lem_local_normalizations_Theta k z omega)
          N 0 h3)) atTop (𝓝 G₁) →
      ∀ f, P (G f) =
        (r ^ 2 / (rho * Real.exp (aux_lem_local_normalizations_Gc H k omega z -
          (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P))) • G₁ (P f) := by
  intro r hr h3 Q Q₁ S S₁ P
  filter_upwards [aux_lem_local_normalizations_H_Theta M H HI k z] with omega hH
  intro G G₁ hG hG₁
  let c (N : ℕ) := aux_lem_local_normalizations_kap M (N - k) /
    aux_lem_local_normalizations_kap M N * Real.exp (aux_lem_local_normalizations_Gc H k omega z)
  let cLim := rho * Real.exp (aux_lem_local_normalizations_Gc H k omega z -
    (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P)
  have hcLim : 0 < cLim := mul_pos hrho (Real.exp_pos _)
  have hc : Tendsto c atTop (𝓝 cLim) := by
    have hh := hratio.mul (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => Real.exp (aux_lem_local_normalizations_Gc H k omega z -
        (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P)) atTop
      (𝓝 (Real.exp (aux_lem_local_normalizations_Gc H k omega z -
        (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P))))
    apply hh.congr'
    filter_upwards [eventually_ge_atTop k] with N hN
    have hexp : Real.exp ((((N - k : ℕ) : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) *
        Real.exp (aux_lem_local_normalizations_Gc H k omega z) =
        Real.exp (((N : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) *
          Real.exp (aux_lem_local_normalizations_Gc H k omega z -
            (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P) := by
      rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hN]
      congr 1
      ring
    have he : Real.exp ((((N - k : ℕ) : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) /
        Real.exp (((N : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) *
        Real.exp (aux_lem_local_normalizations_Gc H k omega z) =
        Real.exp (aux_lem_local_normalizations_Gc H k omega z -
          (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P) := by
      rw [div_mul_eq_mul_div, div_eq_iff (Real.exp_ne_zero _)]
      simpa only [mul_comm] using hexp
    dsimp only [c, aux_lem_local_normalizations_kap]
    rw [mul_div_mul_comm]
    calc
      _ = (ahom M (N - k) / ahom M N) *
          (Real.exp ((((N - k : ℕ) : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) /
            Real.exp (((N : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) *
            Real.exp (aux_lem_local_normalizations_Gc H k omega z)) := by rw [he]
      _ = _ := by ring
  have hs : Tendsto (fun N => r ^ 2 / c N) atTop (𝓝 (r ^ 2 / cLim)) :=
    tendsto_const_nhds.div hc hcLim.ne'
  apply responseOperator_limit_eq_of_transport P.toContinuousLinearMap hG
    (hG₁.comp (tendsto_sub_atTop_nat k)) hs
  filter_upwards [eventually_ge_atTop k] with N hN f
  have hcN : 0 < c N := mul_pos (div_pos (aux_lem_local_normalizations_kap_pos M _)
    (aux_lem_local_normalizations_kap_pos M _)) (Real.exp_pos _)
  have hq : Measure.QuasiMeasurePreserving (cubeDilation z 0 r)
      (volume.restrict (Q₁ : Set (SpatialCoordinates d)))
      (volume.restrict (Q : Set (SpatialCoordinates d))) := by
    refine ⟨(continuous_cubeDilation z 0 r).measurable, ?_⟩
    change Measure.map (cubeDilation z 0 r) (volume.restrict (Q₁ : Set (SpatialCoordinates d)))
      ≪ volume.restrict (Q : Set (SpatialCoordinates d))
    rw [show Measure.map (cubeDilation z 0 r) (volume.restrict (Q₁ : Set (SpatialCoordinates d))) =
      ENNReal.ofReal |(r ^ d)⁻¹| • volume.restrict (Q : Set (SpatialCoordinates d)) by
      exact map_cubeDilation_restrict_scaled z 0 hr h3]
    exact Measure.smul_absolutelyContinuous
  have hcoef : ∀ᵐ y ∂volume.restrict (Q₁ : Set (SpatialCoordinates d)),
      (cutoffPositiveCoefficient M H omega N z (mul_pos hr h3)).val (cubeDilation z 0 r y) =
        c N * (cutoffPositiveCoefficient M H (aux_lem_local_normalizations_Theta k z omega)
          (N - k) 0 h3).val y := by
    filter_upwards [hq.ae (aux_lem_local_normalizations_cutoff_coeFn M H omega N z
      (mul_pos hr h3)), aux_lem_local_normalizations_cutoff_coeFn M H
      (aux_lem_local_normalizations_Theta k z omega) (N - k) 0 h3] with y hy hy₁
    rw [hy, hy₁]
    exact aux_lem_local_normalizations_coef_identity M H k z omega hH N hN y
  exact volumeResponseOperator_padded_dilation z hr hcN h3 S S₁ rfl rfl _ _ hcoef f

end SubdiffusiveProcess.Paper
