module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.HolderBoundaryIdentity
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.LocalNormalizationRatios
public import SubdiffusiveProcess.Paper.in_deterministic

@[expose] public section

/-! Rescaling the attained Hölder boundary minima on the two limit forms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess Homogenization SubdiffusiveProcess.CoarseGrainingVocab
open SubdiffusiveProcess.CoarseGrainingVocab.Section9SupportInput
open SubdiffusiveProcess.EllipticRegularity SubdiffusiveProcess.CoarseGrainingVocab
open scoped ENNReal NNReal Topology ContDiff BigOperators

noncomputable section

namespace SubdiffusiveProcess.Paper

/-- The original positive coefficient ratio scales the attained minima of all
Hölder traces on the same two actual padded forms. -/
theorem holder_boundary_minima_scale
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (beta alpha : ℝ) (hb : 1 / 2 < beta) (hba : beta < alpha) (ha : alpha < 1) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
    ∀ (M : SubdiffusiveProcess.Model.GMCModel d), M.delta ≤ min 1 delta0 →
    ∀ (H : BilateralField d → C(SpatialCoordinates d, ℝ)),
      InfraredCharacterization M H →
    ∃ rho : ℕ → ℝ,
      (∀ k : ℕ, 0 < rho k ∧
        Tendsto (fun N : ℕ => ahom M (N - k) / ahom M N) atTop (𝓝 (rho k))) ∧
    ∀ (k : ℕ) (z : SpatialCoordinates d),
    let r : ℝ := (3 : ℝ) ^ (-(k : ℤ))
    let hr : 0 < r := zpow_pos zero_lt_three (-(k : ℤ))
    let T : C(SpatialCoordinates d, SpatialCoordinates d) :=
      ⟨cubeDilation z 0 r, continuous_cubeDilation z 0 r⟩
    let Theta (omega : BilateralField d) : BilateralField d :=
      fun j : ℤ => (omega (j - (k : ℤ))).comp T
    let Gc (omega : BilateralField d) : C(SpatialCoordinates d, ℝ) :=
      H omega + ∑ j ∈ Finset.range k, omega (-(j : ℤ))
    let hr3 : 0 < 3 * r := mul_pos zero_lt_three hr
    let h13 : 0 < 3 * (1 : ℝ) := mul_pos zero_lt_three zero_lt_one
    let U := centeredCube z (3 * r) hr3
    let V := centeredCube (0 : SpatialCoordinates d) (3 * (1 : ℝ)) h13
    MeasurePreserving Theta (chaosSampleLaw M).toMeasure (chaosSampleLaw M).toMeasure ∧
    ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
      ∃ (G : DomainL2 U →L[ℝ] DomainL2 U)
        (E : SubdiffusiveProcess.DirichletForm (volume.restrict (U : Set (SpatialCoordinates d))))
        (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure E.toClosedForm)
        (G' : DomainL2 V →L[ℝ] DomainL2 V)
        (E' : SubdiffusiveProcess.DirichletForm (volume.restrict (V : Set (SpatialCoordinates d))))
        (Gamma' : SubdiffusiveProcess.DirichletForm.EnergyMeasure E'.toClosedForm),
        Tendsto (fun N => volumeResponseOperator
          (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd z (3 * r) hr3))
          (cutoffPositiveCoefficient M H omega N z hr3)) atTop (𝓝 G) ∧
        (∀ v, E.energy v = limitFormEnergy G v) ∧
        Tendsto (fun N => volumeResponseOperator
          (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd 0 (3 * (1 : ℝ)) h13))
          (cutoffPositiveCoefficient M H (Theta omega) N 0 h13)) atTop (𝓝 G') ∧
        (∀ v, E'.energy v = limitFormEnergy G' v) ∧
        (∃ C, SubdiffusiveProcess.DirichletForm.IsCoreOn E.toClosedForm
          (U : Set (SpatialCoordinates d)) C) ∧
        (∃ C, SubdiffusiveProcess.DirichletForm.IsCoreOn E'.toClosedForm
          (V : Set (SpatialCoordinates d)) C) ∧
        ∀ b : SpatialCoordinates d → ℝ,
          IsHolderOn alpha (frontier (centeredCube z r hr : Set (SpatialCoordinates d))) b →
          ∃ L L' : ℝ,
            IsLeast (aux_thm_prop_boundary_energy_set U E.toClosedForm Gamma
              (centeredCube z r hr : Set (SpatialCoordinates d)) b) L ∧
            IsLeast (aux_thm_prop_boundary_energy_set V E'.toClosedForm Gamma'
              (centeredCube (0 : SpatialCoordinates d) 1 zero_lt_one : Set (SpatialCoordinates d))
              (b ∘ T)) L' ∧
            L = (3 : ℝ) ^ (-((d : ℝ) - 2) * (k : ℝ)) * rho k *
              Real.exp (Gc omega z - (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P) * L' := by
  have hbeta1 : beta < 1 := hba.trans ha
  have hbeta0 : 0 ≤ beta := by linarith only [hb]
  have halpha0 : 0 ≤ alpha := hbeta0.trans hba.le
  obtain ⟨Jc, Pc, Xc, Sob, W, Cp, D, hES, Step, _, Interp, _, _, _,
    _, EM, deltaResponses, _, hdeltaResponses, _, hResponses⟩ := inputs_simultaneous d hd
  obtain ⟨deltaNorm, hdeltaNorm, hnorm⟩ :=
    lem_local_normalizations d hd Jc Pc Xc Sob W Cp D hES Step Interp EM beta hb hbeta1
  obtain ⟨deltaForm, hdeltaForm, hform⟩ :=
    holder_boundary_minimum_eq_seminorm_of_cutoff_convergence d hd beta alpha hb hba ha
  refine ⟨min deltaForm (min deltaNorm deltaResponses),
    lt_min hdeltaForm (lt_min hdeltaNorm hdeltaResponses), ?_⟩
  intro M hM H hH
  have hM' : M.delta ≤ min deltaForm (min deltaNorm deltaResponses) :=
    hM.trans (min_le_right _ _)
  have hMForm : M.delta ≤ deltaForm := hM'.trans (min_le_left _ _)
  have hMnorm : M.delta ≤ min deltaNorm deltaResponses := hM'.trans (min_le_right _ _)
  obtain ⟨Rm, Sreg, _, ⟨It⟩⟩ :=
    hResponses M M.shellPrefix.delta_pos (hMnorm.trans (min_le_right _ _))
  obtain ⟨e, RL, hratios, hconv, hbound, _, hMP, _, hscale⟩ :=
    hnorm M Rm Sreg It H hH (le_min (hM.trans (min_le_left _ _))
      (hMnorm.trans (min_le_left _ _)))
  let tau := SubdiffusiveProcess.Model.tauSq M.P
  let rho (k : ℕ) := Real.exp ((k : ℝ) * tau) * e k
  refine ⟨rho, homogenized_coefficient_ratio_limit_of_normalized M e hratios, ?_⟩
  intro k z r hr T Theta Gc hr3 h13 U V
  have htri : ∃ j : ℤ, r = (3 : ℝ) ^ j := ⟨-(k : ℤ), rfl⟩
  have htri' : ∃ j : ℤ, (1 : ℝ) = (3 : ℝ) ^ j := ⟨0, by simp⟩
  have hs := hform M hMForm H hH z r hr htri (RL z r hr) (hbound z r hr htri)
    (fun g hg => hconv z r hr g htri (aux_lem_local_normalizations_smooth_class beta hbeta1.le z r g hg))
  have ht := hform M hMForm H hH 0 1 zero_lt_one htri' (RL 0 1 zero_lt_one)
    (hbound 0 1 zero_lt_one htri')
    (fun g hg => hconv 0 1 zero_lt_one g htri'
      (aux_lem_local_normalizations_smooth_class beta hbeta1.le 0 1 g hg))
  refine ⟨hMP k z, ?_⟩
  filter_upwards [hs, (hMP k z).quasiMeasurePreserving.ae ht, hscale k z]
    with omega hSource hTarget hScale
  obtain ⟨G, E, Gamma, hG, hE, hCore, hmin⟩ := hSource
  obtain ⟨G', E', Gamma', hG', hE', hCore', hmin'⟩ := hTarget
  refine ⟨G, E, Gamma, G', E', Gamma', hG, hE, hG', hE', hCore, hCore', ?_⟩
  intro b hHolder
  have hbRes : IsHolderOn alpha
      (frontier (centeredCube (0 : SpatialCoordinates d) 1 zero_lt_one : Set (SpatialCoordinates d)))
      (b ∘ T) := by
    change IsHolderOn alpha _ (fun x => b (cubeDilation z 0 r x))
    rw [← aux_in_deterministic_rescaledDatum_eq]
    exact aux_prop_gluing_isHolderOn_rescale z r hr alpha halpha0 b hHolder
  have hclass := aux_prop_gluing_cellBoundaryClass z r hr beta alpha hbeta0 hba.le b hHolder
  refine ⟨(RL z r hr omega b) ^ 2, (RL 0 1 zero_lt_one (Theta omega) (b ∘ T)) ^ 2,
    hmin b hHolder, hmin' (b ∘ T) hbRes, ?_⟩
  rw [hScale.2 b hclass]
  dsimp only [rho, tau]
  rw [Real.exp_sub]
  field_simp
  ring

end SubdiffusiveProcess.Paper
