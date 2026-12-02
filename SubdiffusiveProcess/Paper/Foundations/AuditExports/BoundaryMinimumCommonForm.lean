module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryIdentity

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! A common padded form for a countable family of smooth boundary traces. -/

open Filter MeasureTheory Set TopologicalSpace SubdiffusiveProcess Homogenization
open SubdiffusiveProcess.EllipticRegularity SubdiffusiveProcess.Paper
open scoped Topology ContDiff

namespace SubdiffusiveProcess.AuditExports

/-- On one event, all cutoff boundary-energy limits on a fixed triadic cube are
minima for the same actual padded-cube form and energy measure. -/
theorem boundary_minimum_eq_common_form_of_cutoff_convergence
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)] :
    ∃ delta0 : ℝ, 0 < delta0 ∧
    ∀ (M : SubdiffusiveProcess.Model.GMCModel d), M.delta ≤ delta0 →
    ∀ (H : BilateralField d → C(SpatialCoordinates d, ℝ)),
      InfraredCharacterization M H →
    ∀ (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r),
      (∃ j : ℤ, r = (3 : ℝ) ^ j) →
    ∀ (I : Type) [Countable I] (g : I → SpatialCoordinates d → ℝ),
      (∀ i, ContDiff ℝ ∞ (g i)) →
    ∀ (L : I → BilateralField d → ℝ),
      (∀ i, TendstoInMeasure (chaosSampleLaw M).toMeasure
        (fun N omega => sInf (continuousBoundaryEnergies z r hr
          (cutoffPositiveCoefficient M H omega N z hr) (g i))) atTop (L i)) →
    let hr3 : 0 < 3 * r := mul_pos zero_lt_three hr
    let U := centeredCube z (3 * r) hr3
    ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
      ∃ (G : DomainL2 U →L[ℝ] DomainL2 U)
        (E : SubdiffusiveProcess.DirichletForm (volume.restrict (U : Set (SpatialCoordinates d))))
        (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure E.toClosedForm),
        Tendsto (fun N => volumeResponseOperator
          (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd z (3 * r) hr3))
          (cutoffPositiveCoefficient M H omega N z hr3)) atTop (𝓝 G) ∧
        (∀ v, E.energy v = limitFormEnergy G v) ∧
        (∃ C, SubdiffusiveProcess.DirichletForm.IsCoreOn E.toClosedForm
          (U : Set (SpatialCoordinates d)) C) ∧
        ∀ i, L i omega = sInf (aux_thm_prop_boundary_energy_set U E.toClosedForm Gamma
          (centeredCube z r hr : Set (SpatialCoordinates d)) (g i)) := by
  classical
  have dimensionNonzero : NeZero d := ⟨by omega⟩
  obtain ⟨Jc, Pc, Xc, Sob, W, Cp, _, _, _, _, Interp, _, _, _,
    _, _, deltaResponses, _, hdeltaResponses, _, hResponses⟩ := inputs_simultaneous d hd
  obtain ⟨deltaIdentity, hdeltaIdentity, hIdentity⟩ :=
    actual_boundary_identity_all_cubes d hd Jc Pc Xc W Cp Sob Interp
  obtain ⟨deltaMain, hdeltaMain, hMain⟩ := boundary_response_identity_of_infrared d hd
  refine ⟨min deltaMain (min deltaIdentity deltaResponses),
    lt_min hdeltaMain (lt_min hdeltaIdentity hdeltaResponses), ?_⟩
  intro M hM H hH z r hr htri I _ g hg L hL hr3 U
  have hMmain : M.delta ≤ deltaMain := hM.trans (min_le_left _ _)
  have hMid : M.delta ≤ deltaIdentity :=
    hM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMresp : M.delta ≤ deltaResponses :=
    hM.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Rm, Sreg, _, ⟨It⟩⟩ := hResponses M M.shellPrefix.delta_pos hMresp
  let phi : Option I → SpatialCoordinates d → ℝ := fun i =>
    match i with
    | none => fun _ => 0
    | some i => g i
  have hphi : ∀ i, ContDiff ℝ ∞ (phi i) := by
    intro i
    cases i with
    | none => exact contDiff_const
    | some i => exact hg i
  obtain ⟨G, Lactual, _, _, hactual⟩ := hMain M hMmain H hH (Option I)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => htri) phi hphi
  have heq (i : I) : L i =ᵐ[(chaosSampleLaw M).toMeasure] Lactual (some i) := by
    obtain ⟨ns, hns, hsub⟩ := (hL i).exists_seq_tendsto_ae
    filter_upwards [hactual, hsub] with omega homega hsubomega
    obtain ⟨_, _, _, _, _, _, _, _, _, hMinima, _⟩ := homega (some i)
    exact tendsto_nhds_unique hsubomega (hMinima.comp hns.tendsto_atTop)
  have hident := hIdentity M Rm Sreg It H hH hMid z r hr id
  filter_upwards [hactual, ae_all_iff.mpr heq, hident] with omega homega heqomega hidentomega
  obtain ⟨hG, _, E, Gamma, hEnergy, hcore, _, _, _, _, _⟩ := homega none
  refine ⟨G none omega, E, Gamma, hG, hEnergy, hcore, ?_⟩
  intro i
  obtain ⟨_, _, _, _, _, _, _, _, _, hScalar, _⟩ := homega (some i)
  exact (heqomega i).trans
    (hidentomega (G none omega) hG E Gamma hEnergy hcore (g i) (hg i)
      (Lactual (some i) omega) hScalar)

end SubdiffusiveProcess.AuditExports
