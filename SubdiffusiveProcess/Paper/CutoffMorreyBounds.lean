module

public import SubdiffusiveProcess.Paper.prop_growth
public import SubdiffusiveProcess.Paper.inputs_simultaneous
public import SubdiffusiveProcess.Probability.InfraredCharacterizationExistence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Morrey and Hölder bounds with a common moment bound at every cutoff. -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology Metric
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal NNReal BigOperators ContDiff Pointwise

namespace SubdiffusiveProcess.Paper

/-- Proposition `mfd:prop-growth` for the original field law. One sequence of random constants
bounds the Morrey energy and the Hölder norm for all source and boundary data. -/
theorem cutoff_morrey_and_holder_bounds
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (t alpha : ℝ) (k : ℕ) (ps : Fin k → ℝ)
    (htlow : (d : ℝ) - 1 < t) (hthi : t < d)
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hps : ∀ i, 1 ≤ ps i) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ (M : SubdiffusiveProcess.Model.GMCModel d), M.delta ≤ delta0 →
      ∃ H : BilateralField d → C(SpatialCoordinates d, ℝ), InfraredCharacterization M H ∧
      ∀ (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r), r ≤ 1 →
      ∃ (K : ℕ → BilateralField d → ℝ) (Cbound : Fin k → ℝ),
        (∀ i N, MemLp (K N) (ENNReal.ofReal (ps i)) (chaosSampleLaw M).toMeasure) ∧
        (∀ i N, eLpNorm (K N) (ENNReal.ofReal (ps i)) (chaosSampleLaw M).toMeasure ≤
          ENNReal.ofReal (Cbound i)) ∧
        (∀ᵐ om ∂(chaosSampleLaw M).toMeasure, ∀ N, 1 ≤ K N om) ∧
        ∀ᵐ om ∂(chaosSampleLaw M).toMeasure,
        ∀ (N : ℕ) (F : SpatialCoordinates d → ℝ) (Kf : ℝ),
          0 ≤ Kf →
          AEMeasurable F
            (volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d))) →
          (∀ᵐ x ∂(volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d))),
            |F x| ≤ Kf) →
        ∀ (phi : SpatialCoordinates d → ℝ) (Cphi : ℝ),
          ContDiff ℝ 2 phi →
          c2Norm (closedCube z r hr : Set (SpatialCoordinates d)) phi ≤ Cphi →
        ∀ (b u : weakSobolevGraph (centeredCube z r hr)),
          ((b : SobolevData (centeredCube z r hr)).1 : SpatialCoordinates d → ℝ)
              =ᵐ[volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d))] phi →
          SolvesDirichlet (cutoffPositiveCoefficient M H om N z hr) F b u →
          (∀ (x : SpatialCoordinates d) (rad : ℝ), x ∈ centeredCube z r hr →
            0 < rad → rad ≤ 1 →
            localGradientEnergy (cutoffPositiveCoefficient M H om N z hr)
                (s := Metric.ball x rad ∩ (centeredCube z r hr : Set (SpatialCoordinates d)))
                (isOpen_ball.measurableSet.inter
                  (centeredCube z r hr).isOpen.measurableSet)
                (sobolevGradient (u : SobolevData (centeredCube z r hr))) ≤
              K N om * (Kf + Cphi) ^ 2 * rad ^ t) ∧
          (∃ U : SpatialCoordinates d → ℝ, Continuous U ∧
            ((u : SobolevData (centeredCube z r hr)).1 : SpatialCoordinates d → ℝ)
              =ᵐ[volume.restrict (centeredCube z r hr : Set (SpatialCoordinates d))] U ∧
            IsHolderOn alpha (closedCube z r hr : Set (SpatialCoordinates d)) U ∧
            cAlphaNorm alpha (closedCube z r hr : Set (SpatialCoordinates d)) U ≤
              K N om * (Kf + Cphi)) := by
  classical
  let E : in_J d := Classical.choice (inputs_J_witness d hd)
  let Pc : in_poincare d hd E := Classical.choice (inputs_poincare_witness d hd E)
  let Xc : in_extension d hd E := Classical.choice (inputs_extension_witness d hd E)
  let Sf : SobolevFoundationalInput d hd := Classical.choice (inputs_Sf_witness d hd)
  let W : SmallPerturbationInput d := Classical.choice (inputs_W_witness d)
  let Cp : CampanatoInput d := Classical.choice (inputs_Cp_witness d)
  obtain ⟨dGrowth, hdGrowth, hGrowth⟩ :=
    prop_growth d hd E Pc Xc W Cp Sf t alpha k ps htlow hthi ha0 ha1 hps
  obtain ⟨_, dResp, _, hdResp, hresp⟩ := inputs_responses_witness d hd 1 le_rfl
  refine ⟨min dGrowth dResp, lt_min hdGrowth hdResp, ?_⟩
  intro M hM
  obtain ⟨Rm, _, _⟩ := hresp M (hM.trans (min_le_right _ _))
  obtain ⟨H, hH⟩ := exists_infraredCharacterization hd M
  refine ⟨H, hH, ?_⟩
  exact hGrowth M Rm (inputs_regularity_witness d M) (inputs_iteration_witness d hd M E)
    H hH (hM.trans (min_le_left _ _))

end SubdiffusiveProcess.Paper

