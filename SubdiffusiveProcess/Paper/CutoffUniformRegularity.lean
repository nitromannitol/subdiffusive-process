module

public import SubdiffusiveProcess.Paper.lem_as_regularity
public import SubdiffusiveProcess.Paper.inputs_simultaneous
public import SubdiffusiveProcess.Probability.InfraredCharacterizationExistence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Uniform cutoff regularity on the original field law. -/

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology Metric
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal NNReal BigOperators ContDiff Pointwise

namespace SubdiffusiveProcess.Paper

/-- The almost-sure Dirichlet and Neumann estimates of Lemma `mfd:lem-as-regularity`,
on the same original-field event and with one bound for every cutoff and datum. -/
theorem regularity_uniform_in_cutoff
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)]
    [BorelSpace C(SpatialCoordinates d, ℝ)]
    (alpha alpha0 t t0 : ℝ)
    (hal : 0 < alpha)
    (hal0 : alpha < alpha0)
    (hal1 : alpha0 < 1)
    (ht1 : (d : ℝ) - 1 < t)
    (ht0 : t < t0)
    (ht2 : t0 < (d : ℝ)) :
  ∃ delta0 : ℝ, 0 < delta0 ∧
    ∀ (M : SubdiffusiveProcess.Model.GMCModel d), M.delta ≤ min 1 delta0 →
      ∃ H : BilateralField d → C(SpatialCoordinates d, ℝ), InfraredCharacterization M H ∧
      ∀ (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r),
        let Q := centeredCube z r hr;
        let closedQ := closedCube z r hr;
        ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure, ∃ K : ℝ, 0 < K ∧
          ∀ N : ℕ,
            let a := cutoffPositiveCoefficient M H omega N z hr;
            ((∀ (F : SpatialCoordinates d → ℝ) (Kf : ℝ),
                0 ≤ Kf →
                AEMeasurable F
                  (volume.restrict (Q : Set (SpatialCoordinates d))) →
                (∀ᵐ x ∂(volume.restrict (Q : Set (SpatialCoordinates d))),
                  |F x| ≤ Kf) →
                ∀ (phi : SpatialCoordinates d → ℝ) (Cphi : ℝ),
                  ContDiff ℝ 2 phi →
                  c2Norm (closedQ : Set (SpatialCoordinates d)) phi ≤ Cphi →
                  ∀ (b u : weakSobolevGraph Q),
                    ((b : SobolevData Q).1 : SpatialCoordinates d → ℝ) =ᵐ[
                      volume.restrict (Q : Set (SpatialCoordinates d))] phi →
                    SolvesDirichlet a F b u →
                    (∀ (x : SpatialCoordinates d) (rad : ℝ),
                      x ∈ Q → 0 < rad → rad ≤ 1 →
                      localGradientEnergy a
                        (s := Metric.ball x rad ∩ (Q : Set (SpatialCoordinates d)))
                        (isOpen_ball.measurableSet.inter Q.isOpen.measurableSet)
                        (sobolevGradient (u : SobolevData Q)) ≤
                        K * (Kf + Cphi) ^ 2 * rad ^ t) ∧
                  (∃ U : SpatialCoordinates d → ℝ, Continuous U ∧
                    ((u : SobolevData Q).1 : SpatialCoordinates d → ℝ) =ᵐ[
                      volume.restrict (Q : Set (SpatialCoordinates d))] U ∧
                    IsHolderOn alpha (closedQ : Set (SpatialCoordinates d)) U ∧
                    cAlphaNorm alpha (closedQ : Set (SpatialCoordinates d)) U ≤
                      K * (Kf + Cphi))) ∧
            (∀ (F : SpatialCoordinates d → ℝ) (Kf : ℝ),
                0 ≤ Kf →
                AEMeasurable F
                  (volume.restrict (Q : Set (SpatialCoordinates d))) →
                (∀ᵐ x ∂(volume.restrict (Q : Set (SpatialCoordinates d))),
                  |F x| ≤ Kf) →
                (∫ x in (Q : Set (SpatialCoordinates d)), F x) = 0 →
                ∀ v : meanZeroSobolevGraph Q,
                  SolvesNeumann a F v →
                  (∃ U : SpatialCoordinates d → ℝ, Continuous U ∧
                    IsHolderOn alpha (closedQ : Set (SpatialCoordinates d)) U ∧
                    ((v : SobolevData Q).1 : SpatialCoordinates d → ℝ) =ᵐ[
                      volume.restrict (Q : Set (SpatialCoordinates d))] U ∧
                    cAlphaNorm alpha (closedQ : Set (SpatialCoordinates d)) U ≤
                      K * Kf) ∧
                  (∀ (x : SpatialCoordinates d) (rad : ℝ),
                    x ∈ Q → 0 < rad → rad ≤ 1 →
                    localGradientEnergy a
                      (s := Metric.ball x rad ∩ (Q : Set (SpatialCoordinates d)))
                      (isOpen_ball.measurableSet.inter Q.isOpen.measurableSet)
                      (sobolevGradient (v : SobolevData Q)) ≤
                      K * Kf ^ 2 * rad ^ t))) := by
  classical
  have hdim : NeZero d := ⟨by omega⟩
  let E : in_J d := Classical.choice (inputs_J_witness d hd)
  let Pc : in_poincare d hd E := Classical.choice (inputs_poincare_witness d hd E)
  let Xc : in_extension d hd E := Classical.choice (inputs_extension_witness d hd E)
  let W : SmallPerturbationInput d := Classical.choice (inputs_W_witness d)
  let Cp : CampanatoInput d := Classical.choice (inputs_Cp_witness d)
  let Sf : SobolevFoundationalInput d hd := Classical.choice (inputs_Sf_witness d hd)
  obtain ⟨dReg, hdReg, hreg⟩ := lem_as_regularity d hd E Pc Xc W
    (inputs_deterministic_witness d hd) Cp Sf (inputs_step_witness d hd)
    (inputs_baseline_witness d hd) (inputs_Interp_witness d hd)
    alpha alpha0 t t0 hal hal0 hal1 ht1 ht0 ht2
  obtain ⟨_, dResp, _, hdResp, hresp⟩ := inputs_responses_witness d hd 1 le_rfl
  refine ⟨min dReg dResp, lt_min hdReg hdResp, ?_⟩
  intro M hM
  have hMsmall : M.delta ≤ min dReg dResp := hM.trans (min_le_right _ _)
  obtain ⟨Rm, _, _⟩ := hresp M (hMsmall.trans (min_le_right _ _))
  obtain ⟨H, hH⟩ := exists_infraredCharacterization hd M
  refine ⟨H, hH, ?_⟩
  exact hreg M Rm (inputs_regularity_witness d M) (inputs_iteration_witness d hd M E)
    H hH (le_min (hM.trans (min_le_left _ _)) (hMsmall.trans (min_le_left _ _)))

end SubdiffusiveProcess.Paper

