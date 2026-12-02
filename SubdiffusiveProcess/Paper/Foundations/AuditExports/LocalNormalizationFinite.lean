module

public import SubdiffusiveProcess.Paper.lem_local_normalizations
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.DirichletResponseDilation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Finite-cutoff normalization of the Dirichlet minimum for any Sobolev datum. -/

open Filter MeasureTheory Set TopologicalSpace SubdiffusiveProcess
open SubdiffusiveProcess.EllipticRegularity
open scoped NNReal

namespace SubdiffusiveProcess.Paper

/-- The finite-cutoff scaling of Lemma `mfd:lem-local-normalizations`.
Each weak Sobolev datum on the cell has a transported datum on the unit cube,
and their Dirichlet minima obey the normalization identity. -/
theorem cutoff_dirichletResponse_normalization
    {d : ℕ} [NeZero d]
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (HI : InfraredCharacterization M H)
    (k : ℕ) (z : SpatialCoordinates d) :
    let r : ℝ := (3 : ℝ) ^ (-(k : ℤ))
    let hr : 0 < r := zpow_pos zero_lt_three (-(k : ℤ))
    let Q := centeredCube z r hr
    let Q₁ := centeredCube (0 : SpatialCoordinates d) 1 one_pos
    let S := killedResponseSpace (centeredCube_killedPoincare z hr)
    let S₁ := killedResponseSpace (centeredCube_killedPoincare (0 : SpatialCoordinates d) one_pos)
    ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
      ∀ (N : ℕ), k ≤ N → ∀ (b : weakSobolevGraph Q),
      ∃ b₁ : weakSobolevGraph Q₁,
        (∀ᵐ y ∂volume.restrict (Q₁ : Set (SpatialCoordinates d)),
          b₁.val.1 y = b.val.1 (aux_lem_local_normalizations_T k z y)) ∧
        dirichletResponse S (cutoffPositiveCoefficient M H omega N z hr) b =
          (3 : ℝ) ^ (-((d : ℝ) - 2) * (k : ℝ)) *
            (aux_lem_local_normalizations_kap M (N - k) / aux_lem_local_normalizations_kap M N) *
            Real.exp (aux_lem_local_normalizations_Gc H k omega z) *
            dirichletResponse S₁
              (cutoffPositiveCoefficient M H (aux_lem_local_normalizations_Theta k z omega)
                (N - k) 0 one_pos) b₁ := by
  intro r hr Q Q₁ S S₁
  filter_upwards [aux_lem_local_normalizations_H_Theta M H HI k z] with omega hH
  intro N hkN b
  obtain ⟨b₁, hb, _⟩ := aux_coercivity_dilation_weak_pullback d z r hr one_pos b
  refine ⟨b₁, hb, ?_⟩
  let a := cutoffPositiveCoefficient M H omega N z hr
  let a₁ := cutoffPositiveCoefficient M H (aux_lem_local_normalizations_Theta k z omega)
    (N - k) 0 one_pos
  let c := aux_lem_local_normalizations_kap M (N - k) / aux_lem_local_normalizations_kap M N *
    Real.exp (aux_lem_local_normalizations_Gc H k omega z)
  have hc : 0 < c := mul_pos (div_pos (aux_lem_local_normalizations_kap_pos M _)
    (aux_lem_local_normalizations_kap_pos M _)) (Real.exp_pos _)
  have hcoef : ∀ᵐ y ∂volume.restrict (Q₁ : Set (SpatialCoordinates d)),
      (scalePositiveCoefficient c hc a₁).val y = a.val (cubeDilation z 0 r y) := by
    have hA := (aux_lem_local_normalizations_ae_iff z hr _).1
      (aux_lem_local_normalizations_cutoff_coeFn M H omega N z hr)
    filter_upwards [hA, aux_lem_local_normalizations_cutoff_coeFn M H
      (aux_lem_local_normalizations_Theta k z omega) (N - k) 0 one_pos,
      scalePositiveCoefficient_coeFn c hc a₁] with y h1 h2 hscale
    rw [hscale, h2, h1]
    exact (aux_lem_local_normalizations_coef_identity M H k z omega hH N hkN y).symm
  change dirichletResponse S a b = _ * _ * _ * dirichletResponse S₁ a₁ b₁
  rw [dirichletResponse_eq_mul_of_dilation z r hr a (scalePositiveCoefficient c hc a₁) hcoef b b₁ hb,
    dirichletResponse_scale_coefficient, aux_lem_local_normalizations_rscale_rpow]
  unfold c
  ring

end SubdiffusiveProcess.Paper
