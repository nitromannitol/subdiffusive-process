module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.LocalNormalizationHolder
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.LocalNormalizationVolumeLimit
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryEnergyDomainTransport

@[expose] public section

/-! Rescaling the admissible boundary energies on the actual limit forms. -/

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open SubdiffusiveProcess.CoarseGrainingVocab
open scoped ENNReal Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubdiffusiveProcess.Paper

/-- For every fixed cell, the actual limit-form boundary energy sets are
related by the exact normalization on one event for all traces. -/
theorem boundary_energy_sets_normalization
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)] :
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
    let h3 : (0 : ℝ) < 3 := by norm_num
    let U := centeredCube z (r * 3) (mul_pos hr h3)
    let V := centeredCube (0 : SpatialCoordinates d) 3 h3
    let T := aux_lem_local_normalizations_T k z
    let Theta := aux_lem_local_normalizations_Theta k z
    let Gc := aux_lem_local_normalizations_Gc H k
    MeasurePreserving Theta (chaosSampleLaw M).toMeasure (chaosSampleLaw M).toMeasure ∧
    ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
      ∃ (G : DomainL2 U →L[ℝ] DomainL2 U)
        (E : SubdiffusiveProcess.DirichletForm (volume.restrict (U : Set (SpatialCoordinates d))))
        (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure E.toClosedForm)
        (G' : DomainL2 V →L[ℝ] DomainL2 V)
        (E' : SubdiffusiveProcess.DirichletForm (volume.restrict (V : Set (SpatialCoordinates d))))
        (Gamma' : SubdiffusiveProcess.DirichletForm.EnergyMeasure E'.toClosedForm),
        Tendsto (fun N => volumeResponseOperator
          (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd z (r * 3) (mul_pos hr h3)))
          (cutoffPositiveCoefficient M H omega N z (mul_pos hr h3))) atTop (𝓝 G) ∧
        (∀ v, E.energy v = limitFormEnergy G v) ∧
        Tendsto (fun N => volumeResponseOperator
          (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd (0 : SpatialCoordinates d) 3 h3))
          (cutoffPositiveCoefficient M H (Theta omega) N 0 h3)) atTop (𝓝 G') ∧
        (∀ v, E'.energy v = limitFormEnergy G' v) ∧
        ∀ b : SpatialCoordinates d → ℝ,
          aux_thm_prop_boundary_energy_set U E.toClosedForm Gamma
            (centeredCube z r hr : Set (SpatialCoordinates d)) b =
          (fun e : ℝ => ((3 : ℝ) ^ (-((d : ℝ) - 2) * (k : ℝ)) * rho k *
            Real.exp (Gc omega z - (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P)) * e) ''
              aux_thm_prop_boundary_energy_set V E'.toClosedForm Gamma'
                (centeredCube (0 : SpatialCoordinates d) 1 one_pos : Set (SpatialCoordinates d))
                (b ∘ T) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨delta0, hdelta0, hHolder⟩ :=
    holder_boundary_minima_scale d hd (2 / 3) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨delta0, hdelta0, fun M hM H hH => ?_⟩
  obtain ⟨rho, hratios, hpairs⟩ := hHolder M hM H hH
  refine ⟨rho, hratios, ?_⟩
  intro k z r hr h3 U V T Theta Gc
  obtain ⟨hMP, hpair⟩ := hpairs k z
  refine ⟨hMP, ?_⟩
  have hforms (R S : ℝ) (hR : 0 < R) (hS : 0 < S)
      (hRs : R = 3 * r) (hSs : S = (3 : ℝ) * 1) :
      let U₀ := centeredCube z R hR
      let V₀ := centeredCube (0 : SpatialCoordinates d) S hS
      ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
        ∃ (G : DomainL2 U₀ →L[ℝ] DomainL2 U₀)
          (E : SubdiffusiveProcess.DirichletForm (volume.restrict (U₀ : Set (SpatialCoordinates d))))
          (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure E.toClosedForm)
          (G' : DomainL2 V₀ →L[ℝ] DomainL2 V₀)
          (E' : SubdiffusiveProcess.DirichletForm (volume.restrict (V₀ : Set (SpatialCoordinates d))))
          (Gamma' : SubdiffusiveProcess.DirichletForm.EnergyMeasure E'.toClosedForm),
          Tendsto (fun N => volumeResponseOperator
            (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd z R hR))
            (cutoffPositiveCoefficient M H omega N z hR)) atTop (𝓝 G) ∧
          (∀ v, E.energy v = limitFormEnergy G v) ∧
          Tendsto (fun N => volumeResponseOperator
            (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd 0 S hS))
            (cutoffPositiveCoefficient M H (Theta omega) N 0 hS)) atTop (𝓝 G') ∧
          (∀ v, E'.energy v = limitFormEnergy G' v) ∧
          ∃ C, SubdiffusiveProcess.DirichletForm.IsCoreOn E.toClosedForm
            (U₀ : Set (SpatialCoordinates d)) C := by
    subst R
    subst S
    intro U₀ V₀
    filter_upwards [hpair] with omega h
    obtain ⟨G, E, Gamma, G', E', Gamma', hG, hE, hG', hE', hCore, _, _⟩ := h
    exact ⟨G, E, Gamma, G', E', Gamma', hG, hE, hG', hE', hCore⟩
  have hpair' := hforms (r * 3) 3 (mul_pos hr h3) h3 (mul_comm r 3) (by simp)
  have hvolume := cutoff_volumeResponseOperator_limit_normalization M H hH k z
    (rho k) (hratios k).1 (hratios k).2
  filter_upwards [hpair', hvolume] with omega hactual hintertwine
  obtain ⟨G, E, Gamma, G', E', Gamma', hG, hE, hG', hE', hCore⟩ := hactual
  refine ⟨G, E, Gamma, G', E', Gamma', hG, hE, hG', hE', ?_⟩
  let c := rho k * Real.exp (Gc omega z - (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P)
  have hc : 0 < c := mul_pos (hratios k).1 (Real.exp_pos _)
  have hset := boundaryEnergySet_padded_dilation_of_responses z hr hc h3
    G G' E E' Gamma Gamma' hE hE' hCore (hintertwine G G' hG hG')
  intro b
  have hw := hset b
  change _ = (fun e : ℝ => ((3 : ℝ) ^ (-((d : ℝ) - 2) * (k : ℝ)) * rho k *
    Real.exp (Gc omega z - (k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P)) * e) '' _
  have hrpow : r ^ ((d : ℝ) - 2) = (3 : ℝ) ^ (-((d : ℝ) - 2) * (k : ℝ)) :=
    aux_lem_local_normalizations_rscale_rpow d k
  have hT : (T : SpatialCoordinates d → SpatialCoordinates d) = cubeDilation z 0 r := rfl
  rw [← hrpow, hT]
  simpa only [c, mul_assoc] using hw

end SubdiffusiveProcess.Paper
