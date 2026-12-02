module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryAffineL2
public import SubdiffusiveProcess.Paper.prop_conc_local_affine_order

@[expose] public section

/-! Affine transport of admissible trace energies on padded cubes. -/

open Filter MeasureTheory TopologicalSpace Set
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubdiffusiveProcess.Paper

/-- The dilation on the ambient Euclidean space with its explicit inverse. -/
noncomputable def cubeDilationHomeomorph {d : ℕ} (z z' : SpatialCoordinates d)
    {r : ℝ} (hr : 0 < r) : SpatialCoordinates d ≃ₜ SpatialCoordinates d where
  toEquiv := (cubeDilationEquiv z z' hr.ne').toEquiv
  continuous_toFun := continuous_cubeDilation z z' r
  continuous_invFun := continuous_cubeDilation z' z r⁻¹

theorem coeFn_cubeDilationL2Equiv_symm {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (g : DomainL2 (centeredCube z' s hs)) :
    (((cubeDilationL2Equiv z z' hr hs).symm g :
      DomainL2 (centeredCube z (r * s) (mul_pos hr hs))) : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (centeredCube z (r * s) (mul_pos hr hs) : Set (SpatialCoordinates d))]
      g ∘ (cubeDilationHomeomorph z z' hr).symm := by
  let e := cubeDilationEquiv z z' hr.ne'
  have hm := map_cubeDilation_restrict_scaled z z' hr hs
  have hc0 : ENNReal.ofReal |(r ^ d)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero d hr.ne'))
  exact coeFn_l2Pullback e.symm.measurable (ENNReal.inv_ne_top.2 hc0)
    (map_symm_smul_eq hc0 ENNReal.ofReal_ne_top hm) g

theorem cubeDilation_quasiMeasurePreserving_scaled {d : ℕ} (z z' : SpatialCoordinates d)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    let mu := volume.restrict (centeredCube z (r * s) (mul_pos hr hs) : Set (SpatialCoordinates d))
    let nu := volume.restrict (centeredCube z' s hs : Set (SpatialCoordinates d))
    Measure.QuasiMeasurePreserving (cubeDilationHomeomorph z z' hr) nu mu ∧
      Measure.QuasiMeasurePreserving (cubeDilationHomeomorph z z' hr).symm mu nu := by
  intro mu nu
  let e := cubeDilationEquiv z z' hr.ne'
  have hm : Measure.map e nu = ENNReal.ofReal |(r ^ d)⁻¹| • mu :=
    map_cubeDilation_restrict_scaled z z' hr hs
  have hc0 : ENNReal.ofReal |(r ^ d)⁻¹| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr (inv_ne_zero (pow_ne_zero d hr.ne'))
  change Measure.QuasiMeasurePreserving e nu mu ∧
    Measure.QuasiMeasurePreserving e.symm mu nu
  refine ⟨⟨e.measurable, ?_⟩, ⟨e.symm.measurable, ?_⟩⟩
  · rw [hm]
    exact Measure.smul_absolutelyContinuous
  · rw [map_symm_smul_eq hc0 ENNReal.ofReal_ne_top hm]
    exact Measure.smul_absolutelyContinuous

/-- Under affine covariance of the domain and its energy measure, the actual
sets of admissible boundary energies scale for every trace. -/
theorem boundaryEnergySet_eq_image_of_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (T : SpatialCoordinates d ≃ₜ SpatialCoordinates d)
    (hQ : T ⁻¹' (Q : Set (SpatialCoordinates d)) = (Q' : Set (SpatialCoordinates d)))
    (P : DomainL2 Q ≃L[ℝ] DomainL2 Q')
    (hMP : Measure.QuasiMeasurePreserving T
      (volume.restrict (Q' : Set (SpatialCoordinates d)))
      (volume.restrict (Q : Set (SpatialCoordinates d))))
    (hMP' : Measure.QuasiMeasurePreserving T.symm
      (volume.restrict (Q : Set (SpatialCoordinates d)))
      (volume.restrict (Q' : Set (SpatialCoordinates d))))
    (hP : ∀ u : DomainL2 Q, ((P u : DomainL2 Q') : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q' : Set (SpatialCoordinates d))] u ∘ T)
    (hP' : ∀ w : DomainL2 Q', ((P.symm w : DomainL2 Q) : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q : Set (SpatialCoordinates d))] w ∘ T.symm)
    (E : DirichletForm.ClosedForm (volume.restrict (Q : Set (SpatialCoordinates d))))
    (F : DirichletForm.ClosedForm (volume.restrict (Q' : Set (SpatialCoordinates d))))
    (Gamma : DirichletForm.EnergyMeasure E) (Gamma' : DirichletForm.EnergyMeasure F)
    (hdom : ∀ u, P u ∈ F.domain ↔ u ∈ E.domain) (a : ℝ)
    (q : Set (SpatialCoordinates d))
    (hmeasure : ∀ u ∈ E.domain, (Gamma'.measure (P u) (T ⁻¹' q)).toReal =
      a * (Gamma.measure u q).toReal)
    (b : SpatialCoordinates d → ℝ) :
    aux_thm_prop_boundary_energy_set Q' F Gamma' (T ⁻¹' q) (b ∘ T) =
      (fun e : ℝ => a * e) '' aux_thm_prop_boundary_energy_set Q E Gamma q b := by
  have hclosure : T ⁻¹' closure (Q : Set (SpatialCoordinates d)) =
      closure (Q' : Set (SpatialCoordinates d)) := by
    rw [T.preimage_closure, hQ]
  have hfrontier : T ⁻¹' frontier q = frontier (T ⁻¹' q) := T.preimage_frontier q
  ext e
  constructor
  · rintro ⟨w, V, hw, hc, hrep, htrace, he⟩
    let u := P.symm w
    have hPu : P u = w := P.apply_symm_apply w
    have hu : u ∈ E.domain := (hdom u).1 (hPu.symm ▸ hw)
    refine ⟨(Gamma.measure u q).toReal, ⟨u, V ∘ T.symm, hu, ?_, ?_, ?_, rfl⟩, ?_⟩
    · refine hc.comp T.symm.continuous.continuousOn ?_
      intro x hx
      rw [← hclosure]
      simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hx
    · exact (hP' w).trans (hMP'.ae_eq_comp hrep)
    · intro x hx
      have hx' : T.symm x ∈ frontier (T ⁻¹' q) := by
        rw [← hfrontier]
        simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hx
      simpa only [Function.comp_apply, Homeomorph.apply_symm_apply] using htrace (T.symm x) hx'
    · rw [he, ← hPu, hmeasure u hu]
  · rintro ⟨e', ⟨u, V, hu, hc, hrep, htrace, rfl⟩, rfl⟩
    refine ⟨P u, V ∘ T, (hdom u).2 hu, hc.comp T.continuous.continuousOn ?_,
      (hP u).trans (hMP.ae_eq_comp hrep), ?_, (hmeasure u hu).symm⟩
    · rw [← hclosure]
      exact fun _ hx => hx
    · intro x hx
      rw [← hfrontier] at hx
      exact htrace (T x) hx

end SubdiffusiveProcess.Paper
