module

public import SubdiffusiveProcess.DirichletForm.EnergyMeasureScaling
public import SubdiffusiveProcess.Sobolev.WeakGradient

@[expose] public section

/-! The affine energy-measure identity on the common form core. -/

open Filter MeasureTheory TopologicalSpace Set Topology
open SubdiffusiveProcess
open scoped ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubdiffusiveProcess.Paper

/-- Uniformly dense core tests determine finite regular measures carried on
the same compact subset of the open core carrier. -/
theorem measure_eq_of_local_core_tests
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X]
    [LocallyCompactSpace X]
    {m mu nu : Measure X} [mu.Regular] [nu.Regular] [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    {E : DirichletForm.ClosedForm m} {Q K : Set X} {C : Set (Lp ℝ 2 m)}
    (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (hmu : mu Kᶜ = 0) (hnu : nu Kᶜ = 0)
    (hCore : DirichletForm.IsCoreOn E Q C)
    (htest : ∀ u ∈ C, ∀ g : X → ℝ, Continuous g → HasCompactSupport g →
      (u : X → ℝ) =ᵐ[m] g → ∫ x, g x ∂mu = ∫ x, g x ∂nu) :
    mu = nu := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨chi, hchi, _, hchiQ, -⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hQ hKQ
  let phi (x : X) : ℝ := f x * chi x
  have hphic : Continuous phi := f.continuous.mul chi.continuous
  have hphics : HasCompactSupport phi := f.hasCompactSupport.mul_right
  have hphiQ : tsupport phi ⊆ Q := tsupport_mul_subset_right.trans hchiQ
  have hagree (x : X) (hx : x ∈ K) : f x = phi x := by
    have hx' : chi x = 1 := hchi hx
    simp [phi, hx']
  have hm : (∫ x, f x ∂mu) = ∫ x, phi x ∂mu :=
    integral_congr_ae ((ae_iff.mpr hmu).mono hagree)
  have hn : (∫ x, f x ∂nu) = ∫ x, phi x ∂nu :=
    integral_congr_ae ((ae_iff.mpr hnu).mono hagree)
  rw [hm, hn]
  obtain ⟨M, hM⟩ := hphics.exists_bound_of_continuous hphic
  have happrox (eps : ℝ) (heps : 0 < eps) :=
    hCore.denseUniform phi hphic hphics hphiQ eps heps
  apply le_antisymm
  · have h := DirichletForm.EnergyMeasure.integral_le_of_unifApprox
      (ν := mu) (μ := nu) (C := 1) (by norm_num) hphic hM (fun eps heps => by
        obtain ⟨u, hu, g, hg, hgcs, _, hrep, hclose⟩ := happrox eps heps
        refine ⟨g, hg, hgcs.exists_bound_of_continuous hg, fun x => (hclose x).le, ?_⟩
        simpa only [one_mul] using (htest u hu g hg hgcs hrep).le)
    simpa only [one_mul] using h
  · have h := DirichletForm.EnergyMeasure.integral_le_of_unifApprox
      (ν := nu) (μ := mu) (C := 1) (by norm_num) hphic hM (fun eps heps => by
        obtain ⟨u, hu, g, hg, hgcs, _, hrep, hclose⟩ := happrox eps heps
        refine ⟨g, hg, hgcs.exists_bound_of_continuous hg, fun x => (hclose x).le, ?_⟩
        simpa only [one_mul] using (htest u hu g hg hgcs hrep).ge)
    simpa only [one_mul] using h

/-- The two energy-measure defining identities on corresponding core functions. -/
theorem energyMeasure_integral_comp_eq_of_form_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (T : SpatialCoordinates d ≃ₜ SpatialCoordinates d)
    (P : DomainL2 Q ≃L[ℝ] DomainL2 Q')
    (hMP : Measure.QuasiMeasurePreserving T
      (volume.restrict (Q' : Set (SpatialCoordinates d)))
      (volume.restrict (Q : Set (SpatialCoordinates d))))
    (hP : ∀ u : DomainL2 Q, ((P u : DomainL2 Q') : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q' : Set (SpatialCoordinates d))] u ∘ T)
    (E : DirichletForm (volume.restrict (Q : Set (SpatialCoordinates d))))
    (F : DirichletForm (volume.restrict (Q' : Set (SpatialCoordinates d))))
    (Gamma : DirichletForm.EnergyMeasure E.toClosedForm)
    (Gamma' : DirichletForm.EnergyMeasure F.toClosedForm)
    (hdom : ∀ u, P u ∈ F.domain ↔ u ∈ E.domain) (a : ℝ)
    (hform : ∀ u ∈ E.domain, ∀ v ∈ E.domain, F.form (P u) (P v) = a * E.form u v)
    {u phi : DomainL2 Q} (hu : E.toClosedForm.MemCore u) (hphi : E.toClosedForm.MemCore phi)
    {uc phic : SpatialCoordinates d → ℝ} (huc : Continuous uc) (hphic : Continuous phic)
    (hurep : (u : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q : Set (SpatialCoordinates d))] uc)
    (hphirep : (phi : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q : Set (SpatialCoordinates d))] phic) :
    (∫ x, phic (T x) ∂(Gamma'.measure (P u))) = a * ∫ x, phic x ∂(Gamma.measure u) := by
  have hcore (w : DomainL2 Q) (hw : E.toClosedForm.MemCore w) :
      F.toClosedForm.MemCore (P w) := by
    obtain ⟨f, hf, hfcs, _, hrep⟩ := hw.hasCoreRep
    exact ⟨(hdom w).2 hw.mem_domain, f ∘ T, hf.comp T.continuous,
      hfcs.comp_homeomorph T, subset_univ _, (hP w).trans (hMP.ae_eq_comp hrep)⟩
  obtain ⟨uphi, huphi, huphicao⟩ :=
    _root_.SubdiffusiveProcess.DirichletForm.mul_mem E u phi hu hphi
  obtain ⟨u2, hu2, hu2cao⟩ :=
    _root_.SubdiffusiveProcess.DirichletForm.mul_mem E u u hu hu
  have huphirep : (uphi : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q : Set (SpatialCoordinates d))] fun x => uc x * phic x := by
    filter_upwards [huphicao, hurep, hphirep] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  have hu2rep : (u2 : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q : Set (SpatialCoordinates d))] fun x => uc x ^ 2 := by
    filter_upwards [hu2cao, hurep] with x h₁ h₂
    rw [h₁, h₂, pow_two]
  have hsrc := Gamma.defining_identity u phi hu hphi uc phic huc hphic hurep hphirep
    uphi u2 huphi.mem_domain hu2.mem_domain huphirep hu2rep
  have hdst := Gamma'.defining_identity (P u) (P phi) (hcore u hu) (hcore phi hphi)
    (uc ∘ T) (phic ∘ T) (huc.comp T.continuous) (hphic.comp T.continuous)
    ((hP u).trans (hMP.ae_eq_comp hurep)) ((hP phi).trans (hMP.ae_eq_comp hphirep))
    (P uphi) (P u2) ((hdom uphi).2 huphi.mem_domain) ((hdom u2).2 hu2.mem_domain)
    ((hP uphi).trans (hMP.ae_eq_comp huphirep)) ((hP u2).trans (hMP.ae_eq_comp hu2rep))
  rw [hsrc]
  change (∫ x, phic (T x) ∂(Gamma'.measure (P u))) =
    a * (E.form u uphi - (1 / 2 : ℝ) * E.form u2 phi)
  change (∫ x, phic (T x) ∂(Gamma'.measure (P u))) =
    F.form (P u) (P uphi) - (1 / 2 : ℝ) * F.form (P u2) (P phi) at hdst
  rw [hdst, hform u hu.mem_domain uphi huphi.mem_domain,
    hform u2 hu2.mem_domain phi hphi.mem_domain]
  ring

/-- On the regular core, the defining identities identify the pushed energy measure. -/
theorem core_energyMeasure_map_eq_of_form_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (T : SpatialCoordinates d ≃ₜ SpatialCoordinates d)
    (P : DomainL2 Q ≃L[ℝ] DomainL2 Q')
    (hMP : Measure.QuasiMeasurePreserving T
      (volume.restrict (Q' : Set (SpatialCoordinates d)))
      (volume.restrict (Q : Set (SpatialCoordinates d))))
    (hP : ∀ u : DomainL2 Q, ((P u : DomainL2 Q') : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (Q' : Set (SpatialCoordinates d))] u ∘ T)
    (E : DirichletForm (volume.restrict (Q : Set (SpatialCoordinates d))))
    (F : DirichletForm (volume.restrict (Q' : Set (SpatialCoordinates d))))
    (Gamma : DirichletForm.EnergyMeasure E.toClosedForm)
    (Gamma' : DirichletForm.EnergyMeasure F.toClosedForm)
    (hdom : ∀ u, P u ∈ F.domain ↔ u ∈ E.domain) (a : ℝ) (ha : 0 < a)
    (hform : ∀ u ∈ E.domain, ∀ v ∈ E.domain, F.form (P u) (P v) = a * E.form u v)
    {C : Set (DomainL2 Q)} (hCore : DirichletForm.IsCoreOn E.toClosedForm (Q : Set _) C)
    {u : DomainL2 Q} (hu : u ∈ C) :
    Measure.map T (Gamma'.measure (P u)) = ENNReal.ofReal a • Gamma.measure u := by
  have hucore := hCore.memCoreOn u hu
  have huD := hucore.mem_domain
  have huFD := (hdom u).2 huD
  obtain ⟨uc, huc, huccs, hucQ, hurep⟩ := hucore.hasCoreRep
  let mu := Measure.map T (Gamma'.measure (P u))
  let nu := ENNReal.ofReal a • Gamma.measure u
  have hmfin : mu univ < ⊤ := by
    change (Measure.map T (Gamma'.measure (P u))) univ < ⊤
    rw [Measure.map_apply T.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact Gamma'.measure_univ_lt_top (P u) huFD
  have hnfin : nu univ < ⊤ := by
    change ENNReal.ofReal a * Gamma.measure u univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Gamma.measure_univ_lt_top u huD)
  let : IsFiniteMeasure mu := ⟨hmfin⟩
  let : IsFiniteMeasure nu := ⟨hnfin⟩
  let : (Gamma'.measure (P u)).Regular := Gamma'.regular (P u) huFD
  let : (Gamma.measure u).Regular := Gamma.regular u huD
  let : mu.Regular := Measure.Regular.map T
  let : nu.Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  have hmu : mu (tsupport uc)ᶜ = 0 := by
    change Measure.map T (Gamma'.measure (P u)) (tsupport uc)ᶜ = 0
    rw [Measure.map_apply T.continuous.measurable (isClosed_tsupport uc).measurableSet.compl,
      Set.preimage_compl, ← tsupport_comp_eq_preimage uc T]
    exact Gamma'.measure_compl_tsupport (P u) huFD (uc ∘ T) (huc.comp T.continuous)
      ((hP u).trans (hMP.ae_eq_comp hurep))
  have hnu : nu (tsupport uc)ᶜ = 0 := by
    change ENNReal.ofReal a * Gamma.measure u (tsupport uc)ᶜ = 0
    rw [Gamma.measure_compl_tsupport u huD uc huc hurep, mul_zero]
  apply measure_eq_of_local_core_tests Q.isOpen huccs hucQ hmu hnu hCore
  intro phi hphi phic hphic _ hphirep
  change (∫ x, phic x ∂(Measure.map T (Gamma'.measure (P u)))) =
    ∫ x, phic x ∂(ENNReal.ofReal a • Gamma.measure u)
  rw [show (∫ x, phic x ∂(Measure.map T (Gamma'.measure (P u)))) =
      ∫ x, phic (T x) ∂(Gamma'.measure (P u)) from
        integral_map_equiv (e := T.toMeasurableEquiv) (f := phic), integral_smul_measure,
    ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  exact energyMeasure_integral_comp_eq_of_form_transport T P hMP hP E F Gamma Gamma'
    hdom a hform hucore.memCore (hCore.memCoreOn phi hphi).memCore huc hphic hurep hphirep

end SubdiffusiveProcess.Paper
