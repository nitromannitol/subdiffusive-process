module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryLimitResponseTransport
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryTraceDilation
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryCoreEnergyTransport
public import SubdiffusiveProcess.DirichletForm.EnergyMeasureScaling

@[expose] public section

/-! Affine scaling of the local energy measures and trace-energy sets. -/

open Filter MeasureTheory Set Topology TopologicalSpace
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity

set_option autoImplicit false

namespace SubdiffusiveProcess.DirichletForm.EnergyMeasure

theorem measure_toReal_tendsto_of_energyNormSq
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {m : Measure X}
    {E : DirichletForm m} (Gamma : EnergyMeasure E.toClosedForm)
    {u : Lp ℝ 2 m} {v : ℕ → Lp ℝ 2 m}
    (hu : u ∈ E.domain) (hv : ∀ n, v n ∈ E.domain)
    (hlim : Tendsto (fun n => E.energyNormSq (v n - u)) atTop (𝓝 0))
    {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun n => (Gamma.measure (v n) B).toReal) atTop
      (𝓝 (Gamma.measure u B).toReal) := by
  have hminus : Tendsto (fun n => E.form (v n - u) (v n - u)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => E.form_nonneg _ (E.domain.sub_mem (hv n) hu))
      (fun n => E.toClosedForm.form_le_energyNormSq) hlim
  have hplusNorm : Tendsto (fun n => E.energyNormSq ((v n + u) - (u + u))) atTop (𝓝 0) := by
    simpa only [show ∀ n, (v n + u) - (u + u) = v n - u from fun n => by abel] using hlim
  have hplus := E.toClosedForm.tendsto_form_self_of_tendsto_energyNormSq
    (fun n => E.domain.add_mem (hv n) hu) (E.domain.add_mem hu hu) hplusNorm
  have hbound : Tendsto (fun n =>
      Real.sqrt (E.form (v n + u) (v n + u)) *
        Real.sqrt (E.form (v n - u) (v n - u))) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto _).comp hplus
    have ht := (Real.continuous_sqrt.tendsto 0).comp hminus
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using hs.mul ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hbound
  simpa only [Real.norm_eq_abs] using Gamma.abs_toReal_measure_sub_le_form (hv n) hu hB

end SubdiffusiveProcess.DirichletForm.EnergyMeasure

open scoped ENNReal
namespace SubdiffusiveProcess.Paper

/-- The affine covariance of the core energy measures extends to the full
form domain by energy-norm density. -/
theorem energyMeasure_mass_eq_of_form_transport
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
    (hdom : ∀ u, P u ∈ F.domain ↔ u ∈ E.domain)
    (a jac : ℝ) (ha : 0 < a)
    (hinner : ∀ u v, inner ℝ (P u) (P v) = jac * inner ℝ u v)
    (hform : ∀ u ∈ E.domain, ∀ v ∈ E.domain, F.form (P u) (P v) = a * E.form u v)
    {C : Set (DomainL2 Q)} (hCore : DirichletForm.IsCoreOn E.toClosedForm (Q : Set _) C)
    {u : DomainL2 Q} (hu : u ∈ E.domain)
    {B : Set (SpatialCoordinates d)} (hB : MeasurableSet B) :
    (Gamma'.measure (P u) (T ⁻¹' B)).toReal = a * (Gamma.measure u B).toReal := by
  have hex (n : ℕ) := hCore.denseEnergy u hu ((n : ℝ) + 1)⁻¹ (by positivity)
  choose w hwC hwen using hex
  have hwD (n : ℕ) : w n ∈ E.domain := (hCore.memCoreOn (w n) (hwC n)).mem_domain
  have hzD (n : ℕ) : w n - u ∈ E.domain := E.domain.sub_mem (hwD n) hu
  have hlimE : Tendsto (fun n => E.energyNormSq (w n - u)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => E.energyNormSq_nonneg (hzD n))
      (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹) (fun n => ?_) ?_
    · rw [E.toClosedForm.energyNormSq_sub_comm (hwD n) hu]
      exact (hwen n).le
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have H (v : DomainL2 Q) (hv : v ∈ E.domain) :
      F.energyNormSq (P v) ≤ max a jac * E.energyNormSq v := by
    have hnorm : ‖P v‖ ^ 2 = jac * ‖v‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, hinner]
    change F.form (P v) (P v) + ‖P v‖ ^ 2 ≤ max a jac * (E.form v v + ‖v‖ ^ 2)
    rw [hform v hv v hv, hnorm, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (E.form_nonneg v hv))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hlimF : Tendsto (fun n => F.energyNormSq (P (w n) - P u)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => max a jac * E.energyNormSq (w n - u))
      (fun n => F.energyNormSq_nonneg
      (F.domain.sub_mem ((hdom (w n)).2 (hwD n)) ((hdom u).2 hu)))
      (fun n => ?_) ?_
    · rw [← map_sub P]
      exact H (w n - u) (hzD n)
    · simpa only [mul_zero] using hlimE.const_mul (max a jac)
  have hleft := Gamma'.measure_toReal_tendsto_of_energyNormSq ((hdom u).2 hu)
    (fun n => (hdom (w n)).2 (hwD n)) hlimF (T.continuous.measurable hB)
  have hright := (Gamma.measure_toReal_tendsto_of_energyNormSq hu hwD hlimE hB).const_mul a
  apply tendsto_nhds_unique_of_eventuallyEq hleft hright
  filter_upwards with n
  have hmap := core_energyMeasure_map_eq_of_form_transport T P hMP hP E F Gamma Gamma'
    hdom a ha hform hCore (hwC n)
  have hmass := congrArg (fun mu : Measure (SpatialCoordinates d) => mu B) hmap
  change (Measure.map T (Gamma'.measure (P (w n)))) B =
    (ENNReal.ofReal a • Gamma.measure (w n)) B at hmass
  rw [Measure.map_apply T.continuous.measurable hB, Measure.smul_apply, smul_eq_mul] at hmass
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le]


/-- A scaled identity of the two padded Green operators determines the
admissible inner-cell boundary energies for every trace. -/
theorem boundaryEnergySet_padded_dilation_of_responses
    {d : ℕ} (z : SpatialCoordinates d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h3 : (0 : ℝ) < 3) :
    let U := centeredCube z (r * 3) (mul_pos hr h3)
    let V := centeredCube (0 : SpatialCoordinates d) 3 h3
    let P := cubeDilationL2Equiv z 0 hr h3
    ∀ (G : DomainL2 U →L[ℝ] DomainL2 U) (G' : DomainL2 V →L[ℝ] DomainL2 V)
      (E : DirichletForm (volume.restrict (U : Set (SpatialCoordinates d))))
      (F : DirichletForm (volume.restrict (V : Set (SpatialCoordinates d))))
      (Gamma : DirichletForm.EnergyMeasure E.toClosedForm)
      (Gamma' : DirichletForm.EnergyMeasure F.toClosedForm),
      (∀ u, E.energy u = limitFormEnergy G u) →
      (∀ v, F.energy v = limitFormEnergy G' v) →
      (∃ C, DirichletForm.IsCoreOn E.toClosedForm (U : Set (SpatialCoordinates d)) C) →
      (∀ f, P (G f) = (r ^ 2 / c) • G' (P f)) →
      ∀ b : SpatialCoordinates d → ℝ,
        aux_thm_prop_boundary_energy_set U E.toClosedForm Gamma
          (centeredCube z r hr : Set (SpatialCoordinates d)) b =
        (fun e : ℝ => (r ^ ((d : ℝ) - 2) * c) * e) ''
          aux_thm_prop_boundary_energy_set V F.toClosedForm Gamma'
            (centeredCube (0 : SpatialCoordinates d) 1 one_pos : Set (SpatialCoordinates d))
            (b ∘ cubeDilation z 0 r) := by
  intro U V P G G' E F Gamma Gamma' hE hF hCore hG b
  let T := cubeDilationHomeomorph z 0 hr
  let K := r ^ ((d : ℝ) - 2) * c
  let a := (r ^ 2 / c) * (r ^ d)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hinner : ∀ u v, inner ℝ (P u) (P v) = (r ^ d)⁻¹ * inner ℝ u v :=
    inner_cubeDilationL2Equiv z 0 hr h3
  obtain ⟨hdom, hform⟩ := closedForm_scale_of_energy_transport P E.toClosedForm F.toClosedForm a ha
      (fun u => by
        rw [hE, hF]
        exact limitFormEnergy_eq_of_response_transport P G G' (r ^ d)⁻¹ (r ^ 2 / c)
          (by positivity) (by positivity) hinner hG u)
  obtain ⟨hMP, hMP'⟩ := cubeDilation_quasiMeasurePreserving_scaled z 0 hr h3
  obtain ⟨C, hC⟩ := hCore
  have hQ : T ⁻¹' (U : Set (SpatialCoordinates d)) = (V : Set (SpatialCoordinates d)) :=
    cubeDilation_preimage_centeredCube_scaled z 0 hr h3
  have hq : T ⁻¹' (centeredCube z r hr : Set (SpatialCoordinates d)) =
      (centeredCube (0 : SpatialCoordinates d) 1 one_pos : Set (SpatialCoordinates d)) :=
    cubeDilation_preimage_centeredCube z 0 hr one_pos
  have hm (u : DomainL2 U) (hu : u ∈ E.domain) := energyMeasure_mass_eq_of_form_transport T P hMP
    (coeFn_cubeDilationL2Equiv z 0 hr h3) E F Gamma Gamma' hdom a (r ^ d)⁻¹
    ha hinner hform hC (u := u) hu (B := (centeredCube z r hr : Set (SpatialCoordinates d)))
    (centeredCube z r hr).isOpen.measurableSet
  have hset := boundaryEnergySet_eq_image_of_transport T hQ P hMP hMP'
    (coeFn_cubeDilationL2Equiv z 0 hr h3) (coeFn_cubeDilationL2Equiv_symm z 0 hr h3)
    E.toClosedForm F.toClosedForm Gamma Gamma' hdom a _ hm b
  rw [hq] at hset
  have hKa : K * a = 1 := by
    dsimp [K, a]
    rw [Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_two]
    field_simp [hr.ne', hc.ne']
  have hcomp : (fun e : ℝ => K * (a * e)) = id := by
    funext e
    simp [← mul_assoc, hKa]
  have h := congrArg (fun A : Set ℝ => (fun e : ℝ => K * e) '' A) hset
  rw [Set.image_image, hcomp, Set.image_id] at h
  exact h.symm

end SubdiffusiveProcess.Paper

