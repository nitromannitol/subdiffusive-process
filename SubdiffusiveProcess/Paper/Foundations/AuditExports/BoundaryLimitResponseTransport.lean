module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryAffineL2
public import SubdiffusiveProcess.VariationalResponses.LimitForm
public import SubdiffusiveProcess.DirichletForm.Energy

@[expose] public section

/-! Covariance of the limit Green operators, form domains and bilinear energies. -/

open Filter MeasureTheory TopologicalSpace Set
open SubdiffusiveProcess
open scoped Topology ENNReal

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SubdiffusiveProcess.Paper

/-- An eventual affine response identity passes to two operator-norm limits
and a convergent scalar. -/
theorem responseOperator_limit_eq_of_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (P : DomainL2 Q →L[ℝ] DomainL2 Q')
    {F : ℕ → DomainL2 Q →L[ℝ] DomainL2 Q}
    {F' : ℕ → DomainL2 Q' →L[ℝ] DomainL2 Q'}
    {G : DomainL2 Q →L[ℝ] DomainL2 Q}
    {G' : DomainL2 Q' →L[ℝ] DomainL2 Q'}
    {s : ℕ → ℝ} {sigma : ℝ}
    (hF : Tendsto F atTop (𝓝 G)) (hF' : Tendsto F' atTop (𝓝 G'))
    (hs : Tendsto s atTop (𝓝 sigma))
    (heq : ∀ᶠ n in atTop, ∀ f, P (F n f) = s n • F' n (P f)) :
    ∀ f, P (G f) = sigma • G' (P f) := by
  intro f
  have hf : Tendsto (fun n => F n f) atTop (𝓝 (G f)) :=
    ((ContinuousLinearMap.apply ℝ _ f).continuous.tendsto G).comp hF
  have hf' : Tendsto (fun n => F' n (P f)) atTop (𝓝 (G' (P f))) :=
    ((ContinuousLinearMap.apply ℝ _ (P f)).continuous.tendsto G').comp hF'
  have hleft : Tendsto (fun n => P (F n f)) atTop (𝓝 (P (G f))) :=
    (P.continuous.tendsto (G f)).comp hf
  have hright := hs.smul hf'
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (heq.mono fun n hn => hn f)

/-- Multiplying extended real energies by a positive real preserves their order. -/
noncomputable def erealPositiveMulOrderIso (a : ℝ) (ha : 0 < a) : EReal ≃o EReal where
  toFun x := (a : EReal) * x
  invFun x := ((a⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    cases x <;>
      simp [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, ha, inv_pos.mpr ha,
        ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ha.ne']
  right_inv x := by
    cases x <;>
      simp [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, ha, inv_pos.mpr ha,
        ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne']
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;>
      simp [EReal.coe_mul_bot_of_pos, EReal.coe_mul_top_of_pos, ha, ← EReal.coe_mul,
        EReal.coe_le_coe_iff, mul_le_mul_iff_right₀ ha]

/-- A scaled identity of the two limit Green operators transfers the entire
extended-valued dual energy, including its finite-energy domain. -/
theorem limitFormEnergy_eq_of_response_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (P : DomainL2 Q ≃L[ℝ] DomainL2 Q')
    (G : DomainL2 Q →L[ℝ] DomainL2 Q)
    (G' : DomainL2 Q' →L[ℝ] DomainL2 Q')
    (jac sigma : ℝ) (hj : 0 < jac) (hs : 0 < sigma)
    (hinner : ∀ f g, inner ℝ (P f) (P g) = jac * inner ℝ f g)
    (hG : ∀ f, P (G f) = sigma • G' (P f)) (u : DomainL2 Q) :
    limitFormEnergy G' (P u) = ((sigma * jac : ℝ) : EReal) * limitFormEnergy G u := by
  let A := erealPositiveMulOrderIso (sigma * jac) (mul_pos hs hj)
  have hsurj : Function.Surjective (fun f : DomainL2 Q => sigma • P f) := by
    intro x
    refine ⟨P.symm (sigma⁻¹ • x), ?_⟩
    change sigma • P (P.symm (sigma⁻¹ • x)) = x
    rw [P.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hquad (f : DomainL2 Q) :
      ((2 * inner ℝ (sigma • P f) (P u) -
        inner ℝ (sigma • P f) (G' (sigma • P f)) : ℝ) : EReal) =
      A ((2 * inner ℝ f u - inner ℝ f (G f) : ℝ) : EReal) := by
    change ((2 * inner ℝ (sigma • P f) (P u) -
        inner ℝ (sigma • P f) (G' (sigma • P f)) : ℝ) : EReal) =
      ((sigma * jac : ℝ) : EReal) *
        ((2 * inner ℝ f u - inner ℝ f (G f) : ℝ) : EReal)
    rw [map_smul, ← hG f, real_inner_smul_left, real_inner_smul_left,
      hinner, hinner, ← EReal.coe_mul]
    congr 1
    ring
  change (⨆ f : DomainL2 Q', ((2 * inner ℝ f (P u) -
    inner ℝ f (G' f) : ℝ) : EReal)) = A (limitFormEnergy G u)
  rw [← hsurj.iSup_comp, limitFormEnergy, A.map_iSup]
  exact iSup_congr hquad

/-- An extended-energy scaling through a linear equivalence gives the exact
domain correspondence and bilinear energy scaling. -/
theorem closedForm_scale_of_energy_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (P : DomainL2 Q ≃L[ℝ] DomainL2 Q')
    (E : DirichletForm.ClosedForm (volume.restrict (Q : Set (SpatialCoordinates d))))
    (F : DirichletForm.ClosedForm (volume.restrict (Q' : Set (SpatialCoordinates d))))
    (a : ℝ) (ha : 0 < a)
    (henergy : ∀ u, F.energy (P u) = (a : EReal) * E.energy u) :
    (∀ u, P u ∈ F.domain ↔ u ∈ E.domain) ∧
      (∀ u ∈ E.domain, ∀ v ∈ E.domain, F.form (P u) (P v) = a * E.form u v) := by
  have hdom (u : DomainL2 Q) : P u ∈ F.domain ↔ u ∈ E.domain := by
    constructor
    · intro hu
      by_contra huE
      have h := henergy u
      rw [F.energy_of_mem hu, E.energy_of_notMem huE, EReal.coe_mul_top_of_pos ha] at h
      exact EReal.coe_ne_top _ h
    · intro hu
      apply F.mem_domain_of_energy_lt_top
      rw [henergy, E.energy_of_mem hu, ← EReal.coe_mul]
      exact EReal.coe_lt_top _
  have hdiag (u : DomainL2 Q) (hu : u ∈ E.domain) :
      F.form (P u) (P u) = a * E.form u u := by
    have h := henergy u
    rw [F.energy_of_mem ((hdom u).2 hu), E.energy_of_mem hu, ← EReal.coe_mul] at h
    exact EReal.coe_injective h
  refine ⟨hdom, ?_⟩
  intro u hu v hv
  have hsum := hdiag (u + v) (E.domain.add_mem hu hv)
  rw [map_add P, F.form_add_self ((hdom u).2 hu) ((hdom v).2 hv),
    E.form_add_self hu hv, hdiag u hu, hdiag v hv] at hsum
  nlinarith only [hsum]

end SubdiffusiveProcess.Paper
