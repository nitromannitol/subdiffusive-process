module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.HolderBoundaryMinimum
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryMinimumCommonForm
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryTraceBank
public import SubdiffusiveProcess.Paper.conv_represented_catalogue_sources
public import SubdiffusiveProcess.Paper.lem_local_normalizations

@[expose] public section

/-! Identification of the Hölder boundary minima on the actual limit form. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess Homogenization SubdiffusiveProcess.CoarseGrainingVocab
open SubdiffusiveProcess.CoarseGrainingVocab.Section9SupportInput
open SubdiffusiveProcess.EllipticRegularity SubdiffusiveProcess.CoarseGrainingVocab
open scoped ENNReal NNReal Topology ContDiff BigOperators

noncomputable section

namespace SubdiffusiveProcess.Paper

/-- Convergence in the weaker Hölder norm of an extension gives convergence
of any seminorm bounded by the cell boundary quotient norm. -/
theorem boundary_seminorm_sq_tendsto_of_holder_approximation
    {d : ℕ} (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r) (h3r : 0 < 3 * r)
    (beta : ℝ) (RL : Seminorm ℝ (SpatialCoordinates d → ℝ)) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ b, IsCellBoundaryClass beta z r b →
      (RL b) ^ 2 ≤ K * (cellBoundaryQuotientNorm beta z r b) ^ 2)
    (phi : ℕ → SpatialCoordinates d → ℝ) (B b : SpatialCoordinates d → ℝ)
    (hBb : EqOn B b (frontier (centeredCube z r hr : Set (SpatialCoordinates d)))) :
    let Q := closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))
    (∀ n, IsHolderOn beta Q (fun x => phi n x - B x)) →
    (∀ n, BddAbove {v : ℝ | ∃ x ∈ Q, v = |phi n x - B x|}) →
    Tendsto (fun n => cAlphaNorm beta Q (fun x => phi n x - B x)) atTop (𝓝 0) →
    Tendsto (fun n => (RL (phi n)) ^ 2) atTop (𝓝 ((RL b) ^ 2)) := by
  intro Q hHol hBdd hApprox
  let U := frontier (centeredCube (0 : SpatialCoordinates d) 1 one_pos : Set (SpatialCoordinates d))
  have hInside : (centeredCube z r hr : Set (SpatialCoordinates d)) ⊆ centeredCube z (3 * r) h3r :=
    Metric.ball_subset_ball (by linarith)
  have hRes (y : SpatialCoordinates d) (hy : y ∈ U) :
      (fun i => z i + r * y i) ∈ Q :=
    closure_mono hInside (frontier_subset_closure (aux_prop_gluing_rescale_mem_frontier z r hr y hy))
  have hEq (n : ℕ) (y : SpatialCoordinates d) (hy : y ∈ U) :
      rescaledDatum z r (fun x => phi n x - B x) y =
        rescaledDatum z r (phi n - b) y := by
    simp only [rescaledDatum, Pi.sub_apply,
      hBb (aux_prop_gluing_rescale_mem_frontier z r hr y hy)]
  have hDiff (n : ℕ) : IsCellBoundaryClass beta z r (phi n - b) := by
    refine ⟨aux_prop_gluing_isHolderOn_congr U _ _ beta (hEq n) ?_, ?_⟩
    · exact aux_prop_gluing_isHolderOn_rescale_gen z r hr Q hRes beta _ (hHol n)
    · obtain ⟨C, hC⟩ := aux_prop_gluing_bddAbove_rescale z r Q hRes _ (hBdd n)
      refine ⟨C, ?_⟩
      rintro v ⟨y, hy, rfl⟩
      rw [← hEq n y hy]
      exact hC ⟨y, hy, rfl⟩
  have hQuot (n : ℕ) : cellBoundaryQuotientNorm beta z r (phi n - b) ≤
      max 1 (r ^ beta) * cAlphaNorm beta Q (fun x => phi n x - B x) := by
    unfold cellBoundaryQuotientNorm
    rw [← aux_prop_gluing_quotientCBetaNorm_congr beta U _ _ (hEq n)]
    exact aux_prop_gluing_quotientNorm_le z r hr Q hRes beta _ (hHol n) (hBdd n)
  have hLe (n : ℕ) : |RL (phi n) - RL b| ≤ RL (phi n - b) := by
    have hleft := map_add_le_add RL b (phi n - b)
    have hright := map_add_le_add RL (phi n) (-(phi n - b))
    rw [show b + (phi n - b) = phi n by abel] at hleft
    rw [show phi n + -(phi n - b) = b by abel, map_neg_eq_map RL (phi n - b)] at hright
    rw [abs_le]
    constructor <;> linarith
  have hRL : Tendsto (fun n => RL (phi n)) atTop (𝓝 (RL b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlimit := hApprox.const_mul (Real.sqrt K * max 1 (r ^ beta))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa only [mul_zero] using hlimit)
    rw [Real.norm_eq_abs]
    calc
      |RL (phi n) - RL b| ≤ RL (phi n - b) := hLe n
      _ = Real.sqrt ((RL (phi n - b)) ^ 2) := (Real.sqrt_sq (apply_nonneg RL _)).symm
      _ ≤ Real.sqrt (K * cellBoundaryQuotientNorm beta z r (phi n - b) ^ 2) :=
        Real.sqrt_le_sqrt (hbound _ (hDiff n))
      _ = Real.sqrt K * cellBoundaryQuotientNorm beta z r (phi n - b) := by
        rw [Real.sqrt_mul hK, Real.sqrt_sq (aux_prop_gluing_quotientNorm_nonneg beta z r _)]
      _ ≤ (Real.sqrt K * max 1 (r ^ beta)) * cAlphaNorm beta Q (fun x => phi n x - B x) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hQuot n) (Real.sqrt_nonneg K)
  exact hRL.pow 2

/-- A finite boundary extension bank restricts to any sequence of cutoff indices. -/
theorem cutoff_boundary_trace_bank_reindex
    {d : ℕ}
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ)) (omega : BilateralField d)
    (J : in_J d) (C beta : ℝ) (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r)
    (h : aux_mfd_prop_gluing_bank M H (fun _ => omega) id J C beta z r hr)
    (seq : ℕ → ℕ) :
    aux_mfd_prop_gluing_bank M H (fun _ => omega) seq J C beta z r hr := by
  let U := fun n => J.Lam z r hr (cutoffPositiveCoefficient M H omega n z hr)
    z r ((beta - 1 / 2) / 4) 2
  have hRange : Set.range (U ∘ seq) ⊆ Set.range U := by
    rintro _ ⟨n, rfl⟩
    exact ⟨seq n, rfl⟩
  have hBdd : BddAbove (Set.range (U ∘ seq)) := h.1.mono hRange
  have hSup (n : ℕ) : U (seq n) ≤ sSup (Set.range (U ∘ seq)) :=
    le_csSup hBdd (Set.mem_range_self n)
  refine ⟨hBdd, ((h.2.2.1 (seq 0)).1).trans (hSup 0),
    fun n => ⟨(h.2.2.1 (seq n)).1, hSup n⟩, fun n => h.2.2.2 (seq n)⟩

/-- On one event, the squared response seminorm gives the attained boundary
minima for all Hölder traces of the chosen exponent on the actual limit form. -/
theorem holder_boundary_minimum_eq_seminorm_of_cutoff_convergence
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (beta alpha : ℝ) (hb : 1 / 2 < beta) (hba : beta < alpha) (ha : alpha < 1) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ (M : SubdiffusiveProcess.Model.GMCModel d), M.delta ≤ delta0 →
      ∀ (H : BilateralField d → C(SpatialCoordinates d, ℝ)), InfraredCharacterization M H →
      ∀ (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r), (∃ j : ℤ, r = (3 : ℝ) ^ j) →
      ∀ (RL : BilateralField d → Seminorm ℝ (SpatialCoordinates d → ℝ)),
      (∀ᵐ omega ∂(chaosSampleLaw M).toMeasure, ∃ K : ℝ, 0 < K ∧
        ∀ b, IsCellBoundaryClass beta z r b →
          (RL omega b) ^ 2 ≤ K * (cellBoundaryQuotientNorm beta z r b) ^ 2) →
      (∀ g : SpatialCoordinates d → ℝ, ContDiff ℝ ∞ g →
        TendstoInMeasure (chaosSampleLaw M).toMeasure
          (fun N omega => sInf (continuousBoundaryEnergies z r hr
            (cutoffPositiveCoefficient M H omega N z hr) g)) atTop
          (fun omega => (RL omega g) ^ 2)) →
      let hr3 : 0 < 3 * r := mul_pos zero_lt_three hr
      let U := centeredCube z (3 * r) hr3
      ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
        ∃ (G : DomainL2 U →L[ℝ] DomainL2 U)
          (E : SubdiffusiveProcess.DirichletForm
            (volume.restrict (U : Set (SpatialCoordinates d))))
          (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure E.toClosedForm),
          Tendsto (fun N => volumeResponseOperator
            (killedResponseSpace (aux_mfd_prop_as_forms_poincare hd z (3 * r) hr3))
            (cutoffPositiveCoefficient M H omega N z hr3)) atTop (𝓝 G) ∧
          (∀ v, E.energy v = limitFormEnergy G v) ∧
          (∃ K, SubdiffusiveProcess.DirichletForm.IsCoreOn E.toClosedForm
            (U : Set (SpatialCoordinates d)) K) ∧
          ∀ b : SpatialCoordinates d → ℝ,
            IsHolderOn alpha (frontier (centeredCube z r hr : Set (SpatialCoordinates d))) b →
            IsLeast (aux_thm_prop_boundary_energy_set U E.toClosedForm Gamma
              (centeredCube z r hr : Set (SpatialCoordinates d)) b) ((RL omega b) ^ 2) := by
  classical
  have : NeZero d := ⟨by omega⟩
  let t : ℝ := (d : ℝ) - (1 / 2)
  have ht : (d : ℝ) - 1 < t := by dsimp [t]; linarith
  have htd : t < d := by dsimp [t]; linarith
  have ha0 : 0 < alpha := by linarith only [hb, hba]
  obtain ⟨I, Pin, X, Sob, W, Cp, _, _, _, _, Interp, _, _, _, _,
    _, deltaResp, _, hdeltaResp, _, hResp⟩ := inputs_simultaneous d hd
  obtain ⟨deltaForm, hdeltaForm, hForm⟩ :=
    AuditExports.boundary_minimum_eq_common_form_of_cutoff_convergence d hd
  obtain ⟨deltaControls, hdeltaControls, hControls⟩ :=
    AuditExports.actual_controls_level_one d hd I Pin X W Cp Sob Interp t alpha ht htd ha0 ha
  obtain ⟨J, C, deltaBank, hC, hdeltaBank, hBank⟩ :=
    cutoff_boundary_trace_bank d hd beta ⟨hb, hba.trans ha⟩
  refine ⟨min deltaForm (min deltaControls (min deltaBank deltaResp)),
    lt_min hdeltaForm (lt_min hdeltaControls (lt_min hdeltaBank hdeltaResp)), ?_⟩
  intro M hM H hH z r hr htri RL hBound hConv hr3 U
  obtain ⟨hMForm, hM⟩ := le_min_iff.mp hM
  obtain ⟨hMControls, hM⟩ := le_min_iff.mp hM
  obtain ⟨hMBank, hMResp⟩ := le_min_iff.mp hM
  obtain ⟨Rm, Sreg, _, ⟨It⟩⟩ := hResp M M.shellPrefix.delta_pos hMResp
  obtain ⟨D, hD, f, _, hf, hDense⟩ := conv_represented_catalogue_sources d z (3 * r) hr3
  let : Countable D := hD
  let S := killedResponseSpace (centeredCube_killedPoincare z hr3)
  have hForms := hForm M hMForm H hH z r hr htri D f (fun i => (hf i).1)
    (fun i omega => (RL omega (f i)) ^ 2) (fun i => hConv (f i) (hf i).1)
  have hSelectedControls := hControls M Rm Sreg It H hH hMControls z (3 * r) hr3 S rfl id
  let Cell := OddGridIndex d (triadicHalf 1)
  let center (k : Option Cell) := match k with
    | none => z
    | some i => oddGridCenter z (3 * r) (triadicHalf 1) i
  have hSelectedBanks := hBank M hMBank H hH (Option Cell) center (fun _ => r)
    (fun _ => hr) (fun _ => htri)
  filter_upwards [hForms, hSelectedControls, hSelectedBanks, hBound] with omega hForms hControls hBanks hBound
  obtain ⟨G, E, Gamma, hG, hE, hCore, hMin⟩ := hForms
  obtain ⟨seq, hseq, ⟨A⟩, hCell⟩ := hControls
  obtain ⟨K, hK, hBound⟩ := hBound
  let GN n := volumeResponseOperator S (cutoffPositiveCoefficient M H omega (seq n) z hr3)
  have hGN := fun n v => volumeResponseOperator_apply S
    (cutoffPositiveCoefficient M H omega (seq n) z hr3) v
  have hGsub : Tendsto GN atTop (𝓝 G) := hG.comp hseq.tendsto_atTop
  have hBanksSub (k : Option Cell) :=
    cutoff_boundary_trace_bank_reindex M H omega J C beta (center k) r hr (hBanks k) seq
  refine ⟨G, E, Gamma, hG, hE, hCore, ?_⟩
  intro b hHolder
  obtain ⟨B, g, lam, hBb, hLeast, hHol, hBdd, hApprox, hLim⟩ :=
    holder_boundary_minimum_of_controlled_cutoffs d hd M H (fun _ => omega) seq
      z r hr hr3 S rfl t beta alpha ht htd hb hba ha J C hC (hBanksSub none)
      (fun k => hBanksSub (some k)) A hCell G GN hGN hGsub E hE hCore Gamma f
      (fun i => ⟨(hf i).1, (hf i).2.1, (hf i).2.2.1⟩) hDense b hHolder
  have hRL := boundary_seminorm_sq_tendsto_of_holder_approximation z r hr hr3
    beta (RL omega) K hK.le hBound (fun n => f (g n)) B b hBb hHol hBdd hApprox
  have heq : (RL omega b) ^ 2 = lam :=
    tendsto_nhds_unique (hRL.congr (fun n => hMin (g n))) hLim
  rwa [heq]

end SubdiffusiveProcess.Paper
