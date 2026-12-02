module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.UniformActualModelCollar
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.UniformRepresentedTrace
public import SubdiffusiveProcess.Paper.lem_cutoffs
public import SubdiffusiveProcess.Paper.represented_estimates_actual_model
public import SubdiffusiveProcess.Paper.cutoffs_actual_model_estimates
public import SubdiffusiveProcess.Paper.in_cutoffs_actual_model_output
public import SubdiffusiveProcess.Paper.conv_represented_estimates_subcatalogue
public import SubdiffusiveProcess.Paper.conv_represented_joint_grids

@[expose] public section

/-! Simultaneous plateau and literal collar estimates for represented catalogues. -/

open Filter MeasureTheory Set TopologicalSpace Metric
open SubdiffusiveProcess Homogenization
open SubdiffusiveProcess.CoarseGrainingVocab
open scoped ENNReal NNReal BigOperators Topology ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace SubdiffusiveProcess.Paper



/-- The represented catalogue retaining full rational grid coverage and buffered collar profiles. -/
def aux_lem_cutoffs_literal_collar_catalogue (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (model : _root_.SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (envE envF : ℕ → Ω → BilateralField d)
    (z : ℕ → SpatialCoordinates d) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (Sspace : (i : ℕ) → ResponseSpace (centeredCube (z i) (r i) (hr i)))
    (NE NF : ℕ → ℕ) (alpha eta : ℝ)
    (E : _root_.SubdiffusiveProcess.Paper.in_J d) (beta0 t0 : ℝ)
    (z0 : SpatialCoordinates d) (R0 : ℝ) (orders : Finset ℝ) (Cgrad Ccollar : ℝ) : Prop :=
  ∃ (catalogResponse catalogConstant : ℕ → ℕ → BilateralField d → ℝ)
    (responseE responseF : ℕ → Ω → ℝ)
    (eventE eventF : Set Ω)
    (root : ℕ)
    (_hunitRoot : (centeredCube (0 : SpatialCoordinates d) 1 one_pos :
        Set (SpatialCoordinates d)) ⊆
      (centeredCube (z root) (r root) (hr root) : Set (SpatialCoordinates d)))
    (Dcat : ∀ i, Submodule ℚ
      (DomainL2 (centeredCube (z i) (r i) (hr i))))
    (hDcat : ∀ i, Countable (Dcat i))
    (fcat : ∀ i, Dcat i → SpatialCoordinates d → ℝ)
    (trace : ℕ → ℕ → SpatialCoordinates d → ℝ)
    (traceH1 : ∀ i, ℕ → Homogenization.H1Function
      (centeredCube (z i) (r i) (hr i) : Set (SpatialCoordinates d)))
    (usrcE usrcF : ∀ i, Dcat i → ℕ → Ω → (Sspace i).space)
    (srcRepE srcRepF : ∀ i, Dcat i → ℕ → Ω → SpatialCoordinates d → ℝ)
    (ucellE ucellF : ∀ i, ℕ → ℕ → Ω → Homogenization.H1Function
      (centeredCube (z i) (r i) (hr i) : Set (SpatialCoordinates d)))
    (Cext beta t : ℝ) (I : _root_.SubdiffusiveProcess.Paper.in_J d)
    (coercivityKey extensionKey lambdaKey : ℕ → ℕ)
    (sourceResponseKey sourceGrowthKey sourceHolderKey : ∀ i, Dcat i → ℕ)
    (cellResponseKey cellGrowthKey cellHolderKey : ℕ → ℕ → ℕ)
    (origin : ℕ → SpatialCoordinates d) (gridRoot gridKey : ℕ → ℕ),
    (I = E ∧ beta = beta0 ∧ t = t0) ∧
    (∀ (j : ℕ) (o : SpatialCoordinates d), (∀ i : Fin d, ∃ q : ℚ, o i = (q : ℝ)) →
      ∃ g : ℕ, gridRoot g = j ∧ origin g = o) ∧
    (∀ (j' : ℕ) (k : ℕ) (j : ℕ), ∃ h : ℕ,
      trace j h = bufferedCollarProfile d (z j') (r j') (r j' / (10 * (3 : ℝ) ^ k))) ∧
    letI : ∀ i, Countable (Dcat i) := hDcat
    (conv_represented_estimates d hd model H Ω P NE envE
      ℕ root z r hr Sspace Dcat fcat (fun _ => ℕ) trace traceH1
      usrcE srcRepE ucellE Cext beta alpha eta t {1} I
      ℕ (fun i n omega => catalogResponse i (NE n) (envE n omega)) responseE
      (fun i n omega => catalogConstant i (NE n) (envE n omega)) eventE
      coercivityKey extensionKey lambdaKey
      sourceResponseKey sourceGrowthKey sourceHolderKey
      cellResponseKey cellGrowthKey cellHolderKey ℕ origin gridRoot gridKey ∧
    conv_represented_estimates d hd model H Ω P NF envF
      ℕ root z r hr Sspace Dcat fcat (fun _ => ℕ) trace traceH1
      usrcF srcRepF ucellF Cext beta alpha eta t {1} I
      ℕ (fun i n omega => catalogResponse i (NF n) (envF n omega)) responseF
      (fun i n omega => catalogConstant i (NF n) (envF n omega)) eventF
      coercivityKey extensionKey lambdaKey
      sourceResponseKey sourceGrowthKey sourceHolderKey
      cellResponseKey cellGrowthKey cellHolderKey ℕ origin gridRoot gridKey) ∧
    ∀ jTarget : ℕ, z jTarget = z0 → r jTarget = R0 →
      let Q := fun j => (centeredCube (z j) (r j) (hr j) : Set (SpatialCoordinates d))
      let Small := {j : ℕ // Q j ⊆ Q jTarget}
      in_cutoffs_actual_model_output d model H Ω P NE envE Small ⟨jTarget, subset_rfl⟩
        (fun j => z j.val) (fun j => r j.val) (fun j => hr j.val)
        (fun j => Sspace j.val) (fun _ => ℕ) (fun j => trace j.val)
        (fun j => traceH1 j.val) alpha eta t Cgrad 1 orders eventE ∧
      literal_collar_output_at d model H Ω P NE envE Small ⟨jTarget, subset_rfl⟩
        (fun j => z j.val) (fun j => r j.val) (fun j => hr j.val)
        (Sspace jTarget) ℕ (fun i n omega => catalogConstant i (NE n) (envE n omega))
        eventE (fun j => extensionKey j.val) (fun j => lambdaKey j.val) eta orders Cgrad Ccollar ∧
      in_cutoffs_actual_model_output d model H Ω P NF envF Small ⟨jTarget, subset_rfl⟩
        (fun j => z j.val) (fun j => r j.val) (fun j => hr j.val)
        (fun j => Sspace j.val) (fun _ => ℕ) (fun j => trace j.val)
        (fun j => traceH1 j.val) alpha eta t Cgrad 1 orders eventF ∧
      literal_collar_output_at d model H Ω P NF envF Small ⟨jTarget, subset_rfl⟩
        (fun j => z j.val) (fun j => r j.val) (fun j => hr j.val)
        (Sspace jTarget) ℕ (fun i n omega => catalogConstant i (NF n) (envF n omega))
        eventF (fun j => extensionKey j.val) (fun j => lambdaKey j.val) eta orders Cgrad Ccollar


/-- The represented catalogue carries both cutoff outputs on each target. -/
theorem mfd_lem_cutoffs_literal_collar
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (E : _root_.SubdiffusiveProcess.Paper.in_J d)
    (Z : ℕ → SpatialCoordinates d) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    (Sspace : ∀ i, ResponseSpace (centeredCube (Z i) (R i) (hR i)))
    (hS : ∀ i, (Sspace i).space = killedSobolevGraph (centeredCube (Z i) (R i) (hR i)))
    (hrat : ∀ i, (∀ c : Fin d, ∃ q : ℚ, Z i c = (q : ℝ)) ∧ ∃ m : ℤ, R i = (3 : ℝ) ^ m)
    (hfamily : conv_represented_root_family d Z R hR) (jTarget : ℕ)
    (beta alpha eta t : ℝ)
    (hbeta : 1 / 2 < beta) (hbetaalpha : beta < alpha)
    (halpha : alpha < 1) (heta : 0 < eta)
    (htlow : (d : ℝ) - 1 < t) (htupper : t < (d : ℝ))
    (hetaalpha : 1 + eta < 2 * alpha)
    (orders : Finset ℝ) (horders : ∀ p ∈ orders, 0 < p)
    (Cgrad : ℝ) (hCgrad : 0 < Cgrad) :
    ∃ Ccollar : ℝ, 0 < Ccollar ∧
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ M : _root_.SubdiffusiveProcess.Model.GMCModel d, M.delta ≤ delta0 →
        (∃ H : BilateralField d → C(SpatialCoordinates d, ℝ), InfraredCharacterization M H) ∧
        ∀ H : BilateralField d → C(SpatialCoordinates d, ℝ), InfraredCharacterization M H →
        ∀ NE NF : ℕ → ℕ, StrictMono NE → StrictMono NF →
        ∃ seq : ℕ → ℕ, StrictMono seq ∧
          ∃ (Ωh : Type) (_ : MeasurableSpace Ωh) (Ph : Measure Ωh) (_ : IsProbabilityMeasure Ph)
            (field : Ωh → BilateralField d) (env : ℕ → Ωh → BilateralField d)
            (GNE GNF : (i : ℕ) → ℕ → Ωh →
              DomainL2 (centeredCube (Z i) (R i) (hR i)) →L[ℝ]
                DomainL2 (centeredCube (Z i) (R i) (hR i)))
            (GE GF : (i : ℕ) → Ωh →
              DomainL2 (centeredCube (Z i) (R i) (hR i)) →L[ℝ]
                DomainL2 (centeredCube (Z i) (R i) (hR i))),
            conv_represented_joint_grids d hd M H Ωh Ph field env env Z R hR Sspace
              GNE GNF GE GF (fun n => NE (seq n)) (fun n => NF (seq n)) alpha eta E beta t ∧
            aux_conv_represented_env_interface_bounds d hd M H Ωh Ph env env Z R hR Sspace GE GF
              (fun n => NE (seq n)) (fun n => NF (seq n)) ∧
            ∀ k : ℕ, ∃ e : ℕ → ℕ, (∀ i ≤ k, ∃ j, e j = i) ∧
              aux_lem_cutoffs_literal_collar_catalogue d hd M H Ωh Ph env env
                (Z ∘ e) (R ∘ e) (fun j => hR (e j)) (fun j => Sspace (e j))
                (fun n => NE (seq n)) (fun n => NF (seq n)) alpha eta E beta t
                (Z jTarget) (R jTarget) orders Cgrad Ccollar :=
by
  classical
  have ha0 : 0 < alpha := by linarith
  obtain ⟨_, _, hEveryChart⟩ := represented_estimates_actual_model d hd alpha eta beta t
    htlow htupper ha0 halpha heta hetaalpha hbeta hbetaalpha
  obtain ⟨δB, hδB, hB⟩ := hEveryChart E
  obtain ⟨δC, hδC, hC⟩ := cutoffs_actual_model_estimates d hd
    (Z jTarget) (R jTarget) (hR jTarget) beta alpha eta t hbeta hbetaalpha halpha heta
    htlow htupper hetaalpha orders horders E Cgrad hCgrad
  obtain ⟨_, _, _, Sob, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    inputs_simultaneous d hd
  let X : in_extension d hd E := Classical.choice (inputs_extension_witness d hd E)
  obtain ⟨Ctrace, hCtrace, htrace⟩ := conv_represented_estimates_uniform_extension
    d hd E X Sob beta ⟨hbeta, hbetaalpha.trans halpha⟩
  obtain ⟨Ccollar, hCcollar, δL, hδL, hL⟩ :=
    cutoffs_actual_model_literal_collar_uniform d hd
      (Z jTarget) (R jTarget) (hR jTarget) beta alpha eta t hbeta hbetaalpha halpha heta
      htlow htupper hetaalpha orders horders E Cgrad hCgrad Ctrace hCtrace
  refine ⟨Ccollar, hCcollar, min (min δB δC) δL, lt_min (lt_min hδB hδC) hδL, ?_⟩
  intro M hM
  have hMBC := hM.trans (min_le_left _ _)
  have hMB := hMBC.trans (min_le_left _ _)
  have hMC := hMBC.trans (min_le_right _ _)
  have hML := hM.trans (min_le_right _ _)
  refine ⟨(hB M hMB).1, ?_⟩
  intro H hH NE NF hNE hNF
  obtain ⟨seq, hseq, Ωh, mΩh, Ph, hPh, field, env, GNE, GNF, GE, GF, hjoint, hbounds⟩ :=
    (hB M hMB).2 H hH Z R hR Sspace hS hrat hfamily NE NF hNE hNF
  let : MeasurableSpace Ωh := mΩh
  let : IsProbabilityMeasure Ph := hPh
  refine ⟨seq, hseq, Ωh, mΩh, Ph, hPh, field, env, GNE, GNF, GE, GF, hjoint, hbounds, ?_⟩
  intro k
  obtain ⟨e, he, hcat⟩ := hjoint.2 k
  refine ⟨e, he, ?_⟩
  rcases hcat with ⟨catalogResponse, catalogConstant, responseE, responseF, eventE, eventF,
    root, hunitRoot, Dcat, hDcat, fcat, trace, traceH1, usrcE, usrcF, srcRepE, srcRepF,
    ucellE, ucellF, Cext, beta', t', I, coercivityKey, extensionKey, lambdaKey,
    sourceResponseKey, sourceGrowthKey, sourceHolderKey, cellResponseKey, cellGrowthKey,
    cellHolderKey, origin, gridRoot, gridKey, hI, hGridCoverage, hCollarTraces, hrepE, hrepF⟩
  rcases hI with ⟨hI, hbeta', ht'⟩
  subst I
  subst beta'
  subst t'
  let : ∀ i, Countable (Dcat i) := hDcat
  have hrepETrace := htrace M H Ωh Ph (fun n => NE (seq n)) env ℕ root
    (Z ∘ e) (R ∘ e) (fun i => hR (e i)) (fun i => Sspace (e i)) Dcat fcat
    (fun _ => ℕ) trace traceH1 usrcE srcRepE ucellE Cext alpha eta t {1}
    ℕ (fun i n om => catalogResponse i (NE (seq n)) (env n om)) responseE
    (fun i n om => catalogConstant i (NE (seq n)) (env n om)) eventE
    coercivityKey extensionKey lambdaKey sourceResponseKey sourceGrowthKey sourceHolderKey
    cellResponseKey cellGrowthKey cellHolderKey ℕ origin gridRoot gridKey hrepE
  have hrepFTrace := htrace M H Ωh Ph (fun n => NF (seq n)) env ℕ root
    (Z ∘ e) (R ∘ e) (fun i => hR (e i)) (fun i => Sspace (e i)) Dcat fcat
    (fun _ => ℕ) trace traceH1 usrcF srcRepF ucellF Cext alpha eta t {1}
    ℕ (fun i n om => catalogResponse i (NF (seq n)) (env n om)) responseF
    (fun i n om => catalogConstant i (NF (seq n)) (env n om)) eventF
    coercivityKey extensionKey lambdaKey sourceResponseKey sourceGrowthKey sourceHolderKey
    cellResponseKey cellGrowthKey cellHolderKey ℕ origin gridRoot gridKey hrepF
  refine ⟨catalogResponse, catalogConstant, responseE, responseF, eventE, eventF, root,
    hunitRoot, Dcat, hDcat, fcat, trace, traceH1, usrcE, usrcF, srcRepE, srcRepF, ucellE,
    ucellF, Ctrace, beta, t, E, coercivityKey, extensionKey, lambdaKey, sourceResponseKey,
    sourceGrowthKey, sourceHolderKey, cellResponseKey, cellGrowthKey, cellHolderKey, origin,
    gridRoot, gridKey, ⟨rfl, rfl, rfl⟩, hGridCoverage, hCollarTraces, ⟨hrepETrace, hrepFTrace⟩, ?_⟩
  intro j hzj hrj Q Small
  let : ∀ i : Small, Countable (Dcat i.val) := fun i => hDcat i.val
  have hsubE := conv_represented_estimates_subcatalogue d hd M H Ctrace beta alpha eta t {1}
    Ωh Ph (fun n => NE (seq n)) env ℕ root (Z ∘ e) (R ∘ e) (fun i => hR (e i))
    (fun i => Sspace (e i)) Dcat fcat (fun _ => ℕ) trace traceH1 usrcE srcRepE ucellE E
    ℕ (fun i n om => catalogResponse i (NE (seq n)) (env n om)) responseE
    (fun i n om => catalogConstant i (NE (seq n)) (env n om)) eventE coercivityKey extensionKey
    lambdaKey sourceResponseKey sourceGrowthKey sourceHolderKey cellResponseKey cellGrowthKey
    cellHolderKey ℕ origin gridRoot gridKey hrepETrace j
  have hsubF := conv_represented_estimates_subcatalogue d hd M H Ctrace beta alpha eta t {1}
    Ωh Ph (fun n => NF (seq n)) env ℕ root (Z ∘ e) (R ∘ e) (fun i => hR (e i))
    (fun i => Sspace (e i)) Dcat fcat (fun _ => ℕ) trace traceH1 usrcF srcRepF ucellF E
    ℕ (fun i n om => catalogResponse i (NF (seq n)) (env n om)) responseF
    (fun i n om => catalogConstant i (NF (seq n)) (env n om)) eventF coercivityKey extensionKey
    lambdaKey sourceResponseKey sourceGrowthKey sourceHolderKey cellResponseKey cellGrowthKey
    cellHolderKey ℕ origin gridRoot gridKey hrepFTrace j
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @hC M H hMC Ctrace Ωh mΩh Ph hPh (fun n => NE (seq n)) env Small inferInstance inferInstance ⟨j, subset_rfl⟩
      (fun i => Z (e i.val)) (fun i => R (e i.val)) (fun i => hR (e i.val))
      (fun i => Sspace (e i.val)) (fun i => Dcat i.val) (fun i => hDcat i.val) (fun i => fcat i.val)
      (fun _ => ℕ) (fun _ => inferInstance) (fun i => trace i.val) (fun i => traceH1 i.val)
      (fun i => usrcE i.val) (fun i => srcRepE i.val) (fun i => ucellE i.val)
      ℕ inferInstance (fun i n om => catalogResponse i (NE (seq n)) (env n om)) responseE
      (fun i n om => catalogConstant i (NE (seq n)) (env n om)) eventE
      (fun i => coercivityKey i.val) (fun i => extensionKey i.val) (fun i => lambdaKey i.val)
      (fun i => sourceResponseKey i.val) (fun i => sourceGrowthKey i.val)
      (fun i => sourceHolderKey i.val) (fun i => cellResponseKey i.val)
      (fun i => cellGrowthKey i.val) (fun i => cellHolderKey i.val)
      {g : ℕ // Q (gridRoot g) ⊆ Q j} inferInstance (fun g => origin g.val)
      (fun g => ⟨gridRoot g.val, g.property⟩) (fun g => gridKey g.val) hzj hrj hsubE
  · exact @hL M H hML Ωh mΩh Ph hPh (fun n => NE (seq n)) env Small inferInstance inferInstance ⟨j, subset_rfl⟩
      (fun i => Z (e i.val)) (fun i => R (e i.val)) (fun i => hR (e i.val))
      (fun i => Sspace (e i.val)) (fun i => Dcat i.val) (fun i => hDcat i.val) (fun i => fcat i.val)
      (fun _ => ℕ) (fun _ => inferInstance) (fun i => trace i.val) (fun i => traceH1 i.val)
      (fun i => usrcE i.val) (fun i => srcRepE i.val) (fun i => ucellE i.val)
      ℕ inferInstance (fun i n om => catalogResponse i (NE (seq n)) (env n om)) responseE
      (fun i n om => catalogConstant i (NE (seq n)) (env n om)) eventE
      (fun i => coercivityKey i.val) (fun i => extensionKey i.val) (fun i => lambdaKey i.val)
      (fun i => sourceResponseKey i.val) (fun i => sourceGrowthKey i.val)
      (fun i => sourceHolderKey i.val) (fun i => cellResponseKey i.val)
      (fun i => cellGrowthKey i.val) (fun i => cellHolderKey i.val)
      {g : ℕ // Q (gridRoot g) ⊆ Q j} inferInstance (fun g => origin g.val)
      (fun g => ⟨gridRoot g.val, g.property⟩) (fun g => gridKey g.val) hzj hrj hsubE
  · exact @hC M H hMC Ctrace Ωh mΩh Ph hPh (fun n => NF (seq n)) env Small inferInstance inferInstance ⟨j, subset_rfl⟩
      (fun i => Z (e i.val)) (fun i => R (e i.val)) (fun i => hR (e i.val))
      (fun i => Sspace (e i.val)) (fun i => Dcat i.val) (fun i => hDcat i.val) (fun i => fcat i.val)
      (fun _ => ℕ) (fun _ => inferInstance) (fun i => trace i.val) (fun i => traceH1 i.val)
      (fun i => usrcF i.val) (fun i => srcRepF i.val) (fun i => ucellF i.val)
      ℕ inferInstance (fun i n om => catalogResponse i (NF (seq n)) (env n om)) responseF
      (fun i n om => catalogConstant i (NF (seq n)) (env n om)) eventF
      (fun i => coercivityKey i.val) (fun i => extensionKey i.val) (fun i => lambdaKey i.val)
      (fun i => sourceResponseKey i.val) (fun i => sourceGrowthKey i.val)
      (fun i => sourceHolderKey i.val) (fun i => cellResponseKey i.val)
      (fun i => cellGrowthKey i.val) (fun i => cellHolderKey i.val)
      {g : ℕ // Q (gridRoot g) ⊆ Q j} inferInstance (fun g => origin g.val)
      (fun g => ⟨gridRoot g.val, g.property⟩) (fun g => gridKey g.val) hzj hrj hsubF

  · exact @hL M H hML Ωh mΩh Ph hPh (fun n => NF (seq n)) env Small inferInstance inferInstance ⟨j, subset_rfl⟩
      (fun i => Z (e i.val)) (fun i => R (e i.val)) (fun i => hR (e i.val))
      (fun i => Sspace (e i.val)) (fun i => Dcat i.val) (fun i => hDcat i.val) (fun i => fcat i.val)
      (fun _ => ℕ) (fun _ => inferInstance) (fun i => trace i.val) (fun i => traceH1 i.val)
      (fun i => usrcF i.val) (fun i => srcRepF i.val) (fun i => ucellF i.val)
      ℕ inferInstance (fun i n om => catalogResponse i (NF (seq n)) (env n om)) responseF
      (fun i n om => catalogConstant i (NF (seq n)) (env n om)) eventF
      (fun i => coercivityKey i.val) (fun i => extensionKey i.val) (fun i => lambdaKey i.val)
      (fun i => sourceResponseKey i.val) (fun i => sourceGrowthKey i.val)
      (fun i => sourceHolderKey i.val) (fun i => cellResponseKey i.val)
      (fun i => cellGrowthKey i.val) (fun i => cellHolderKey i.val)
      {g : ℕ // Q (gridRoot g) ⊆ Q j} inferInstance (fun g => origin g.val)
      (fun g => ⟨gridRoot g.val, g.property⟩) (fun g => gridKey g.val) hzj hrj hsubF


end SubdiffusiveProcess.Paper
