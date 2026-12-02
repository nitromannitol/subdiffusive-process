module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.JointLiteralCollar
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.S08
public import SubdiffusiveProcess.Paper.RootedTargetCatalogue

@[expose] public section

/-! Harmonic cutoff estimates on a prescribed rational triadic cube. -/

open Filter MeasureTheory Set TopologicalSpace Metric
open SubdiffusiveProcess Homogenization _root_.SubdiffusiveProcess.Paper
open SubdiffusiveProcess.CoarseGrainingVocab
open scoped ENNReal NNReal BigOperators Topology ContDiff

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace SubdiffusiveProcess.AuditExports

/-- Harmonic cutoffs on a prescribed rational triadic cube. The represented
catalogue supplies the plateau clauses and the two-term collar estimate on
each cutoff sequence. -/
theorem rooted_harmonic_cutoff_clauses
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (target : SpatialCoordinates d) (side : ℝ) (hside : 0 < side)
    (htarget : ∀ c : Fin d, ∃ q : ℚ, target c = (q : ℝ))
    (htriadic : ∃ m : ℤ, side = (3 : ℝ) ^ m)
    (beta alpha eta t : ℝ)
    (hbeta : 1 / 2 < beta) (hbetaalpha : beta < alpha)
    (halpha : alpha < 1) (heta : 0 < eta)
    (htlow : (d : ℝ) - 1 < t) (htupper : t < (d : ℝ))
    (hetaalpha : 1 + eta < 2 * alpha)
    (orders : Finset ℝ) (horders : ∀ p ∈ orders, 0 < p)
    (Cgrad : ℝ) (hCgrad : 0 < Cgrad) :
    let E := Classical.choice (inputs_J_witness d hd)
    ∃ (Z : ℕ → SpatialCoordinates d) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
      (jTarget : ℕ), Z jTarget = target ∧ R jTarget = side ∧
      (∀ i, (∀ c : Fin d, ∃ q : ℚ, Z i c = (q : ℝ)) ∧
        ∃ m : ℤ, R i = (3 : ℝ) ^ m) ∧
      conv_represented_root_family d Z R hR ∧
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
              conv_represented_joint_grids d hd M H Ωh Ph field env env Z R hR (cutoffResponseSpaces d hd Z R hR)
                GNE GNF GE GF (fun n => NE (seq n)) (fun n => NF (seq n)) alpha eta E beta t ∧
              aux_conv_represented_env_interface_bounds d hd M H Ωh Ph env env Z R hR
                (cutoffResponseSpaces d hd Z R hR) GE GF
                (fun n => NE (seq n)) (fun n => NF (seq n)) ∧
              ∀ k : ℕ, ∃ e : ℕ → ℕ, (∀ i ≤ k, ∃ j, e j = i) ∧
                (jTarget ≤ k → ∃ j, (Z ∘ e) j = target ∧ (R ∘ e) j = side) ∧
                aux_lem_cutoffs_literal_collar_catalogue d hd M H Ωh Ph env env
                  (Z ∘ e) (R ∘ e) (fun j => hR (e j)) (fun j => cutoffResponseSpaces d hd Z R hR (e j))
                  (fun n => NE (seq n)) (fun n => NF (seq n)) alpha eta E beta t
                  target side orders Cgrad Ccollar := by
  classical
  let E := Classical.choice (inputs_J_witness d hd)
  obtain ⟨Z, R, hR, hrat, hfamily, jTarget, hz, hr⟩ :=
    exists_rooted_target_catalogue d target side hside htarget htriadic
  refine ⟨Z, R, hR, jTarget, hz, hr, hrat, hfamily, ?_⟩
  obtain ⟨Ccollar, hCcollar, delta0, hd0, hM⟩ := mfd_lem_cutoffs_literal_collar d hd E Z R hR
    (cutoffResponseSpaces d hd Z R hR) (fun _ => rfl) hrat hfamily jTarget
    beta alpha eta t hbeta hbetaalpha halpha heta htlow htupper hetaalpha
    orders horders Cgrad hCgrad
  refine ⟨Ccollar, hCcollar, delta0, hd0, fun M hMd => ⟨(hM M hMd).1, ?_⟩⟩
  intro H hH NE NF hNE hNF
  obtain ⟨seq, hseq, Ωh, mΩh, Ph, hPh, field, env, GNE, GNF, GE, GF, hjoint, hbounds, hcat⟩ :=
    (hM M hMd).2 H hH NE NF hNE hNF
  refine ⟨seq, hseq, Ωh, mΩh, Ph, hPh, field, env, GNE, GNF, GE, GF, hjoint, hbounds, ?_⟩
  intro k
  obtain ⟨e, he, hcut⟩ := hcat k
  refine ⟨e, he, ?_, by simpa only [hz, hr] using hcut⟩
  intro hj
  obtain ⟨j, hj'⟩ := he jTarget hj
  exact ⟨j, by simpa only [Function.comp_apply, hj'] using hz,
    by simpa only [Function.comp_apply, hj'] using hr⟩

end SubdiffusiveProcess.AuditExports
