module

public import SubdiffusiveProcess.Paper.Support.B7cTraceTransports
public import SubdiffusiveProcess.Paper.inputs_simultaneous
public import SubdiffusiveProcess.Paper.lem_as_coarse
public import SubdiffusiveProcess.Paper.model_cube_trace_bound

@[expose] public section

/-! Finite cutoff boundary extension banks on countable families of cubes. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set TopologicalSpace SubdiffusiveProcess Homogenization
open SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal NNReal Topology BigOperators

noncomputable section
namespace SubdiffusiveProcess.Paper

/-- A single event supplies the finite extension bank on every cube in a fixed
countable family, for the original sample and every cutoff. -/
theorem cutoff_boundary_trace_bank
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (beta : ℝ) (hbeta : beta ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∃ (J : in_J d) (Cext delta0 : ℝ), 0 < Cext ∧ 0 < delta0 ∧
      ∀ (M : SubdiffusiveProcess.Model.GMCModel d), M.delta ≤ delta0 →
      ∀ (H : BilateralField d → C(SpatialCoordinates d, ℝ)),
        InfraredCharacterization M H →
      ∀ (I : Type) [Countable I] (z : I → SpatialCoordinates d) (r : I → ℝ)
        (hr : ∀ i, 0 < r i),
        (∀ i, ∃ k : ℤ, r i = (3 : ℝ) ^ k) →
      ∀ᵐ omega ∂(chaosSampleLaw M).toMeasure,
        ∀ i, aux_mfd_prop_gluing_bank M H (fun _ => omega) id J Cext beta
          (z i) (r i) (hr i) := by
  classical
  obtain ⟨J, Pc, Xc, Sf, W, Cp, D, hES, Step, Dbase, Interp, _, _, _, _, _,
    deltaResponses, _, hdeltaResponses, _, hResponses⟩ := inputs_simultaneous d hd
  obtain ⟨Cext, hCext, hExtension⟩ :=
    model_cube_trace_bound d hd J Xc Sf beta hbeta
  have hs : (beta - 1 / 2) / 4 ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by linarith [hbeta.1], by linarith [hbeta.2]⟩
  obtain ⟨deltaCoarse, hdeltaCoarse, hCoarse⟩ :=
    lem_as_coarse d hd J Pc Xc Sf W Cp D hES Step Dbase Interp
      ((beta - 1 / 2) / 4) beta hs hbeta
  refine ⟨J, Cext, min 1 (min deltaCoarse deltaResponses), hCext,
    lt_min zero_lt_one (lt_min hdeltaCoarse hdeltaResponses), ?_⟩
  intro M hM H hH I _ z r hr htri
  have hMone : M.delta ≤ 1 := hM.trans (min_le_left _ _)
  have hMcoarse : M.delta ≤ deltaCoarse :=
    hM.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hMresponse : M.delta ≤ deltaResponses :=
    hM.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Rm, Sreg, _, ⟨It⟩⟩ := hResponses M M.shellPrefix.delta_pos hMresponse
  have hfamily := fun i => hCoarse M Rm Sreg It H hH (le_min hMone hMcoarse)
    (z i) (r i) (hr i) (htri i)
  filter_upwards [ae_all_iff.mpr hfamily] with omega homega
  intro i
  obtain ⟨K, _, hK⟩ := homega i
  let Uq : ℕ → ℝ := fun n => J.Lam (z i) (r i) (hr i)
    (cutoffPositiveCoefficient M H omega n (z i) (hr i)) (z i) (r i)
      ((beta - 1 / 2) / 4) 2
  have hUpos (n : ℕ) : 0 < Uq n := J.Lam_pos _ _ _ _ _ _ _ _
  have hUle (n : ℕ) : Uq n ≤ K := by
    have h := (hK true).1 2 (Or.inr rfl) n
    change Uq n + (J.lam (z i) (r i) (hr i)
      (cutoffPositiveCoefficient M H omega n (z i) (hr i)) (z i) (r i)
        ((beta - 1 / 2) / 4) 2)⁻¹ ≤ K at h
    exact (le_add_of_nonneg_right (inv_nonneg.mpr (J.lam_pos _ _ _ _ _ _ _ _).le)).trans h
  have hBdd : BddAbove (Set.range Uq) := ⟨K, by rintro _ ⟨n, rfl⟩; exact hUle n⟩
  have hSup (n : ℕ) : Uq n ≤ sSup (Set.range Uq) :=
    le_csSup hBdd (Set.mem_range_self n)
  change BddAbove (Set.range Uq) ∧ 0 ≤ sSup (Set.range Uq) ∧
    (∀ n, 0 ≤ Uq n ∧ Uq n ≤ sSup (Set.range Uq)) ∧ _
  refine ⟨hBdd, (hUpos 0).le.trans (hSup 0), fun n => ⟨(hUpos n).le, hSup n⟩, ?_⟩
  intro n e he hc
  exact hExtension M H omega n (z i) (r i) (hr i) e he hc

end SubdiffusiveProcess.Paper
