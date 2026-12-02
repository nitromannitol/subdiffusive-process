module

public import SubdiffusiveProcess.Paper.lem_local_normalizations
public import SubdiffusiveProcess.Paper.inputs_simultaneous
public import SubdiffusiveProcess.Probability.InfraredCharacterizationExistence

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Positive limits of ratios of the cutoff homogenized coefficients. -/

open Filter MeasureTheory TopologicalSpace SubdiffusiveProcess
open SubdiffusiveProcess.CoarseGrainingVocab
open scoped Topology

namespace SubdiffusiveProcess.Paper

/-- Convert the ratios of the exponentially normalized coefficients to the
original homogenized-coefficient ratios. -/
theorem homogenized_coefficient_ratio_limit_of_normalized
    {d : ℕ} (M : SubdiffusiveProcess.Model.GMCModel d) (e : ℕ → ℝ)
    (hratios : ∀ k : ℕ, 0 < e k ∧
      Tendsto (fun N : ℕ =>
        (Real.exp ((((N - k : ℕ) : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) *
          ahom M (N - k)) /
        (Real.exp (((N : ℝ) + 1) * SubdiffusiveProcess.Model.tauSq M.P) *
          ahom M N)) atTop (𝓝 (e k))) :
    ∀ k : ℕ, 0 < Real.exp ((k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P) * e k ∧
      Tendsto (fun N : ℕ => ahom M (N - k) / ahom M N) atTop
        (𝓝 (Real.exp ((k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P) * e k)) := by
  let τ := SubdiffusiveProcess.Model.tauSq M.P
  let kap (N : ℕ) := Real.exp (((N : ℝ) + 1) * τ) * ahom M N
  intro k
  refine ⟨mul_pos (Real.exp_pos _) (hratios k).1, ?_⟩
  have hc : Tendsto (fun _ : ℕ => Real.exp ((k : ℝ) * τ)) atTop
      (𝓝 (Real.exp ((k : ℝ) * τ))) := tendsto_const_nhds
  have he : Tendsto (fun N : ℕ => kap (N - k) / kap N) atTop (𝓝 (e k)) :=
    (hratios k).2
  apply (hc.mul he).congr'
  filter_upwards [eventually_ge_atTop k] with N hNk
  have hτ : (k : ℝ) * τ + (((N - k : ℕ) : ℝ) + 1) * τ = ((N : ℝ) + 1) * τ := by
    rw [Nat.cast_sub hNk]
    ring
  have hExp : Real.exp ((k : ℝ) * τ) *
      (Real.exp ((((N - k : ℕ) : ℝ) + 1) * τ) / Real.exp (((N : ℝ) + 1) * τ)) = 1 := by
    rw [← mul_div_assoc, ← Real.exp_add, hτ, div_self (Real.exp_ne_zero _)]
  simp only [kap, mul_div_mul_comm, ← mul_assoc, hExp, one_mul]

/-- The deterministic ratio clause of Lemma `mfd:lem-local-normalizations`.
The coefficient ratio is expressed in the paper's normalization. -/
theorem positive_homogenized_coefficient_ratio_limit
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)] :
    ∃ delta0 : ℝ, 0 < delta0 ∧
    ∀ M : SubdiffusiveProcess.Model.GMCModel d, M.delta ≤ min 1 delta0 →
      ∃ rho : ℕ → ℝ, ∀ k : ℕ, 0 < rho k ∧
        Tendsto (fun N : ℕ => ahom M (N - k) / ahom M N) atTop (𝓝 (rho k)) := by
  classical
  obtain ⟨Jc, Pc, Xc, Sob, W, Cp, D, hES, Step, _, Interp, _, _, _,
    _, EM, deltaResponses, _, hdeltaResponses, _, hResponses⟩ := inputs_simultaneous d hd
  obtain ⟨deltaNorm, hdeltaNorm, hnorm⟩ :=
    lem_local_normalizations d hd Jc Pc Xc Sob W Cp D hES Step Interp EM
      (3 / 4) (by norm_num) (by norm_num)
  refine ⟨min deltaNorm deltaResponses, lt_min hdeltaNorm hdeltaResponses, ?_⟩
  intro M hM
  have hM' : M.delta ≤ min deltaNorm deltaResponses := hM.trans (min_le_right _ _)
  obtain ⟨Rm, Sreg, _, ⟨It⟩⟩ :=
    hResponses M M.shellPrefix.delta_pos (hM'.trans (min_le_right _ _))
  obtain ⟨H, hH⟩ := exists_infraredCharacterization hd M
  obtain ⟨e, _, hratios, _⟩ :=
    hnorm M Rm Sreg It H hH (le_min (hM.trans (min_le_left _ _))
      (hM'.trans (min_le_left _ _)))
  exact ⟨fun k => Real.exp ((k : ℝ) * SubdiffusiveProcess.Model.tauSq M.P) * e k,
    homogenized_coefficient_ratio_limit_of_normalized M e hratios⟩

end SubdiffusiveProcess.Paper
