module

public import SubdiffusiveProcess.Paper.lem_extension
public import SubdiffusiveProcess.Sobolev.BoundaryGrowthEnergy

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Scaling of the Dirichlet minimum for arbitrary Sobolev boundary data. -/

open MeasureTheory Set TopologicalSpace SubdiffusiveProcess
open SubdiffusiveProcess.EllipticRegularity
open scoped NNReal

namespace SubdiffusiveProcess.Paper

/-- Affine pullback from a cube of side `r` to the unit cube transforms the
Dirichlet minimum by the factor `r^(d-2)` for any `H¹` boundary representative. -/
theorem dirichletResponse_eq_mul_of_dilation
    {d : ℕ} [NeZero d] (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r)
    (a : PositiveCoefficient (centeredCube z r hr))
    (a₁ : PositiveCoefficient (centeredCube (0 : SpatialCoordinates d) 1 one_pos))
    (ha : ∀ᵐ x ∂volume.restrict
      (centeredCube (0 : SpatialCoordinates d) 1 one_pos : Set (SpatialCoordinates d)),
      a₁.val x = a.val (cubeDilation z 0 r x))
    (b : weakSobolevGraph (centeredCube z r hr))
    (b₁ : weakSobolevGraph (centeredCube (0 : SpatialCoordinates d) 1 one_pos))
    (hb : ∀ᵐ x ∂volume.restrict
      (centeredCube (0 : SpatialCoordinates d) 1 one_pos : Set (SpatialCoordinates d)),
      b₁.val.1 x = b.val.1 (cubeDilation z 0 r x)) :
    dirichletResponse (killedResponseSpace (centeredCube_killedPoincare z hr)) a b =
      r ^ ((d : ℝ) - 2) *
        dirichletResponse (killedResponseSpace (centeredCube_killedPoincare
          (0 : SpatialCoordinates d) one_pos)) a₁ b₁ := by
  let Q := centeredCube z r hr
  let Q₁ := centeredCube (0 : SpatialCoordinates d) 1 one_pos
  let S := killedResponseSpace (centeredCube_killedPoincare z hr)
  let S₁ := killedResponseSpace (centeredCube_killedPoincare (0 : SpatialCoordinates d) one_pos)
  have hEnergy (v : killedSobolevGraph Q) (v₁ : killedSobolevGraph Q₁)
      (hv : ∀ᵐ x ∂volume.restrict (Q₁ : Set (SpatialCoordinates d)),
        v₁.val.1 x = v.val.1 (cubeDilation z 0 r x)) :
      sobolevCoefficientForm a (b.val + v.val) (b.val + v.val) =
        r ^ ((d : ℝ) - 2) * sobolevCoefficientForm a₁ (b₁.val + v₁.val) (b₁.val + v₁.val) := by
    apply energy_dilation_scaling d z 0 r hr one_pos a a₁
    · exact (weakSobolevGraph Q).add_mem b.property (S.le_weak v.property)
    · exact (weakSobolevGraph Q₁).add_mem b₁.property (S₁.le_weak v₁.property)
    · exact ha
    · have hsum := (aux_lem_extension_ae_dilation_iff z hr one_pos _).mp
        (Lp.coeFn_add b.val.1 v.val.1)
      filter_upwards [Lp.coeFn_add b₁.val.1 v₁.val.1, hsum, hv, hb] with x h₁ h₂ hvar hdata
      change (b₁.val.1 + v₁.val.1) x = (b.val.1 + v.val.1) (cubeDilation z 0 r x)
      rw [h₁, h₂]
      exact congrArg₂ (· + ·) hdata hvar
  change dirichletResponse S a b = r ^ ((d : ℝ) - 2) * dirichletResponse S₁ a₁ b₁
  apply le_antisymm
  · let w₁ := responseSolution S₁ a₁ (boundaryCorrectionLoad S₁ a₁ b₁)
    obtain ⟨w, hw⟩ := aux_lem_extension_killed_pushforward z hr one_pos w₁
    exact ((dirichletResponse_isLeast S a b).2 (mem_range_self (w : S.space))).trans_eq
      (hEnergy w w₁ hw)
  · let w := responseSolution S a (boundaryCorrectionLoad S a b)
    obtain ⟨w₁, hw₁, _⟩ := aux_coercivity_dilation_killed_pullback d z r hr one_pos w
    exact (mul_le_mul_of_nonneg_left
      ((dirichletResponse_isLeast S₁ a₁ b₁).2 (mem_range_self (w₁ : S₁.space)))
      (Real.rpow_nonneg hr.le _)).trans_eq (hEnergy w w₁ hw₁).symm

end SubdiffusiveProcess.Paper
