module

public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundarySobolevDilation
public import SubdiffusiveProcess.Paper.energy_dilation_scaling
public import SubdiffusiveProcess.Sobolev.VolumeResponseOperator


@[expose] public section

/-! Scaling of the killed volume-response operator between padded cubes. -/

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal

set_option autoImplicit false

namespace SubdiffusiveProcess.Paper

/-- The coefficient bilinear form under affine dilation and coefficient scaling. -/
theorem sobolevCoefficientForm_dilation_scaled
    {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (c : ℝ)
    (a : PositiveCoefficient (centeredCube z (r * s) (mul_pos hr hs)))
    (b : PositiveCoefficient (centeredCube z' s hs))
    (v v' : SobolevData (centeredCube z (r * s) (mul_pos hr hs)))
    (w w' : SobolevData (centeredCube z' s hs))
    (ha : ∀ᵐ x ∂volume.restrict (centeredCube z' s hs : Set (SpatialCoordinates d)),
      a.val (cubeDilation z z' r x) = c * b.val x)
    (hgrad : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict
      (centeredCube z' s hs : Set (SpatialCoordinates d)),
      w.2 i x = r * v.2 i (cubeDilation z z' r x))
    (hgrad' : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict
      (centeredCube z' s hs : Set (SpatialCoordinates d)),
      w'.2 i x = r * v'.2 i (cubeDilation z z' r x)) :
    c * sobolevCoefficientForm b w w' =
      (r ^ 2 * (r ^ d)⁻¹) * sobolevCoefficientForm a v v' := by
  have hchange (f : SpatialCoordinates d → ℝ) :
      (∫ x in (centeredCube z' s hs : Set (SpatialCoordinates d)),
        f (cubeDilation z z' r x)) =
      (r ^ d)⁻¹ * ∫ x in (centeredCube z (r * s) (mul_pos hr hs) :
        Set (SpatialCoordinates d)), f x := by
    have h := integral_map_equiv
      (μ := volume.restrict (centeredCube z' s hs : Set (SpatialCoordinates d)))
      (e := cubeDilationEquiv z z' hr.ne') (f := f)
    change (∫ x, f x ∂(Measure.map (cubeDilation z z' r)
      (volume.restrict (centeredCube z' s hs : Set (SpatialCoordinates d))))) = _ at h
    rw [map_cubeDilation_restrict_scaled z z' hr hs, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr (pow_pos hr d)),
      smul_eq_mul] at h
    exact h.symm
  simp only [sobolevCoefficientForm, ContinuousLinearMap.bilinearComp_apply,
    weightedGradientForm_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, ← hchange, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ha, hgrad i, hgrad' i] with x hax hx hx'
  change c * (b.val x * (w.2 i x * w'.2 i x)) =
    r ^ 2 * (a.val (cubeDilation z z' r x) *
      (v.2 i (cubeDilation z z' r x) * v'.2 i (cubeDilation z z' r x)))
  rw [hax, hx, hx']
  ring

end SubdiffusiveProcess.Paper


open TopologicalSpace
open SubdiffusiveProcess

set_option autoImplicit false

namespace SubdiffusiveProcess.Paper

/-- Transport the weak volume-load equations through a correspondence of
variation spaces and a scaled L² inner product. -/
theorem volumeResponseOperator_eq_of_form_transport
    {d : ℕ} {Q Q' : Opens (SpatialCoordinates d)}
    (S : ResponseSpace Q) (S' : ResponseSpace Q')
    (a : PositiveCoefficient Q) (a' : PositiveCoefficient Q')
    (P : DomainL2 Q →L[ℝ] DomainL2 Q') (jac scale : ℝ)
    (R : S.space → S'.space → Prop)
    (hforward : ∀ u, ∃ u', R u u')
    (hbackward : ∀ u', ∃ u, R u u')
    (hval : ∀ u u', R u u' → P u.val.1 = u'.val.1)
    (hinner : ∀ f g, inner ℝ (P f) (P g) = jac * inner ℝ f g)
    (hform : ∀ u u' v v', R u u' → R v v' →
      responseForm S' a' u' v' = (scale * jac) * responseForm S a u v) :
    ∀ f, P (volumeResponseOperator S a f) =
      scale • volumeResponseOperator S' a' (P f) := by
  intro f
  let L := (sobolevVolumeLoad f).comp S.space.subtypeL
  let L' := (sobolevVolumeLoad (P f)).comp S'.space.subtypeL
  let u := responseSolution S a L
  obtain ⟨u', hu'⟩ := hforward u
  have heq : u' = responseSolution S' a' (scale • L') := by
    apply responseSolution_eq
    intro v'
    obtain ⟨v, hv⟩ := hbackward v'
    rw [hform u u' v v' hu' hv]
    have hsource := responseSolution_spec S a L v
    change responseForm S a u v = inner ℝ f v.val.1 at hsource
    change (scale * jac) * responseForm S a u v = scale * inner ℝ (P f) v'.val.1
    rw [hsource, ← hval v v' hv, hinner]
    ring
  rw [responseSolution_smul] at heq
  rw [volumeResponseOperator_apply, volumeResponseOperator_apply]
  have h := hval u u' hu'
  rw [heq] at h
  exact h

end SubdiffusiveProcess.Paper


namespace SubdiffusiveProcess.Paper

/-- The killed volume response scales under affine dilation and coefficient rescaling. -/
theorem volumeResponseOperator_padded_dilation
    {d : ℕ} (z : SpatialCoordinates d) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (h3 : (0 : ℝ) < 3)
    (S : ResponseSpace (centeredCube z (r * 3) (mul_pos hr h3)))
    (S' : ResponseSpace (centeredCube (0 : SpatialCoordinates d) 3 h3))
    (hS : S.space = killedSobolevGraph _) (hS' : S'.space = killedSobolevGraph _)
    (a : PositiveCoefficient (centeredCube z (r * 3) (mul_pos hr h3)))
    (b : PositiveCoefficient (centeredCube (0 : SpatialCoordinates d) 3 h3))
    (ha : ∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
      Set (SpatialCoordinates d)), a.val (cubeDilation z 0 r x) = c * b.val x)
    (f : DomainL2 (centeredCube z (r * 3) (mul_pos hr h3))) :
    cubeDilationL2Equiv z 0 hr h3 (volumeResponseOperator S a f) =
      (r ^ 2 / c) • volumeResponseOperator S' b (cubeDilationL2Equiv z 0 hr h3 f) := by
  let P := (cubeDilationL2Equiv z 0 hr h3).toContinuousLinearMap
  let R : S.space → S'.space → Prop := fun u u' =>
    (∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
      Set (SpatialCoordinates d)), u'.val.1 x = u.val.1 (cubeDilation z 0 r x)) ∧
    (∀ i : Fin d, ∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
      Set (SpatialCoordinates d)), u'.val.2 i x = r * u.val.2 i (cubeDilation z 0 r x))
  apply volumeResponseOperator_eq_of_form_transport S S' a b P (r ^ d)⁻¹ (r ^ 2 / c) R ?_ ?_ ?_ ?_ ?_ f
  · intro u
    let uk : killedSobolevGraph (centeredCube z (r * 3) (mul_pos hr h3)) :=
      ⟨u.val, by simpa only [← hS] using u.property⟩
    have hpull (t : ℝ) (ht : 0 < t) (ht_eq : t = 3 * r) :
      ∀ uk : killedSobolevGraph (centeredCube z t ht),
      ∃ v : killedSobolevGraph (centeredCube (0 : SpatialCoordinates d) 3 h3),
        (∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
          Set (SpatialCoordinates d)), v.val.1 x = uk.val.1 (cubeDilation z 0 r x)) ∧
        (∀ i : Fin d, ∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
          Set (SpatialCoordinates d)), v.val.2 i x = r * uk.val.2 i (cubeDilation z 0 r x)) := by
      subst t
      exact killed_sobolev_graph_padded_pullback d z r hr h3
    obtain ⟨v, hv, hg⟩ := hpull (r * 3) (mul_pos hr h3) (mul_comm r 3) uk
    have vm : v.val ∈ S'.space := by rw [hS']; exact v.property
    refine ⟨⟨v.val, vm⟩, ?_, ?_⟩
    · simpa only [uk] using hv
    · simpa only [uk] using hg
  · intro u'
    let uk : killedSobolevGraph (centeredCube (0 : SpatialCoordinates d) 3 h3) :=
      ⟨u'.val, by simpa only [← hS'] using u'.property⟩
    have hpush (t : ℝ) (ht : 0 < t) (ht_eq : t = 3 * r) :
      ∀ uk : killedSobolevGraph (centeredCube (0 : SpatialCoordinates d) 3 h3),
      ∃ v : killedSobolevGraph (centeredCube z t ht),
        (∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
          Set (SpatialCoordinates d)), uk.val.1 x = v.val.1 (cubeDilation z 0 r x)) ∧
        (∀ i : Fin d, ∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
          Set (SpatialCoordinates d)), uk.val.2 i x = r * v.val.2 i (cubeDilation z 0 r x)) := by
      subst t
      exact killed_sobolev_graph_padded_pushforward d z r hr h3
    obtain ⟨v, hv, hg⟩ := hpush (r * 3) (mul_pos hr h3) (mul_comm r 3) uk
    have vm : v.val ∈ S.space := by rw [hS]; exact v.property
    refine ⟨⟨v.val, vm⟩, ?_, ?_⟩
    · simpa only [uk] using hv
    · simpa only [uk] using hg
  · intro u u' hu
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_cubeDilationL2Equiv z 0 hr h3 u.val.1, hu.1] with x hx hy
    exact hx.trans hy.symm
  · intro f g
    exact inner_cubeDilationL2Equiv z 0 hr h3 f g
  · intro u u' v v' hu hv
    have h := sobolevCoefficientForm_dilation_scaled z (0 : SpatialCoordinates d) hr h3 c a b
      u.val v.val u'.val v'.val ha hu.2 hv.2
    change c * responseForm S' b u' v' = (r ^ 2 * (r ^ d)⁻¹) * responseForm S a u v at h
    have hc0 : c ≠ 0 := ne_of_gt hc
    field_simp at *
    nlinarith

end SubdiffusiveProcess.Paper

