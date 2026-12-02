module

public import SubdiffusiveProcess.Paper.coercivity_dilation
public import SubdiffusiveProcess.Paper.Foundations.AuditExports.BoundaryAffineL2

@[expose] public section

/-! Affine transport of killed Sobolev variations on the two padded cubes. -/

open MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal NNReal BigOperators ContDiff Pointwise
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace SubdiffusiveProcess.Paper

/-- Pull back killed Sobolev data by the affine map between the two padded cubes. -/
theorem killed_sobolev_graph_padded_pullback
    (d : ℕ) (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r)
    (h3 : (0 : ℝ) < 3)
    (v : killedSobolevGraph (centeredCube z (3 * r) (mul_pos h3 hr))) :
    ∃ w : killedSobolevGraph (centeredCube (0 : SpatialCoordinates d) 3 h3),
      (∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
        Set (SpatialCoordinates d)),
        (w : SobolevData (centeredCube (0 : SpatialCoordinates d) 3 h3)).1 x =
          (v : SobolevData (centeredCube z (3 * r) (mul_pos h3 hr))).1 (cubeDilation z 0 r x)) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
        Set (SpatialCoordinates d)),
        ((w : SobolevData (centeredCube (0 : SpatialCoordinates d) 3 h3)).2 i :
          SpatialCoordinates d → ℝ) x =
          r * ((v : SobolevData (centeredCube z (3 * r) (mul_pos h3 hr))).2 i : SpatialCoordinates d → ℝ)
            (cubeDilation z 0 r x)) := by
  obtain ⟨u, hu_val, hu_grad⟩ :=
    SubdiffusiveProcess.exists_nativeH10Function_of_killedSobolevGraph v
  have hgeom := aux_coercivity_dilation_cube_geometry d z (3 * r) (mul_pos h3 hr) one_pos
  have htranslate : (centeredCube z (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) =
      Homogenization.translateSet z
        (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) :=
    hgeom.1
  have hscale : (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) =
      r • (centeredCube (0 : SpatialCoordinates d) 3 h3 : Set (SpatialCoordinates d)) :=
    by
      change Metric.ball (0 : SpatialCoordinates d) ((3 * r) / 2) =
        r • Metric.ball (0 : SpatialCoordinates d) (3 / 2)
      rw [_root_.smul_ball hr.ne']
      simp [abs_of_pos hr]
      ring_nf
  let uT : Homogenization.H10Function
      (Homogenization.translateSet z
        (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d))) :=
    htranslate ▸ u
  have huT_val : uT.toH1Function.toFun = u.toH1Function.toFun := by
    exact aux_coercivity_dilation_h10_cast_toFun htranslate u
  have huT_grad : uT.toH1Function.grad = u.toH1Function.grad := by
    exact aux_coercivity_dilation_h10_cast_grad htranslate u
  let u0 : Homogenization.H10Function
      (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) :=
    Homogenization.H10Function.untranslate z uT
  have hu0_val (x : SpatialCoordinates d) :
      u0.toH1Function.toFun x = uT.toH1Function.toFun (x + z) := by
    simp [u0, Homogenization.H10Function.untranslate_toH1Function,
      Homogenization.H1Function.untranslate_toFun]
  have hu0_grad (x : SpatialCoordinates d) :
      u0.toH1Function.grad x = uT.toH1Function.grad (x + z) := by
    simp [u0, Homogenization.H10Function.untranslate_toH1Function,
      Homogenization.H1Function.untranslate_grad]
  let uS : Homogenization.H10Function
      (r • (centeredCube (0 : SpatialCoordinates d) 3 h3 : Set (SpatialCoordinates d))) :=
    hscale ▸ u0
  have huS_val : uS.toH1Function.toFun = u0.toH1Function.toFun := by
    exact aux_coercivity_dilation_h10_cast_toFun hscale u0
  have huS_grad : uS.toH1Function.grad = u0.toH1Function.grad := by
    exact aux_coercivity_dilation_h10_cast_grad hscale u0
  let u1 : Homogenization.H10Function
      (centeredCube (0 : SpatialCoordinates d) 3 h3 : Set (SpatialCoordinates d)) :=
    Homogenization.H10Function.unscale hr uS
  obtain ⟨w, hw_val, hw_grad⟩ :=
    _root_.SubdiffusiveProcess.EllipticRegularity.exists_killedSobolevGraph_of_nativeH10 u1
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [hw_val] with x hx
    rw [hx]
    have hux : (u1 : SpatialCoordinates d → ℝ) x =
        (v : SobolevData (centeredCube z (3 * r) (mul_pos h3 hr))).1 (cubeDilation z 0 r x) := by
      rw [Homogenization.H10Function.unscale_toH1Function,
        Homogenization.H1Function.unscale_toFun]
      rw [huS_val, hu0_val, huT_val]
      rw [hu_val]
      congr 1
      funext i
      simp [cubeDilation, Pi.smul_apply, smul_eq_mul]
      ring
    exact hux
  · intro i
    filter_upwards [hw_grad i] with x hx
    rw [hx]
    have hgradx : (u1.toH1Function.grad x) i =
        r * ((v : SobolevData (centeredCube z (3 * r) (mul_pos h3 hr))).2 i :
          SpatialCoordinates d → ℝ) (cubeDilation z 0 r x) := by
      rw [Homogenization.H10Function.unscale_toH1Function,
        Homogenization.H1Function.unscale_grad, Pi.smul_apply, smul_eq_mul]
      rw [huS_grad, hu0_grad, huT_grad]
      rw [hu_grad]
      congr 2
      funext j
      simp [cubeDilation, Pi.smul_apply, smul_eq_mul]
      ring
    exact hgradx


/-- Push killed Sobolev data to the translated and dilated padded cube. -/
theorem killed_sobolev_graph_padded_pushforward
    (d : ℕ) (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r)
    (h3 : (0 : ℝ) < 3)
    (w : killedSobolevGraph (centeredCube (0 : SpatialCoordinates d) 3 h3)) :
    ∃ v : killedSobolevGraph (centeredCube z (3 * r) (mul_pos h3 hr)),
      (∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
        Set (SpatialCoordinates d)),
        (w : SobolevData (centeredCube (0 : SpatialCoordinates d) 3 h3)).1 x =
          (v : SobolevData (centeredCube z (3 * r) (mul_pos h3 hr))).1 (cubeDilation z 0 r x)) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict (centeredCube (0 : SpatialCoordinates d) 3 h3 :
        Set (SpatialCoordinates d)),
        ((w : SobolevData (centeredCube (0 : SpatialCoordinates d) 3 h3)).2 i :
          SpatialCoordinates d → ℝ) x =
          r * ((v : SobolevData (centeredCube z (3 * r) (mul_pos h3 hr))).2 i : SpatialCoordinates d → ℝ)
            (cubeDilation z 0 r x)) := by
  obtain ⟨u, hu_val, hu_grad⟩ :=
    SubdiffusiveProcess.exists_nativeH10Function_of_killedSobolevGraph w
  have hgeom := aux_coercivity_dilation_cube_geometry d z (3 * r) (mul_pos h3 hr) one_pos
  have htranslate : (centeredCube z (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) =
      Homogenization.translateSet z
        (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) := hgeom.1
  have hscale : (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) =
      r • (centeredCube (0 : SpatialCoordinates d) 3 h3 : Set (SpatialCoordinates d)) := by
    change Metric.ball (0 : SpatialCoordinates d) ((3 * r) / 2) =
      r • Metric.ball (0 : SpatialCoordinates d) (3 / 2)
    rw [_root_.smul_ball hr.ne']
    simp [abs_of_pos hr]
    ring_nf
  let U : Set (SpatialCoordinates d) := centeredCube (0 : SpatialCoordinates d) 3 h3
  have hinv : (r⁻¹ : ℝ) • (r • U) = U := by
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let ucast : Homogenization.H10Function ((r⁻¹ : ℝ) • (r • U)) := hinv.symm ▸ u
  have hucast_val : ucast.toH1Function.toFun = u.toH1Function.toFun :=
    aux_coercivity_dilation_h10_cast_toFun hinv.symm u
  have hucast_grad : ucast.toH1Function.grad = u.toH1Function.grad :=
    aux_coercivity_dilation_h10_cast_grad hinv.symm u
  let uS : Homogenization.H10Function (r • U) :=
    Homogenization.H10Function.unscale (inv_pos.mpr hr) ucast
  let u0 : Homogenization.H10Function
      (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) :=
    hscale.symm ▸ uS
  let uT : Homogenization.H10Function (Homogenization.translateSet z
      (centeredCube (0 : SpatialCoordinates d) (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d))) :=
    Homogenization.H10Function.translate u0 z
  let uN : Homogenization.H10Function
      (centeredCube z (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) := htranslate.symm ▸ uT
  have huN_val : uN.toH1Function.toFun = uT.toH1Function.toFun :=
    aux_coercivity_dilation_h10_cast_toFun htranslate.symm uT
  have huN_grad : uN.toH1Function.grad = uT.toH1Function.grad :=
    aux_coercivity_dilation_h10_cast_grad htranslate.symm uT
  have hu0_val : u0.toH1Function.toFun = uS.toH1Function.toFun :=
    aux_coercivity_dilation_h10_cast_toFun hscale.symm uS
  have hu0_grad : u0.toH1Function.grad = uS.toH1Function.grad :=
    aux_coercivity_dilation_h10_cast_grad hscale.symm uS
  obtain ⟨v, hv_val, hv_grad⟩ :=
    _root_.SubdiffusiveProcess.EllipticRegularity.exists_killedSobolevGraph_of_nativeH10 uN
  have hq : Measure.QuasiMeasurePreserving (cubeDilation z 0 r)
      (volume.restrict U)
      (volume.restrict (centeredCube z (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d))) := by
    refine ⟨(continuous_cubeDilation z 0 r).measurable, ?_⟩
    have hm := map_cubeDilation_restrict_scaled z 0 hr h3
    rw [show Measure.map (cubeDilation z 0 r) (volume.restrict U) =
      ENNReal.ofReal |(r ^ d)⁻¹| • volume.restrict
        (centeredCube z (3 * r) (mul_pos h3 hr) : Set (SpatialCoordinates d)) by
      simpa only [U, mul_comm r 3] using hm]
    exact Measure.smul_absolutelyContinuous
  have hpoint (x : SpatialCoordinates d) :
      r⁻¹ • (cubeDilation z 0 r x - z) = x := by
    funext i
    simp [cubeDilation, Pi.smul_apply, smul_eq_mul, hr.ne']
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hq.ae hv_val] with x hx
    rw [hx, huN_val, Homogenization.H10Function.translate_toH1Function,
      Homogenization.H1Function.translate_toFun]
    change _ = u0.toH1Function.toFun (cubeDilation z 0 r x - z)
    rw [hu0_val]
    change _ = (Homogenization.H10Function.unscale (inv_pos.mpr hr) ucast).toH1Function.toFun _
    rw [Homogenization.H10Function.unscale_toH1Function,
      Homogenization.H1Function.unscale_toFun, hpoint, hucast_val, hu_val]
  · intro i
    filter_upwards [hq.ae (hv_grad i)] with x hx
    rw [hx, huN_grad, Homogenization.H10Function.translate_toH1Function,
      Homogenization.H1Function.translate_grad]
    change _ = r * (u0.toH1Function.grad (cubeDilation z 0 r x - z)) i
    rw [hu0_grad]
    change _ = r * ((Homogenization.H10Function.unscale (inv_pos.mpr hr) ucast).toH1Function.grad _ i)
    rw [Homogenization.H10Function.unscale_toH1Function,
      Homogenization.H1Function.unscale_grad, hpoint, hucast_grad, hu_grad]
    simp [Pi.smul_apply, smul_eq_mul, hr.ne']


end SubdiffusiveProcess.Paper
