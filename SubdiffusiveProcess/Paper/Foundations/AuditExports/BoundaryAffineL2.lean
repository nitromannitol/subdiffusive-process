module

public import SubdiffusiveProcess.EllipticRegularity.CubeDilation

@[expose] public section

/-! The affine change of variables on the restricted-volume boundary form spaces. -/

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess SubdiffusiveProcess.EllipticRegularity
open scoped ENNReal

set_option autoImplicit false

namespace SubdiffusiveProcess.Paper

theorem cubeDilation_preimage_centeredCube_scaled
    {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    cubeDilation z z' r ⁻¹' (centeredCube z (r * s) (mul_pos hr hs) :
      Set (SpatialCoordinates d)) = centeredCube z' s hs := by
  ext x
  simp only [mem_preimage, centeredCube_eq_pi, Set.mem_pi, mem_univ, true_implies, mem_Ioo,
    cubeDilation_apply]
  constructor
  · intro h i
    have hl : -(s / 2) < x i - z' i := by
      exact lt_of_mul_lt_mul_left (show r * -(s / 2) < r * (x i - z' i) by
        linarith [(h i).1]) hr.le
    have hu : x i - z' i < s / 2 := by
      exact lt_of_mul_lt_mul_left (show r * (x i - z' i) < r * (s / 2) by
        linarith [(h i).2]) hr.le
    constructor <;> linarith
  · intro h i
    have hl := mul_lt_mul_of_pos_left (show -(s / 2) < x i - z' i by linarith [(h i).1]) hr
    have hu := mul_lt_mul_of_pos_left (show x i - z' i < s / 2 by linarith [(h i).2]) hr
    constructor <;> linarith

theorem map_cubeDilation_restrict_scaled
    {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Measure.map (cubeDilation z z' r)
        (volume.restrict (centeredCube z' s hs : Set (SpatialCoordinates d))) =
      ENNReal.ofReal |(r ^ d)⁻¹| •
        volume.restrict (centeredCube z (r * s) (mul_pos hr hs) : Set (SpatialCoordinates d)) := by
  have hm := (continuous_cubeDilation z z' r).measurable
  have hQ := (centeredCube z (r * s) (mul_pos hr hs)).isOpen.measurableSet
  rw [← cubeDilation_preimage_centeredCube_scaled z z' hr hs,
    ← Measure.restrict_map hm hQ, map_cubeDilation_volume z z' hr.ne',
    Measure.restrict_smul]

section Pullback

variable {X : Type*} [MeasurableSpace X]
variable {mu nu : Measure X} {T : X → X} {c : ℝ≥0∞}

theorem memLp_comp_of_map_smul (hT : Measurable T) (hc : c ≠ ⊤)
    (hmap : Measure.map T mu = c • nu) (f : Lp ℝ 2 nu) : MemLp (f ∘ T) 2 mu := by
  apply MemLp.comp_of_map _ hT.aemeasurable
  rw [hmap]
  exact (Lp.memLp f).smul_measure hc

/-- Composition on the two L² spaces for a map with constant change-of-measure factor. -/
noncomputable def l2PullbackLinear (hT : Measurable T) (hc : c ≠ ⊤)
    (hmap : Measure.map T mu = c • nu) : Lp ℝ 2 nu →ₗ[ℝ] Lp ℝ 2 mu := by
  let mem := memLp_comp_of_map_smul hT hc hmap
  have hq : Measure.QuasiMeasurePreserving T mu nu :=
    ⟨hT, hmap ▸ Measure.smul_absolutelyContinuous⟩
  refine
    { toFun := fun f => (mem f).toLp (f ∘ T)
      map_add' := fun f g => ?_
      map_smul' := fun a f => ?_ }
  · apply Lp.ext
    filter_upwards [(mem (f + g)).coeFn_toLp,
      (mem f).coeFn_toLp, (mem g).coeFn_toLp,
      Lp.coeFn_add ((mem f).toLp (f ∘ T)) ((mem g).toLp (g ∘ T)),
      hq.ae_eq_comp (Lp.coeFn_add f g)] with x hfg hf hg hadd hcomp
    simpa only [Function.comp_apply, Pi.add_apply, hfg, hf, hg, hadd] using hcomp
  · apply Lp.ext
    filter_upwards [(mem (a • f)).coeFn_toLp,
      (mem f).coeFn_toLp, Lp.coeFn_smul a ((mem f).toLp (f ∘ T)),
      hq.ae_eq_comp (Lp.coeFn_smul a f)] with x haf hf hsmul hcomp
    simpa only [Function.comp_apply, RingHom.id_apply, Pi.smul_apply, haf, hf, hsmul] using hcomp

theorem coeFn_l2PullbackLinear (hT : Measurable T) (hc : c ≠ ⊤)
    (hmap : Measure.map T mu = c • nu) (f : Lp ℝ 2 nu) :
    (l2PullbackLinear hT hc hmap f : X → ℝ) =ᵐ[mu] f ∘ T :=
  (memLp_comp_of_map_smul hT hc hmap f).coeFn_toLp

theorem inner_l2PullbackLinear (hT : Measurable T) (hc : c ≠ ⊤)
    (hmap : Measure.map T mu = c • nu) (f g : Lp ℝ 2 nu) :
    inner ℝ (l2PullbackLinear hT hc hmap f) (l2PullbackLinear hT hc hmap g) =
      c.toReal * inner ℝ f g := by
  rw [L2.inner_def, L2.inner_def]
  have hm : AEStronglyMeasurable (fun x : X => inner ℝ (f x) (g x)) (Measure.map T mu) := by
    rw [hmap]
    exact ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g)).mono_ac
      Measure.smul_absolutelyContinuous
  calc
    _ = ∫ x, inner ℝ (f (T x)) (g (T x)) ∂mu := by
      apply integral_congr_ae
      filter_upwards [coeFn_l2PullbackLinear hT hc hmap f,
        coeFn_l2PullbackLinear hT hc hmap g] with x hf hg
      simp only [hf, hg, Function.comp_apply]
    _ = ∫ y, inner ℝ (f y) (g y) ∂(Measure.map T mu) := (integral_map hT.aemeasurable hm).symm
    _ = _ := by rw [hmap, integral_smul_measure, smul_eq_mul]

/-- The L² composition operator for a constant change-of-measure factor. -/
noncomputable def l2Pullback (hT : Measurable T) (hc : c ≠ ⊤)
    (hmap : Measure.map T mu = c • nu) : Lp ℝ 2 nu →L[ℝ] Lp ℝ 2 mu :=
  (l2PullbackLinear hT hc hmap).mkContinuous (Real.sqrt c.toReal) fun f => by
    have hsq : ‖l2PullbackLinear hT hc hmap f‖ ^ 2 =
        c.toReal * ‖f‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_l2PullbackLinear]
    rw [show ‖l2PullbackLinear hT hc hmap f‖ = Real.sqrt c.toReal * ‖f‖ by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [hsq, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]]


theorem coeFn_l2Pullback (hT : Measurable T) (hc : c ≠ ⊤)
    (hmap : Measure.map T mu = c • nu) (f : Lp ℝ 2 nu) :
    (l2Pullback hT hc hmap f : X → ℝ) =ᵐ[mu] f ∘ T :=
  coeFn_l2PullbackLinear hT hc hmap f

theorem map_symm_smul_eq {e : X ≃ᵐ X} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : Measure.map e mu = c • nu) :
    Measure.map e.symm nu = c⁻¹ • mu := by
  have hnu : nu = c⁻¹ • Measure.map e mu := by
    rw [hmap, smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  rw [hnu, Measure.map_smul _ e.symm.measurable.aemeasurable,
    Measure.map_map e.symm.measurable e.measurable]
  simp

theorem l2Pullback_inverse_left {e : X ≃ᵐ X} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : Measure.map e mu = c • nu) (f : Lp ℝ 2 nu) :
    l2Pullback e.symm.measurable (ENNReal.inv_ne_top.2 hc0)
      (map_symm_smul_eq hc0 hct hmap) (l2Pullback e.measurable hct hmap f) = f := by
  have hinv := map_symm_smul_eq hc0 hct hmap
  have hq : Measure.QuasiMeasurePreserving e.symm nu mu :=
    ⟨e.symm.measurable, by rw [hinv]; exact Measure.smul_absolutelyContinuous⟩
  apply Lp.ext
  filter_upwards [coeFn_l2Pullback e.symm.measurable
    (ENNReal.inv_ne_top.2 hc0) hinv (l2Pullback e.measurable hct hmap f),
    hq.ae_eq_comp (coeFn_l2Pullback e.measurable hct hmap f)] with x h₁ h₂
  simpa only [h₁, Function.comp_apply, MeasurableEquiv.apply_symm_apply] using h₂


theorem l2Pullback_inverse_right {e : X ≃ᵐ X} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : Measure.map e mu = c • nu) (g : Lp ℝ 2 mu) :
    l2Pullback e.measurable hct hmap
      (l2Pullback e.symm.measurable (ENNReal.inv_ne_top.2 hc0)
        (map_symm_smul_eq hc0 hct hmap) g) = g := by
  have hinv := map_symm_smul_eq hc0 hct hmap
  have hq : Measure.QuasiMeasurePreserving e mu nu :=
    ⟨e.measurable, by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  apply Lp.ext
  filter_upwards [coeFn_l2Pullback e.measurable hct hmap
    (l2Pullback e.symm.measurable (ENNReal.inv_ne_top.2 hc0) hinv g),
    hq.ae_eq_comp (coeFn_l2Pullback e.symm.measurable (ENNReal.inv_ne_top.2 hc0) hinv g)]
    with x h₁ h₂
  simpa only [h₁, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h₂


/-- A measurable equivalence with constant positive volume factor induces a
continuous linear equivalence by composition. -/
noncomputable def l2PullbackEquiv {e : X ≃ᵐ X} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : Measure.map e mu = c • nu) : Lp ℝ 2 nu ≃L[ℝ] Lp ℝ 2 mu :=
  let F := l2Pullback e.measurable hct hmap
  let G := l2Pullback e.symm.measurable (ENNReal.inv_ne_top.2 hc0)
    (map_symm_smul_eq hc0 hct hmap)
  { toFun := F
    invFun := G
    left_inv := l2Pullback_inverse_left hc0 hct hmap
    right_inv := l2Pullback_inverse_right hc0 hct hmap
    map_add' := F.map_add
    map_smul' := F.map_smul
    continuous_toFun := F.continuous
    continuous_invFun := G.continuous }

theorem coeFn_l2PullbackEquiv {e : X ≃ᵐ X} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : Measure.map e mu = c • nu) (f : Lp ℝ 2 nu) :
    (l2PullbackEquiv hc0 hct hmap f : X → ℝ) =ᵐ[mu] f ∘ e :=
  coeFn_l2Pullback e.measurable hct hmap f

theorem inner_l2PullbackEquiv {e : X ≃ᵐ X} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hmap : Measure.map e mu = c • nu) (f g : Lp ℝ 2 nu) :
    inner ℝ (l2PullbackEquiv hc0 hct hmap f) (l2PullbackEquiv hc0 hct hmap g) =
      c.toReal * inner ℝ f g :=
  inner_l2PullbackLinear e.measurable hct hmap f g

end Pullback


/-- Pullback by the affine dilation from a cube of side `r * s` to the
cube of side `s`, with the ordinary restricted-volume L² spaces. -/
noncomputable def cubeDilationL2Equiv {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    DomainL2 (centeredCube z (r * s) (mul_pos hr hs)) ≃L[ℝ]
      DomainL2 (centeredCube z' s hs) :=
  l2PullbackEquiv (e := cubeDilationEquiv z z' hr.ne')
    (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr.ne')))
    ENNReal.ofReal_ne_top (map_cubeDilation_restrict_scaled z z' hr hs)

theorem coeFn_cubeDilationL2Equiv {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (f : DomainL2 (centeredCube z (r * s) (mul_pos hr hs))) :
    (cubeDilationL2Equiv z z' hr hs f : SpatialCoordinates d → ℝ) =ᵐ[
      volume.restrict (centeredCube z' s hs : Set (SpatialCoordinates d))]
      f ∘ cubeDilation z z' r :=
  coeFn_l2PullbackEquiv _ _ _ f

theorem inner_cubeDilationL2Equiv {d : ℕ} (z z' : SpatialCoordinates d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (f g : DomainL2 (centeredCube z (r * s) (mul_pos hr hs))) :
    inner ℝ (cubeDilationL2Equiv z z' hr hs f) (cubeDilationL2Equiv z z' hr hs g) =
      (r ^ d)⁻¹ * inner ℝ f g := by
  have hp : 0 < (r ^ d)⁻¹ := inv_pos.2 (pow_pos hr _)
  simpa only [cubeDilationL2Equiv, abs_of_pos hp, ENNReal.toReal_ofReal hp.le] using
    inner_l2PullbackEquiv
      (e := cubeDilationEquiv z z' hr.ne')
      (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr (inv_ne_zero (pow_ne_zero d hr.ne')))
      ENNReal.ofReal_ne_top (map_cubeDilation_restrict_scaled z z' hr hs) f g

end SubdiffusiveProcess.Paper
