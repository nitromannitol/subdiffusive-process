module

public import SubdiffusiveProcess.Paper.Support.B7cBoundaryCompletion
public import SubdiffusiveProcess.Paper.prop_conc_boundary_mesh
public import SubdiffusiveProcess.Paper.calib_h0_large_cell_bounds
public import SubdiffusiveProcess.Paper.prop_conc_controlled_forms
public import SubdiffusiveProcess.Paper.Support.B7cHolderAssembly
public import SubdiffusiveProcess.Paper.Support.B7cTraceTransports
public import SubdiffusiveProcess.Paper.prop_conc_local_affine_order
public import SubdiffusiveProcess.Section9.HolderCompactExtension
public import SubdiffusiveProcess.Section9.HolderSourceApproximation

@[expose] public section

/-! Attainment and smooth approximation of Hölder boundary minima. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set TopologicalSpace
open SubdiffusiveProcess Homogenization SubdiffusiveProcess.CoarseGrainingVocab
open SubdiffusiveProcess.CoarseGrainingVocab.Section9SupportInput
open SubdiffusiveProcess.EllipticRegularity SubdiffusiveProcess.CoarseGrainingVocab
open scoped ENNReal NNReal Topology ContDiff BigOperators

noncomputable section

namespace SubdiffusiveProcess.Paper

/-- A smooth compactly supported datum produces its actual harmonic mesh and limit. -/
theorem aux_mfd_prop_boundary_actual_smooth_mesh
    (d : ℕ) (hd : 2 ≤ d) (z : SpatialCoordinates d) (r : ℝ)
    (hr : 0 < r) (h3r : 0 < 3 * r)
    (S : ResponseSpace (centeredCube z (3 * r) h3r))
    (hS : S.space = killedSobolevGraph (centeredCube z (3 * r) h3r))
    (a : ℕ → SpatialCoordinates d → ℝ) (ha : ∀ n, Continuous (a n))
    (hpos : ∀ n x, 0 < a n x)
    (aC : ℕ → PositiveCoefficient (centeredCube z (3 * r) h3r))
    (haC : ∀ n, (aC n).val =ᵐ[volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))] a n)
    (Phi : SpatialCoordinates d → ℝ)
    (hPhi : ContDiff ℝ ∞ Phi) (hcomp : HasCompactSupport Phi)
    (hsupp : tsupport Phi ⊆ (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
    (t alpha : ℝ) (ht : (d : ℝ) - 1 < t) (htd : t < (d : ℝ))
    (halpha : 1 / 2 < alpha) (halpha1 : alpha < 1)
    (hcell : calib_h0_large_cell_bounds z (3 * r) h3r a t alpha)
    (A : aux_prop_conc_controlled_forms_analytic_controls d hd z (3 * r) h3r S aC)
    (GN : ℕ → DomainL2 (centeredCube z (3 * r) h3r) →L[ℝ]
      DomainL2 (centeredCube z (3 * r) h3r))
    (G : DomainL2 (centeredCube z (3 * r) h3r) →L[ℝ]
      DomainL2 (centeredCube z (3 * r) h3r))
    (hGN : ∀ n f, GN n f =
      (responseSolution S (aC n) ((sobolevVolumeLoad f).comp S.space.subtypeL)).val.1)
    (hG : Tendsto GN atTop (𝓝 G))
    (E : SubdiffusiveProcess.DirichletForm
      (volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))))
    (hE : ∀ v, E.energy v = limitFormEnergy G v)
    (hcore : ∃ C, SubdiffusiveProcess.DirichletForm.IsCoreOn E.toClosedForm
      (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)) C)
    (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure E.toClosedForm) :
    ∃ (PhiH : H1Function (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
      (Phiq : H1Function (centeredCube z r hr : Set (SpatialCoordinates d)))
      (W : ℕ → H1Function (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
      (WS : ℕ → S.space)
      (U : DomainL2 (centeredCube z (3 * r) h3r)) (Uc : SpatialCoordinates d → ℝ),
      PhiH.toFun = Phi ∧ Phiq.toFun = Phi ∧
      (∀ n, (WS n).val = sobolevDataOfH1 (W n) ∧
        ContinuousOn (W n).toFun (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) ∧
        (∀ x ∈ frontier (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)), (W n).toFun x = 0) ∧
        ∀ k : OddGridIndex d (triadicHalf 1),
          IsWeaklyHarmonicOn (a n)
            (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d))
            ((W n).restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) k).isOpen
              (oddGridCell_subset z h3r (triadicHalf 1) k)) ∧
          HasZeroTraceDifferenceOn
            (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d))
            ((W n).restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) k).isOpen
              (oddGridCell_subset z h3r (triadicHalf 1) k))
            (PhiH.restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) k).isOpen
              (oddGridCell_subset z h3r (triadicHalf 1) k)) ∧
          (∀ x ∈ frontier (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d)),
            (W n).toFun x = Phi x)) ∧
      U ∈ E.domain ∧
      ContinuousOn Uc (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) ∧
      (U : SpatialCoordinates d → ℝ) =ᵐ[volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))] Uc ∧
      TendstoUniformlyOn (fun n => (W n).toFun) Uc atTop
        (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) ∧
      (∀ x ∈ frontier (centeredCube z r hr : Set (SpatialCoordinates d)), Uc x = Phi x) ∧
      Gamma.measure U (frontier (centeredCube z r hr : Set (SpatialCoordinates d))) = 0 ∧
      (∀ phi : DomainL2 (centeredCube z (3 * r) h3r),
        phi ∈ E.toClosedForm.killedCoreClosure (centeredCube z r hr : Set (SpatialCoordinates d)) → E.form U phi = 0) ∧
      Tendsto (fun n => cellDirichletInfimum (a n)
        (centeredCube z r hr : Set (SpatialCoordinates d)) Phiq) atTop
        (𝓝 ((Gamma.measure U (centeredCube z r hr : Set (SpatialCoordinates d))).toReal)) ∧
      (∀ V ∈ E.domain, ∀ Vc : SpatialCoordinates d → ℝ,
        ContinuousOn Vc (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) →
        (V : SpatialCoordinates d → ℝ) =ᵐ[volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))] Vc →
        (∀ x ∈ frontier (centeredCube z r hr : Set (SpatialCoordinates d)), Vc x = Phi x) →
        (Gamma.measure U (centeredCube z r hr : Set (SpatialCoordinates d))).toReal ≤
          (Gamma.measure V (centeredCube z r hr : Set (SpatialCoordinates d))).toReal) := by
  classical
  have : NeZero d := ⟨by omega⟩
  let PhiH := H1Function.ofContDiff (centeredCube z (3 * r) h3r).isOpen
    (hPhi.of_le (by simp)) hcomp
  have hPhiH : PhiH.toFun = Phi := rfl
  obtain ⟨Mesh⟩ := prop_conc_boundary_mesh hd z (3 * r) h3r S hS a ha hpos aC haC
    Phi hPhi hcomp hsupp PhiH hPhiH 1 t alpha (by linarith only [halpha])
    (hcell Phi hPhi PhiH hPhiH)
  let A' : aux_limit_form_package_analytic_controls d hd z (3 * r) h3r S aC := {
    K := A.K, K_pos := A.K_pos, coercive := A.coercive, interpolation := A.interpolation
    sources := A.sources, sources_countable := A.sources_countable, sources_dense := A.sources_dense
    sources_smooth := A.sources_smooth, mesh := A.mesh, t := A.t, t_lower := A.t_lower
    t_upper := A.t_upper, cutoffs := A.cutoffs }
  have hell : ∀ n, ∃ lo hi : ℝ, 0 < lo ∧
      ∀ x ∈ closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)),
        lo ≤ a n x ∧ a n x ≤ hi := by
    intro n
    exact aux_lem_cutoffs_pos_bounds (a n) (ha n) (hpos n) _
      (isCompact_closure_centeredCube z h3r)
  have hFinite : ∀ k : OddGridIndex d (triadicHalf 1),
      let C := oddGridCell z (3 * r) h3r (triadicHalf 1) k
      let hsub := oddGridCell_subset z h3r (triadicHalf 1) k
      ∀ n, IsWeaklyHarmonicOn (a n) (C : Set (SpatialCoordinates d))
          ((Mesh.u n).restrict C.isOpen hsub) ∧
        HasZeroTraceDifferenceOn (C : Set (SpatialCoordinates d))
          ((Mesh.u n).restrict C.isOpen hsub) (PhiH.restrict C.isOpen hsub) ∧
        ContinuousOn (Mesh.u n).toFun (closure (C : Set (SpatialCoordinates d))) ∧
        (∀ x ∈ frontier (C : Set (SpatialCoordinates d)), (Mesh.u n).toFun x = Phi x) := by
    intro k
    dsimp only
    intro n
    exact ⟨Mesh.harmonic n k, Mesh.trace n k,
      (Mesh.continuous n).mono (closure_mono (oddGridCell_subset z h3r (triadicHalf 1) k)),
      Mesh.boundary n k⟩
  have hGrowth : ∀ k n, ∀ x ∈ closure (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d)),
      ∀ rr : ℝ, 0 < rr → rr ≤ 1 →
        ((volume.restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d))).withDensity
          (fun y => ENNReal.ofReal (a n y * ∑ i : Fin d, ((Mesh.u n).grad y i) ^ 2)))
          (Metric.ball x rr) ≤ ENNReal.ofReal (Mesh.E k * rr ^ t) := by
    intro k n x hx rr hrr hrr1
    have hc := ae_restrict_of_ae_restrict_of_subset (oddGridCell_subset z h3r (triadicHalf 1) k) (haC n)
    have hg : ∀ i : Fin d, (Mesh.uS n).val.2 i =ᵐ[volume.restrict
        (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d))]
        fun y => (Mesh.u n).grad y i := by
      intro i
      have heq := congrArg Prod.snd (Mesh.rep n)
      change (Mesh.uS n).val.2 = (sobolevDataOfH1 (Mesh.u n)).2 at heq
      rw [heq]
      exact ae_restrict_of_ae_restrict_of_subset (oddGridCell_subset z h3r (triadicHalf 1) k)
        (sobolevDataOfH1_snd_coeFn (Mesh.u n) i)
    have hdens : (fun y => ENNReal.ofReal ((aC n).val y * ∑ i : Fin d, ((Mesh.uS n).val.2 i y) ^ 2))
        =ᵐ[volume.restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d))]
        (fun y => ENNReal.ofReal (a n y * ∑ i : Fin d, ((Mesh.u n).grad y i) ^ 2)) := by
      filter_upwards [hc, ae_all_iff.mpr hg] with y hy hgy
      rw [hy]
      congr 2
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun v : ℝ => v ^ 2) (hgy i))
    rw [← withDensity_congr_ae hdens]
    exact Mesh.growth n k x hx rr hrr hrr1
  obtain ⟨U, Uc, h1, h2, h3, h4, h5, h6, h7, ⟨Phiq, hPhiq, h8⟩, h9⟩ :=
    aux_mfd_prop_boundary_from_native_bounds_of_controls d hd z r hr h3r S hS a aC
      (fun n => (ha n).continuousOn) haC hell Phi ⟨hPhi, hcomp, hsupp⟩ PhiH hPhiH
      Mesh.u Mesh.uS Mesh.rep hFinite t alpha ht htd halpha halpha1 Mesh.E Mesh.H
      (fun k => ⟨Mesh.E_nonneg k, Mesh.H_nonneg k⟩)
      (fun k n => ⟨Mesh.energy n k, hGrowth k n, Mesh.holder n k⟩)
      G A' GN hGN hG E hE hcore Gamma
  refine ⟨PhiH, Phiq, Mesh.u, Mesh.uS, U, Uc, hPhiH, hPhiq, ?_, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  intro n
  refine ⟨Mesh.rep n, Mesh.continuous n, ?_, fun k => ⟨Mesh.harmonic n k, Mesh.trace n k, Mesh.boundary n k⟩⟩
  intro x hx
  have hxc := frontier_subset_closure hx
  rw [← oddGridCell_closure_iUnion_eq_closure_centeredCube z h3r (triadicHalf 1)] at hxc
  obtain ⟨k, hxk⟩ := mem_iUnion.mp hxc
  have hxnot : x ∉ (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)) := by
    rw [frontier, (centeredCube z (3 * r) h3r).isOpen.interior_eq] at hx
    exact hx.2
  have hxface : x ∈ frontier (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d)) :=
    ⟨hxk, fun hi => hxnot (oddGridCell_subset z h3r (triadicHalf 1) k (interior_subset hi))⟩
  exact (Mesh.boundary n k x hxface).trans
    (image_eq_zero_of_notMem_tsupport (fun h => hxnot (hsupp h)))

/-- Complete the actual smooth trace packages in the form norm and uniformly.
All finite trace/mesh estimates are proved separately from the standing catalogue;
this helper has no presumed target limit. -/
theorem aux_prop_gluing_holder_minimum_of_controls {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (M : _root_.SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ))
    (w : ℕ → BilateralField d) (cutoff : ℕ → ℕ)
    (Ein : _root_.SubdiffusiveProcess.Paper.in_J d) (alpha : ℝ)
    (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r) (h3r : 0 < 3 * r)
    (hqQ : (centeredCube z r hr : Set (SpatialCoordinates d)) ⊆
        (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
    (hcellsub : ∀ k : OddGridIndex d (triadicHalf 1),
        ((oddGridCell z (3 * r) h3r (triadicHalf 1) k : Opens (SpatialCoordinates d)) :
            Set (SpatialCoordinates d)) ⊆
          (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
    (beta : ℝ) (hbeta0 : 0 ≤ beta)
    (S : ResponseSpace (centeredCube z (3 * r) h3r))
    (G0 : DomainL2 (centeredCube z (3 * r) h3r) →L[ℝ]
      DomainL2 (centeredCube z (3 * r) h3r))
    (GN : ℕ → DomainL2 (centeredCube z (3 * r) h3r) →L[ℝ]
      DomainL2 (centeredCube z (3 * r) h3r))
    (hGN : ∀ n f, GN n f = (responseSolution S
      (cutoffPositiveCoefficient M H (w n) (cutoff n) z h3r)
      ((sobolevVolumeLoad f).comp S.space.subtypeL)).val.1)
    (hG : Tendsto GN atTop (𝓝 G0))
    (F : SubdiffusiveProcess.DirichletForm
      (volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))))
    (hF : ∀ v, F.energy v = limitFormEnergy G0 v)
    (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure F.toClosedForm)
    (C : ℝ) (hC : 0 ≤ C)
    (hUqBdd : BddAbove (Set.range (fun n => Ein.Lam z r hr
      (_root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z hr)
      z r ((beta - 1 / 2) / 4) 2)))
    (hUq : ∀ n, 0 ≤ ((fun n => Ein.Lam z r hr
      (_root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z hr)
      z r ((beta - 1 / 2) / 4) 2)) n ∧ ((fun n => Ein.Lam z r hr
      (_root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z hr)
      z r ((beta - 1 / 2) / 4) 2)) n ≤ sSup (Set.range (fun n => Ein.Lam z r hr
      (_root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z hr)
      z r ((beta - 1 / 2) / 4) 2)))
    (hBound : ∀ n, ∀ e : H1Function (centeredCube z r hr : Set (SpatialCoordinates d)),
      ContinuousOn e.toFun (closure (centeredCube z r hr : Set (SpatialCoordinates d))) →
      IsCellBoundaryClass beta z r e.toFun →
      cellDirichletInfimum (cutoffCoefficient M H (w n) (cutoff n))
        (centeredCube z r hr : Set (SpatialCoordinates d)) e ≤
      C * ((fun n => Ein.Lam z r hr
      (_root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z hr)
      z r ((beta - 1 / 2) / 4) 2)) n * r ^ ((d : ℝ) - 2) * cellBoundaryQuotientNorm beta z r e.toFun ^ 2)
    (Ugrid : OddGridIndex d (triadicHalf 1) → ℕ → ℝ)
    (UgridStar : OddGridIndex d (triadicHalf 1) → ℝ)
    (hUg : ∀ (k : OddGridIndex d (triadicHalf 1)) (n : ℕ),
      0 ≤ Ugrid k n ∧ Ugrid k n ≤ UgridStar k)
    (hGridBound : ∀ (k : OddGridIndex d (triadicHalf 1)) (n : ℕ),
      ∀ e : H1Function
          ((oddGridCell z (3 * r) h3r (triadicHalf 1) k : Opens (SpatialCoordinates d)) :
            Set (SpatialCoordinates d)),
      ContinuousOn e.toFun
          (closure ((oddGridCell z (3 * r) h3r (triadicHalf 1) k :
              Opens (SpatialCoordinates d)) : Set (SpatialCoordinates d))) →
      IsCellBoundaryClass beta (oddGridCenter z (3 * r) (triadicHalf 1) k) r e.toFun →
      cellDirichletInfimum (cutoffCoefficient M H (w n) (cutoff n))
          ((oddGridCell z (3 * r) h3r (triadicHalf 1) k : Opens (SpatialCoordinates d)) :
            Set (SpatialCoordinates d)) e ≤
        C * Ugrid k n * r ^ ((d : ℝ) - 2) *
          cellBoundaryQuotientNorm beta
            (oddGridCenter z (3 * r) (triadicHalf 1) k) r e.toFun ^ 2)
    (Bs : ℕ → SpatialCoordinates d → ℝ) (B : SpatialCoordinates d → ℝ)
    (hBsC : ∀ k, Continuous (Bs k))
    (hBsU : TendstoUniformly Bs B atTop)
    (hBsHol : ∀ k, _root_.SubdiffusiveProcess.EllipticRegularity.IsHolderOn beta
      (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
      (fun x => Bs k x - B x))
    (hBsBdd : ∀ k, BddAbove {v : ℝ | ∃ x ∈ closure
      (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)), v = |Bs k x - B x|})
    (hBsNorm : Tendsto (fun k => _root_.SubdiffusiveProcess.EllipticRegularity.cAlphaNorm beta
        (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
        (fun x => Bs k x - B x)) atTop (𝓝 0))
    (b : SpatialCoordinates d → ℝ)
    (hba : beta ≤ alpha)
    (hb : _root_.SubdiffusiveProcess.EllipticRegularity.IsHolderOn alpha (frontier (centeredCube z r hr : Set (SpatialCoordinates d))) b)
    (hBb : ∀ x ∈ frontier (centeredCube z r hr : Set (SpatialCoordinates d)), B x = b x)
    (PhiH : ℕ → H1Function (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
    (hPhiH : ∀ k, (PhiH k).toFun = Bs k)
    (Phiq : ℕ → H1Function (centeredCube z r hr : Set (SpatialCoordinates d)))
    (hPhiq : ∀ k, (Phiq k).toFun = Bs k)
    (W : ℕ → ℕ → H1Function (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))
    (WS : ℕ → ℕ → S.space)
    (hW : ∀ k n,
      (WS k n : SobolevData (centeredCube z (3 * r) h3r)) = sobolevDataOfH1 (W k n) ∧
      ContinuousOn (W k n).toFun
        (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) ∧
      (∀ x ∈ frontier (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)),
        (W k n).toFun x = 0) ∧
      ∀ c : OddGridIndex d (triadicHalf 1),
        IsWeaklyHarmonicOn (cutoffCoefficient M H (w n) (cutoff n))
          ((oddGridCell z (3 * r) h3r (triadicHalf 1) c :
            Opens (SpatialCoordinates d)) : Set (SpatialCoordinates d))
          ((W k n).restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) c).isOpen
            (hcellsub c)) ∧
        HasZeroTraceDifferenceOn
          ((oddGridCell z (3 * r) h3r (triadicHalf 1) c :
            Opens (SpatialCoordinates d)) : Set (SpatialCoordinates d))
          ((W k n).restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) c).isOpen
            (hcellsub c))
          ((PhiH k).restrict (oddGridCell z (3 * r) h3r (triadicHalf 1) c).isOpen
            (hcellsub c)) ∧
        ∀ x ∈ frontier ((oddGridCell z (3 * r) h3r (triadicHalf 1) c :
            Opens (SpatialCoordinates d)) : Set (SpatialCoordinates d)),
          (W k n).toFun x = Bs k x)
    (Uk : ℕ → DomainL2 (centeredCube z (3 * r) h3r)) (Uck : ℕ → SpatialCoordinates d → ℝ)
    (hUk1 : ∀ k, Uk k ∈ F.domain)
    (hUk2 : ∀ k, ContinuousOn (Uck k)
      (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))))
    (hUk3 : ∀ k, (Uk k : SpatialCoordinates d → ℝ)
      =ᵐ[volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))] Uck k)
    (hUk4 : ∀ k, TendstoUniformlyOn (fun n => (W k n).toFun) (Uck k) atTop
      (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))))
    (hUk5 : ∀ k, ∀ x ∈ frontier (centeredCube z r hr : Set (SpatialCoordinates d)),
      Uck k x = Bs k x)
    (hUk6 : ∀ k, Gamma.measure (Uk k)
      (frontier (centeredCube z r hr : Set (SpatialCoordinates d))) = 0)
    (hUk7 : ∀ k, ∀ φ : DomainL2 (centeredCube z (3 * r) h3r), φ ∈ (F.toClosedForm.killedCoreClosure (centeredCube z r hr : Set (SpatialCoordinates d))) → F.form (Uk k) φ = 0)
    (hUk9 : ∀ k, ∀ V : DomainL2 (centeredCube z (3 * r) h3r),
      V ∈ F.domain →
      ∀ Vc : SpatialCoordinates d → ℝ,
      ContinuousOn Vc
        (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) →
      (V : SpatialCoordinates d → ℝ)
        =ᵐ[volume.restrict
          (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))] Vc →
      (∀ x ∈ frontier (centeredCube z r hr : Set (SpatialCoordinates d)), Vc x = Bs k x) →
      (Gamma.measure (Uk k) (centeredCube z r hr : Set (SpatialCoordinates d))).toReal ≤
        (Gamma.measure V (centeredCube z r hr : Set (SpatialCoordinates d))).toReal)
    (hUk8 : ∀ k, Tendsto (fun n => cellDirichletInfimum
      (cutoffCoefficient M H (w n) (cutoff n))
      (centeredCube z r hr : Set (SpatialCoordinates d)) (Phiq k)) atTop
      (𝓝 ((Gamma.measure (Uk k) (centeredCube z r hr : Set (SpatialCoordinates d))).toReal))) :
    ∃ lam : ℝ,
      IsLeast (aux_thm_prop_boundary_energy_set (centeredCube z (3 * r) h3r)
        F.toClosedForm Gamma (centeredCube z r hr : Set (SpatialCoordinates d)) b) lam ∧
      lam ≤ C * sSup (Set.range (fun n => Ein.Lam z r hr
        (cutoffPositiveCoefficient M H (w n) (cutoff n) z hr) z r ((beta - 1 / 2) / 4) 2)) *
          r ^ ((d : ℝ) - 2) * (cellBoundaryQuotientNorm beta z r b) ^ 2 ∧
      Tendsto (fun k => (Gamma.measure (Uk k)
        (centeredCube z r hr : Set (SpatialCoordinates d))).toReal) atTop (𝓝 lam) := by
  classical
  let A := fun n => cutoffCoefficient M H (w n) (cutoff n)
  let aC := fun n => _root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z h3r
  let E := F.toClosedForm
  let Dq := E.killedCoreClosure (centeredCube z r hr : Set (SpatialCoordinates d))
  have hDq := _root_.SubdiffusiveProcess.DirichletForm.ClosedForm.isKilledDomain_killedCoreClosure E
    (centeredCube z r hr : Set (SpatialCoordinates d))
  have hAcont : ∀ n, ContinuousOn (A n)
      (closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))) :=
    fun n => (aux_mfd_prop_boundary_cutoff_continuous M H (w n) (cutoff n)).continuousOn
  have haC : ∀ n, ((aC n).val : SpatialCoordinates d → ℝ)
      =ᵐ[volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))] A n :=
    fun n => FiniteStopping.cutoffCoefficient_ae M H (w n) (cutoff n) z h3r
  have hell : ∀ n, ∃ lo hi : ℝ, 0 < lo ∧
      ∀ x ∈ closure (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)),
        lo ≤ A n x ∧ A n x ≤ hi :=
    fun n => aux_mfd_prop_boundary_cutoff_elliptic_closure M H (w n) (cutoff n) _ _ _
  obtain ⟨_, hLower0, _⟩ := aux_limit_form_package_mosco_free d hd z (3 * r) h3r S G0 aC
    GN hGN hG
  have hLower : ∀ (vN : ℕ → S.space) (v : DomainL2 (centeredCube z (3 * r) h3r)),
      (∀ f : DomainL2 (centeredCube z (3 * r) h3r), Tendsto (fun n => ∫ x, f x * (vN n).val.1 x
        ∂(volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))) atTop
        (𝓝 (∫ x, f x * v x ∂(volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))))) →
      E.energy v ≤ liminf (fun n => (responseForm S (aC n) (vN n) (vN n) : EReal)) atTop := by
    intro vN v hv
    rw [hF]
    apply hLower0 vN v
    intro f
    simpa only [aux_prop_gluing_inner_eq_integral] using hv f
  let Uq := fun n => Ein.Lam z r hr
    (_root_.SubdiffusiveProcess.EllipticRegularity.cutoffPositiveCoefficient M H (w n) (cutoff n) z hr)
    z r ((beta - 1 / 2) / 4) 2
  let UStar := sSup (Set.range Uq)
  have hUq' (n : ℕ) : 0 ≤ Uq n ∧ Uq n ≤ UStar :=
    ⟨(hUq n).1, le_csSup hUqBdd (Set.mem_range_self n)⟩
  have hcls := aux_prop_gluing_cellBoundaryClass z r hr beta alpha hbeta0 hba b hb
  obtain ⟨UN, UNS, hpatch, hUNcomp⟩ := aux_prop_gluing_holder_patches hd z r hr h3r hcellsub beta
    hbeta0 S A hAcont aC haC hell C hC Ugrid UgridStar hUg hGridBound Bs B hBsU hBsHol
    hBsBdd hBsNorm PhiH hPhiH W WS hW
  have hUNq : ∀ n, ∀ x ∈ frontier (centeredCube z r hr : Set (SpatialCoordinates d)),
      (UN n).toFun x = b x := by
    intro n x hx
    let mid : OddGridIndex d (triadicHalf 1) := fun _ => ⟨triadicHalf 1, by omega⟩
    have hxmid : x ∈ frontier (oddGridCell z (3 * r) h3r (triadicHalf 1) mid : Set (SpatialCoordinates d)) := by
      rw [aux_prop_gluing_central_cell z r hr h3r]
      exact hx
    exact (((hpatch n).2.2.2 mid).2 x hxmid).trans (hBb x hx)
  obtain ⟨lam, hlam, hlL⟩ := aux_prop_gluing_response z r hr h3r hqQ beta A hAcont hell
    C UStar hC Uq hUq' hBound Bs B hBsC hBsHol hBsBdd hBsNorm Phiq hPhiq
    (fun k => (Gamma.measure (Uk k) (centeredCube z r hr : Set (SpatialCoordinates d))).toReal) hUk8 UN (fun n => (hpatch n).2.1)
    (fun n x hx => (hUNq n x hx).trans (hBb x hx).symm)
  have hLb := aux_prop_gluing_bound z r hr h3r hqQ beta A C UStar hC Uq hUq' hBound b hcls UN
    (fun n => (hpatch n).2.1) hUNq lam hlam
  obtain ⟨U, Uc, hrest⟩ := aux_prop_gluing_limit_object hd z r hr h3r hqQ hcellsub beta hbeta0 S A
    hAcont aC haC hell E Gamma hLower Dq hDq C hC Ugrid UgridStar hUg hGridBound Bs B hBsU
    hBsHol hBsBdd hBsNorm b hBb PhiH hPhiH W WS hW Uk Uck hUk1 hUk2 hUk3 hUk4 hUk5 hUk6
    hUk7 hUk9 UN hUNcomp lam hlL
  obtain ⟨hUdom, hUc, hUrep, _, htrace, _, _, hlam_eq, hleast⟩ := hrest
  refine ⟨lam, ⟨⟨U, Uc, hUdom, hUc, hUrep, htrace, hlam_eq.symm⟩, ?_⟩, hLb, hlL⟩
  rintro value ⟨V, Vc, hVdom, hVc, hVrep, hVtrace, rfl⟩
  rw [← hlam_eq]
  exact hleast V hVdom Vc hVc hVrep hVtrace

/-- A fixed smooth catalogue approximates the attained local boundary minimum
of any Hölder datum on the same padded form and energy measure. -/
theorem holder_boundary_minimum_of_controlled_cutoffs
    (d : ℕ) (hd : 2 ≤ d)
    [MeasurableSpace C(SpatialCoordinates d, ℝ)] [BorelSpace C(SpatialCoordinates d, ℝ)]
    (M : SubdiffusiveProcess.Model.GMCModel d)
    (H : BilateralField d → C(SpatialCoordinates d, ℝ))
    (w : ℕ → BilateralField d) (cutoff : ℕ → ℕ)
    (z : SpatialCoordinates d) (r : ℝ) (hr : 0 < r) (h3r : 0 < 3 * r)
    (S : ResponseSpace (centeredCube z (3 * r) h3r))
    (hS : S.space = killedSobolevGraph (centeredCube z (3 * r) h3r))
    (t beta alpha : ℝ) (ht : (d : ℝ) - 1 < t) (htd : t < d)
    (hbeta : 1 / 2 < beta) (hba : beta < alpha) (halpha : alpha < 1)
    (J : in_J d) (C : ℝ) (hC : 0 < C)
    (hBank : aux_mfd_prop_gluing_bank M H w cutoff J C beta z r hr)
    (hGridBank : ∀ k : OddGridIndex d (triadicHalf 1),
      aux_mfd_prop_gluing_bank M H w cutoff J C beta
        (oddGridCenter z (3 * r) (triadicHalf 1) k) r hr) :
    let a := fun n => cutoffCoefficient M H (w n) (cutoff n)
    let aC := fun n => cutoffPositiveCoefficient M H (w n) (cutoff n) z h3r
    aux_prop_conc_controlled_forms_analytic_controls d hd z (3 * r) h3r S aC →
    calib_h0_large_cell_bounds z (3 * r) h3r a t alpha →
    ∀ (G : DomainL2 (centeredCube z (3 * r) h3r) →L[ℝ]
        DomainL2 (centeredCube z (3 * r) h3r))
      (GN : ℕ → DomainL2 (centeredCube z (3 * r) h3r) →L[ℝ]
        DomainL2 (centeredCube z (3 * r) h3r)),
    (∀ n f, GN n f = (responseSolution S (aC n)
      ((sobolevVolumeLoad f).comp S.space.subtypeL)).val.1) →
    Tendsto GN atTop (𝓝 G) →
    ∀ (F : SubdiffusiveProcess.DirichletForm
        (volume.restrict (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)))),
    (∀ v, F.energy v = limitFormEnergy G v) →
    (∃ K, SubdiffusiveProcess.DirichletForm.IsCoreOn F.toClosedForm
      (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d)) K) →
    ∀ (Gamma : SubdiffusiveProcess.DirichletForm.EnergyMeasure F.toClosedForm)
      {I : Type} (f : I → SpatialCoordinates d → ℝ),
    let Q := (centeredCube z (3 * r) h3r : Set (SpatialCoordinates d))
    let q := (centeredCube z r hr : Set (SpatialCoordinates d))
    let energies := aux_thm_prop_boundary_energy_set (centeredCube z (3 * r) h3r)
      F.toClosedForm Gamma q
    (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧ tsupport (f i) ⊆ Q) →
    (∀ phi : SpatialCoordinates d → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Q → ∃ K : Set (SpatialCoordinates d), ∃ g : ℕ → I,
        IsCompact K ∧ K ⊆ Q ∧ tsupport phi ⊆ K ∧ (∀ n, tsupport (f (g n)) ⊆ K) ∧
        ∀ k : ℕ, TendstoUniformly
          (fun n x => iteratedFDeriv ℝ k (fun y => f (g n) y - phi y) x)
          (fun _ => 0) atTop) →
    ∀ b : SpatialCoordinates d → ℝ, IsHolderOn alpha (frontier q) b →
    ∃ (B : SpatialCoordinates d → ℝ) (g : ℕ → I) (lam : ℝ),
      EqOn B b (frontier q) ∧ IsLeast (energies b) lam ∧
      (∀ n, IsHolderOn beta (closure Q) (fun x => f (g n) x - B x)) ∧
      (∀ n, BddAbove {v : ℝ | ∃ x ∈ closure Q, v = |f (g n) x - B x|}) ∧
      Tendsto (fun n => cAlphaNorm beta (closure Q) (fun x => f (g n) x - B x))
        atTop (𝓝 0) ∧
      Tendsto (fun n => sInf (energies (f (g n)))) atTop (𝓝 lam) := by
  classical
  have : NeZero d := ⟨by omega⟩
  intro a aC A hcell G GN hGN hG F hF hcore Gamma I f Q q energies hf hDense b hb
  have hbeta0 : 0 ≤ beta := by linarith only [hbeta]
  have halpha0 : 0 < alpha := by linarith only [hbeta, hba]
  have halphaLower : 1 / 2 < alpha := hbeta.trans hba
  have hqQ : q ⊆ Q := aux_mfd_prop_gluing_triple_subset z z r (3 * r) hr h3r rfl rfl
  let hcellsub k := oddGridCell_subset z h3r (triadicHalf 1) k
  obtain ⟨B, hBc, hBsupp, hBinside, hBholder, hBb⟩ :=
    Section9.exists_holder_compact_cube_extension z r hr h3r alpha halpha0 halpha.le b hb
  obtain ⟨g, hgU, hgHol, hgBdd, hgNorm⟩ :=
    Section9.exists_holder_source_approximation Q
      (centeredCube z (3 * r) h3r).isOpen f hf hDense alpha beta
      halpha0 hbeta0 hba (hba.trans halpha).le B hBc hBsupp hBinside hBholder
  have hMesh (j : ℕ) :=
    aux_mfd_prop_boundary_actual_smooth_mesh d hd z r hr h3r S hS a
      (fun n => cutoffCoefficient_continuous M H (w n) (cutoff n))
      (fun n x => cutoffCoefficient_pos M H (w n) (cutoff n) x)
      aC (fun n => FiniteStopping.cutoffCoefficient_ae M H (w n) (cutoff n) z h3r)
      (f (g j)) (hf (g j)).1 (hf (g j)).2.1 (hf (g j)).2.2
      t alpha ht htd halphaLower halpha hcell A GN G hGN hG F hF hcore Gamma
  choose PhiH Phiq W WS Uk Uck hPhiH hPhiq hW hUk1 hUk2 hUk3 hUk4 hUk5 hUk6 hUk7 hUk8 hUk9
    using hMesh
  let Ugrid := fun (k : OddGridIndex d (triadicHalf 1)) n =>
    let c := oddGridCenter z (3 * r) (triadicHalf 1) k
    J.Lam c r hr (cutoffPositiveCoefficient M H (w n) (cutoff n) c hr)
      c r ((beta - 1 / 2) / 4) 2
  let UgridStar := fun k => sSup (Set.range (Ugrid k))
  have hUg : ∀ k n, 0 ≤ Ugrid k n ∧ Ugrid k n ≤ UgridStar k :=
    fun k n => (hGridBank k).2.2.1 n
  have hGridBound (k : OddGridIndex d (triadicHalf 1)) :=
    aux_mfd_prop_gluing_finite_bound_congr
      (centeredCube (oddGridCenter z (3 * r) (triadicHalf 1) k) r hr : Set (SpatialCoordinates d))
      (oddGridCell z (3 * r) h3r (triadicHalf 1) k : Set (SpatialCoordinates d))
      (aux_prop_gluing_cell_eq z r hr h3r k).symm a (oddGridCenter z (3 * r) (triadicHalf 1) k)
      r beta C (Ugrid k) (hGridBank k).2.2.2
  obtain ⟨lam, hlam, _, hlim⟩ :=
    aux_prop_gluing_holder_minimum_of_controls hd M H w cutoff J alpha
      z r hr h3r hqQ hcellsub beta hbeta0 S G GN hGN hG F hF Gamma C hC.le
      hBank.1 hBank.2.2.1 hBank.2.2.2 Ugrid UgridStar hUg hGridBound
      (fun n => f (g n)) B (fun n => (hf (g n)).1.continuous) hgU hgHol hgBdd hgNorm b hba.le hb hBb
      PhiH hPhiH Phiq hPhiq W WS hW Uk Uck hUk1 hUk2 hUk3 hUk4 hUk5 hUk6 hUk7 hUk9 hUk8
  refine ⟨B, g, lam, hBb, hlam, hgHol, hgBdd, hgNorm, hlim.congr ?_⟩
  intro j
  have hleast : IsLeast (energies (f (g j))) ((Gamma.measure (Uk j) q).toReal) := by
    refine ⟨⟨Uk j, Uck j, hUk1 j, hUk2 j, hUk3 j, hUk5 j, rfl⟩, ?_⟩
    rintro value ⟨v, vc, hv, hvc, hrep, htrace, rfl⟩
    exact hUk9 j v hv vc hvc hrep htrace
  exact hleast.csInf_eq.symm

end SubdiffusiveProcess.Paper
