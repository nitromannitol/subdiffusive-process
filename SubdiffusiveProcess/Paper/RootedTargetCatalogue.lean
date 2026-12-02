module

public import SubdiffusiveProcess.Paper.conv_represented_root_family

@[expose] public section

/-! A rooted rational triadic catalogue containing a prescribed cube. -/

open Set SubdiffusiveProcess

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace SubdiffusiveProcess.Paper

/-- Every rational-centred triadic cube belongs to a complete rooted catalogue. -/
theorem exists_rooted_target_catalogue (d : ℕ) (target : SpatialCoordinates d)
    (side : ℝ) (hside : 0 < side)
    (htarget : ∀ c : Fin d, ∃ q : ℚ, target c = (q : ℝ))
    (htriadic : ∃ k : ℤ, side = (3 : ℝ) ^ k) :
    ∃ (Z : ℕ → SpatialCoordinates d) (R : ℕ → ℝ) (hR : ∀ i, 0 < R i),
      (∀ i, (∀ c : Fin d, ∃ q : ℚ, Z i c = (q : ℝ)) ∧
        ∃ k : ℤ, R i = (3 : ℝ) ^ k) ∧
      conv_represented_root_family d Z R hR ∧
      ∃ jTarget, Z jTarget = target ∧ R jTarget = side := by
  classical
  let zPair : ℕ → SpatialCoordinates d := fun i => if i = 0 then 0 else target
  let rPair : ℕ → ℝ := fun i => if i = 0 then 1 else side
  have hrPair : ∀ i, 0 < rPair i := fun i => by
    dsimp [rPair]
    split <;> positivity
  obtain ⟨m, hm⟩ := exists_triadic_root_for_prefix zPair rPair hrPair 1
  have hunit : (centeredCube (0 : SpatialCoordinates d) 1 one_pos :
      Set (SpatialCoordinates d)) ⊆
      (centeredCube (0 : SpatialCoordinates d) ((3 : ℝ) ^ m) (pow_pos zero_lt_three m) :
        Set (SpatialCoordinates d)) := by
    apply subset_trans subset_closure
    simpa [zPair, rPair] using hm 0 (by omega)
  have htargetsub : (centeredCube target side hside : Set (SpatialCoordinates d)) ⊆
      (centeredCube (0 : SpatialCoordinates d) ((3 : ℝ) ^ m) (pow_pos zero_lt_three m) :
        Set (SpatialCoordinates d)) := by
    apply subset_trans subset_closure
    simpa [zPair, rPair] using hm 1 (by omega)
  let Zcode : ((Fin d → ℚ) × ℤ) → SpatialCoordinates d := fun a c => (a.1 c : ℝ)
  let Rcode : ((Fin d → ℚ) × ℤ) → ℝ := fun a => (3 : ℝ) ^ a.2
  have hRcode : ∀ a, 0 < Rcode a := fun a => by dsimp [Rcode]; positivity
  let Codes := {a : (Fin d → ℚ) × ℤ //
    (centeredCube (Zcode a) (Rcode a) (hRcode a) : Set (SpatialCoordinates d)) ⊆
      (centeredCube (0 : SpatialCoordinates d) ((3 : ℝ) ^ m) (pow_pos zero_lt_three m) :
        Set (SpatialCoordinates d))}
  have hzero : Zcode (0, (m : ℤ)) = 0 := by ext c; simp [Zcode]
  have hroot : (centeredCube (Zcode (0, (m : ℤ))) (Rcode (0, (m : ℤ)))
      (hRcode (0, (m : ℤ))) : Set (SpatialCoordinates d)) ⊆
      (centeredCube (0 : SpatialCoordinates d) ((3 : ℝ) ^ m) (pow_pos zero_lt_three m) :
        Set (SpatialCoordinates d)) := by
    simpa only [hzero, Rcode, zpow_natCast] using (subset_rfl :
      (centeredCube (0 : SpatialCoordinates d) ((3 : ℝ) ^ m)
        (pow_pos zero_lt_three m) : Set (SpatialCoordinates d)) ⊆ _)
  let root : Codes := ⟨(0, (m : ℤ)), hroot⟩
  have : Nonempty Codes := ⟨root⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Codes
  let Z : ℕ → SpatialCoordinates d := fun i => Zcode (e i).val
  let R : ℕ → ℝ := fun i => Rcode (e i).val
  have hR : ∀ i, 0 < R i := fun i => hRcode (e i).val
  have hrat : ∀ i, (∀ c : Fin d, ∃ q : ℚ, Z i c = (q : ℝ)) ∧
      ∃ k : ℤ, R i = (3 : ℝ) ^ k :=
    fun i => ⟨fun c => ⟨(e i).val.1 c, rfl⟩, (e i).val.2, rfl⟩
  obtain ⟨i0, hi0⟩ := he root
  have hz0 : Z i0 = 0 := by simpa only [Z, hi0, root] using hzero
  have hside0 : R i0 = (3 : ℝ) ^ m := by simp [R, hi0, root, Rcode]
  have hcomplete : ∀ (z0 : SpatialCoordinates d) (r0 : ℝ) (hr0 : 0 < r0),
      (∀ c : Fin d, ∃ q : ℚ, z0 c = (q : ℝ)) → (∃ k : ℤ, r0 = (3 : ℝ) ^ k) →
      (centeredCube z0 r0 hr0 : Set (SpatialCoordinates d)) ⊆
        (centeredCube (0 : SpatialCoordinates d) ((3 : ℝ) ^ m) (pow_pos zero_lt_three m) :
          Set (SpatialCoordinates d)) →
      ∃ i, Z i = z0 ∧ R i = r0 := by
    intro z0 r0 hr0 hz hrtri hsub
    choose q hq using hz
    obtain ⟨k, hk⟩ := hrtri
    have hZ : Zcode (q, k) = z0 := funext fun c => (hq c).symm
    have hR0 : Rcode (q, k) = r0 := hk.symm
    let a : Codes := ⟨(q, k), by simpa only [hZ, hR0] using hsub⟩
    obtain ⟨i, hi⟩ := he a
    exact ⟨i, by simpa only [Z, hi, a] using hZ,
      by simpa only [R, hi, a] using hR0⟩
  have hfamily : conv_represented_root_family d Z R hR := by
    refine ⟨i0, ?_, ?_, ?_⟩
    · simpa only [hz0, hside0] using hunit
    · intro i
      simpa only [hz0, hside0] using (e i).property
    · intro z0 r0 hr0 hz htri hsub
      apply hcomplete z0 r0 hr0 hz htri
      simpa only [hz0, hside0] using hsub
  exact ⟨Z, R, hR, hrat, hfamily, hcomplete target side hside htarget htriadic htargetsub⟩

end SubdiffusiveProcess.Paper
