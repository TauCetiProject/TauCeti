/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Module.GradedModule.Resolution
public import TauCeti.RingTheory.KoszulComplex.GradedFree
public import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.Algebra.DirectSum.FiniteSupport

/-!
# Linear Koszul resolutions of graded augmentation modules

A weakly regular sequence of degree-one elements gives a graded free resolution of the
regular augmentation module when the sequence generates the positive ideal. The augmentation
sends the empty wedge to the class of one. Exactness follows from the comparison with the
ordinary Koszul complex, and the exterior basis of the `n`th term gives linearity.
-/

public noncomputable section

namespace TauCeti.GradedKoszul

open CategoryTheory GradedModuleCat
open scoped _root_.DirectSum

universe uk uA

section Ring

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- The value of the degree-zero basis element is the residue class of one. -/
def augmentation (d : ℕ) : term 𝒜 d 0 ⟶ gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜) :=
  GradedModuleCat.freeLift (𝒜 := 𝒜) (d := fun _ : Set.powersetCard (Fin d) 0 => (0 : ℤ)) fun _ =>
    ⟨gradedPositiveMulQuotientMk (SetLike.one_mem_graded 𝒜) ⟨1, by simp⟩,
      (mem_gradedPositiveMulQuotient_piece_iff _).2 ⟨_, SetLike.one_mem_graded 𝒜, rfl⟩⟩

/-- The augmentation sends the empty generator to the class of one. -/
@[simp]
theorem augmentation_generator {d : ℕ} (s : Set.powersetCard (Fin d) 0) :
    dsimp% only ((augmentation 𝒜 d).hom (freeGenerator s)) =
      gradedPositiveMulQuotientMk (SetLike.one_mem_graded 𝒜) ⟨1, by simp⟩ :=
  freeLift_generator _ s

/-- The degree-zero term surjects onto the regular augmentation module. -/
theorem augmentation_surjective (d : ℕ) : Function.Surjective (augmentation 𝒜 d).hom := by
  classical
  intro y
  obtain ⟨a, rfl⟩ := gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded 𝒜) y
  refine ⟨DirectSum.lof A _ _ default (a : A), ?_⟩
  rw [augmentation, freeLift_lof, ← map_smul]
  exact congrArg (gradedPositiveMulQuotientMk (SetLike.one_mem_graded 𝒜))
    (Subtype.ext (mul_one (a : A)))

/-- The scalar coordinate of the empty generator in the degree-zero term. -/
def scalarCoordinates (d : ℕ) : term 𝒜 d 0 ≃ₗ[A] A := by
  classical
  exact DirectSum.componentLinearEquiv (R := A) (fun _ => A) default fun s h =>
    (h (Unique.eq_default s)).elim

/-- The empty basis vector has scalar coordinate one. -/
@[simp]
theorem scalarCoordinates_generator {d : ℕ} (s : Set.powersetCard (Fin d) 0) :
    dsimp% only (scalarCoordinates 𝒜 d (freeGenerator s)) = 1 := by
  classical
  rw [Unique.eq_default s]
  simp [scalarCoordinates, freeGenerator_eq_lof]

private theorem augmentation_comp_scalarCoordinates_symm (d : ℕ) :
    (augmentation 𝒜 d).hom.comp (scalarCoordinates 𝒜 d).symm.toLinearMap =
      gradedPositiveMulQuotientMkOne 𝒜 := by
  classical
  apply LinearMap.ext_ring
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, scalarCoordinates,
    DirectSum.componentLinearEquiv_symm_apply, ← freeGenerator_eq_lof (𝒜 := 𝒜) (d := fun _ => 0),
    augmentation_generator, gradedPositiveMulQuotientMkOne_apply]

/-- The degree-zero coordinate identifies the augmentation with the quotient map. -/
theorem augmentation_coordinates {d : ℕ} (z : term 𝒜 d 0) :
    (augmentation 𝒜 d).hom z = gradedPositiveMulQuotientMkOne 𝒜 (scalarCoordinates 𝒜 d z) := by
  have h := LinearMap.congr_fun (augmentation_comp_scalarCoordinates_symm 𝒜 d)
    (scalarCoordinates 𝒜 d z)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] using h

variable {d : ℕ} (x : Fin d → A) (hx : ∀ i, x i ∈ 𝒜 1)

private theorem range_scalarCoordinates_comp_differential :
    LinearMap.range ((scalarCoordinates 𝒜 d).toLinearMap.comp (differential 𝒜 x hx 0).hom) =
      Submodule.span A (Set.range x) := by
  classical
  set f := (scalarCoordinates 𝒜 d).toLinearMap.comp (differential 𝒜 x hx 0).hom with hf
  let e := Set.powersetCard.ofSingleton (α := Fin d)
  have he : f.comp (finsuppLequivDFinsupp A).toLinearMap =
      Finsupp.linearCombination A (x ∘ e.symm) := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    obtain ⟨i, rfl⟩ := e.surjective s
    simp only [hf, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_toLinearMap,
      finsuppLequivDFinsupp_apply_apply, Finsupp.toDFinsupp_single, DirectSum.single_eq_lof A,
      Finsupp.linearCombination_single, one_smul, Function.comp_apply, Equiv.symm_apply_apply]
    rw [← freeGenerator_eq_lof (𝒜 := 𝒜) (d := fun _ => (1 : ℤ)), differential_zero_generator,
      map_smul, scalarCoordinates_generator, smul_eq_mul, mul_one]
  rw [← (finsuppLequivDFinsupp A).range_comp, he, Finsupp.range_linearCombination,
    EquivLike.range_comp]

/-- The differential into the degree-zero term is exact at the augmentation when the
row generates the positive ideal. -/
theorem exact_differential_augmentation
    (hi : gradedPositiveMulIdeal 𝒜 1 = Ideal.span (Set.range x)) :
    Function.Exact (differential 𝒜 x hx 0).hom (augmentation 𝒜 d).hom := by
  apply ((scalarCoordinates 𝒜 d).conj_exact_iff_exact _ _).1
  rw [augmentation_comp_scalarCoordinates_symm, LinearMap.exact_iff,
    range_scalarCoordinates_comp_differential]
  ext a
  rw [LinearMap.mem_ker, gradedPositiveMulQuotientMkOne_apply,
    gradedPositiveMulQuotientMk_eq_zero_iff, hi]

end Ring

section CommRing

variable {k : Type uk} {A : Type uA} [CommRing k] [CommRing A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] {d : ℕ} (x : Fin d → A)
    (hx : ∀ i, x i ∈ 𝒜 1)

/-- Weak regularity gives exactness at every positive homological degree. -/
theorem exact_differential (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (n : ℕ) : Function.Exact (differential 𝒜 x hx (n + 1)).hom (differential 𝒜 x hx n).hom := by
  refine (Function.Exact.iff_of_ladder_linearEquiv
    (e₁ := exteriorCoordinates 𝒜 d (n + 2)) (e₂ := exteriorCoordinates 𝒜 d (n + 1))
    (e₃ := exteriorCoordinates 𝒜 d n) ?_ ?_).1
    ((koszulComplex.exactAt_succ_iff _ n).1 (koszulComplex.exactAt_of_isWeaklyRegular x hr n))
  · exact LinearMap.ext fun z => (exteriorCoordinates_differential 𝒜 x hx (n + 1) z).symm
  · exact LinearMap.ext fun z => (exteriorCoordinates_differential 𝒜 x hx n z).symm

/-- The shifted free exterior powers give a graded projective resolution of the regular
augmentation module when a weakly regular sequence generates the positive ideal. Its terms
are exposed so users can work in the exterior coordinates of the explicit complex. -/
@[expose]
def resolution (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (hi : gradedPositiveMulIdeal 𝒜 1 = Ideal.span (Set.range x)) :
    GradedProjectiveResolution 𝒜
      (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).grading where
  X n := term 𝒜 d n
  grading n := (term 𝒜 d n).grading
  gradedSMul n := (term 𝒜 d n).gradedSMul
  projective n := inferInstanceAs (Module.Projective A (⨁ _ : Set.powersetCard (Fin d) n, A))
  d n := (differential 𝒜 x hx n).hom
  «π» := (augmentation 𝒜 d).hom
  isHomogeneous_d n := (differential 𝒜 x hx n).isHomogeneous
  isHomogeneous_π := (augmentation 𝒜 d).isHomogeneous
  surjective_π := augmentation_surjective 𝒜 d
  exact_d_π := exact_differential_augmentation 𝒜 x hx hi
  exact_d_d := exact_differential 𝒜 x hx hr

/-- The differential of the resolution is Koszul contraction in exterior coordinates. -/
theorem exteriorCoordinates_resolution_d (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (hi : gradedPositiveMulIdeal 𝒜 1 = Ideal.span (Set.range x))
    (n : ℕ) (z : term 𝒜 d (n + 1)) :
    exteriorCoordinates 𝒜 d n ((resolution 𝒜 x hx hr hi).d n z) =
      koszulDifferential (Fintype.linearCombination A x) n (exteriorCoordinates 𝒜 d (n + 1) z) :=
  exteriorCoordinates_differential 𝒜 x hx n z

/-- The augmentation of the resolution is the quotient map in degree-zero coordinates. -/
theorem resolution_π_coordinates (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (hi : gradedPositiveMulIdeal 𝒜 1 = Ideal.span (Set.range x)) (z : term 𝒜 d 0) :
    (resolution 𝒜 x hx hr hi).π z = gradedPositiveMulQuotientMkOne 𝒜 (scalarCoordinates 𝒜 d z) :=
  augmentation_coordinates 𝒜 z

/-- Every term of the explicit resolution is generated in its homological degree. -/
theorem resolution_isLinear (hr : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x))
    (hi : gradedPositiveMulIdeal 𝒜 1 = Ideal.span (Set.range x)) :
    (resolution 𝒜 x hx hr hi).IsLinear := GradedProjectiveResolution.isLinear_iff.2 fun n =>
  InternalGrading.isGeneratedInDegree_directSum _ _ fun _ =>
    isGeneratedInDegree_regular_shiftObj (𝒜 := 𝒜) n

end CommRing

end TauCeti.GradedKoszul
