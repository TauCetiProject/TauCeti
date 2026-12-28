/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney
public import TauCeti.Topology.VectorBundle.SpinStructure.DeterminantComparison
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation.Continuous
import TauCeti.Topology.VectorBundle.Projectivization.ModelChange
import TauCeti.Topology.VectorBundle.Projectivization.Realification.StiefelWhitney
import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney.NonvanishingSection
import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
import TauCeti.Topology.VectorBundle.SphereBundle.BelowRank
import TauCeti.Topology.VectorBundle.SphereBundle.Compact
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Orientation
import TauCeti.Topology.VectorBundle.SpinStructure.Restriction
import TauCeti.Topology.VectorBundle.SpinStructure.Stabilization.FirstChernClass
import TauCeti.Topology.VectorBundle.SpinStructure.Twist.FirstChernClass
import TauCeti.Topology.VectorBundle.Subbundle.Orthogonal

/-!
# The determinant line of a `Spinᶜ` structure reduces mod two to `w₂`

Let `𝔰` be a `Spinᶜ` structure on a real vector bundle `E` with fibre inner products over a compact
Hausdorff base. The first Chern class of its determinant line reduces mod `2` to the second
Stiefel–Whitney class of `E`: `c₁(𝔰) ≡ w₂(E)`
(`TauCeti.SpinCStructure.singularCohomologyRingCoefficientMap_firstChernClass`).

In particular `w₂(E) = 0` when `E` has a Spin structure
(`TauCeti.SpinStructure.stiefelWhitneyClass_two_eq_zero`).

**The proof** pulls back to the unit sphere bundle `S(E)`, where `E` has a tautological unit section
`R`, so that `E = ℝ R ⊕ R^⊥` and `w₂(E) = w₂(R^⊥)`. The pullback is injective on `H²(–; 𝔽₂)` when
the rank is at least three.

* In rank three, `𝔰` has the orientation of the `Spinᶜ` structure of the plane field `R^⊥`, so their
  first Chern classes differ by twice a class. The determinant line of the latter is `R^⊥`, so its
  class reduces to `w₂(R^⊥)`.
* In rank `n + 1 > 3`, the restriction of `𝔰` to `R^⊥`, of rank `n`, has the first Chern class of
  `𝔰`.
* In ranks one and two, stabilize `𝔰` to `ℝ ⊕ E`, which changes neither class.

## Main results

* `TauCeti.SpinCStructure.singularCohomologyRingCoefficientMap_firstChernClass`: `c₁(𝔰)` reduces
  mod `2` to `w₂(E)`.
* `TauCeti.SpinStructure.stiefelWhitneyClass_two_eq_zero`: a bundle with a Spin structure has
  `w₂(E) = 0`.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module Function
open scoped InnerProductSpace

namespace TauCeti.SpinCStructure

/-! ### Reduction mod two of integral classes -/

/-- The reduction mod `2` of an integral class of degree two. -/
private def modTwo (X : TopCat.{0})
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    ModTwoCohomology X 2 :=
  X.singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
    (X.uliftIntegralCohomologyEquiv 2 a)

/-- Reduction mod `2` is natural. -/
private theorem modTwo_map {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    modTwo X (TopCat.singularCohomologyMap f 2 a) =
      TopCat.singularCohomologyMap f 2 (modTwo Y a) := by
  rw [modTwo, modTwo, TopCat.uliftIntegralCohomologyEquiv_naturality,
    TopCat.singularCohomologyRingCoefficientMap_naturality]

/-- Reduction mod `2` kills twice a class. -/
private theorem modTwo_add_two_nsmul (X : TopCat.{0})
    (a v : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2) :
    modTwo X (a + 2 • v) = modTwo X a := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [modTwo, map_add, map_add, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2, h2,
    zero_smul, add_zero, modTwo]

/-! ### The tautological section over the sphere bundle -/

section SphereBundle

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- The projection `S(E) → X`, as a map whose values unfold, so that the pullback of `E` along it
has the tautological section. -/
private def sphereProj : C(sphereBundle F E, X) :=
  ⟨fun v ↦ v.val.proj, (FiberBundle.continuous_proj F E).comp continuous_subtypeVal⟩

/-- The tautological unit section of the pullback of `E` to `S(E)`. -/
private def tautologicalSection (v : sphereBundle F E) : ((sphereProj F E : _ → X) *ᵖ E) v :=
  v.val.snd

private theorem norm_tautologicalSection (v : sphereBundle F E) :
    ‖tautologicalSection F E v‖ = 1 :=
  mem_sphereBundle.1 v.property

private theorem continuous_tautologicalSection :
    Continuous fun v : sphereBundle F E ↦
      (⟨v, tautologicalSection F E v⟩ : TotalSpace F ((sphereProj F E : _ → X) *ᵖ E)) :=
  -- The lift of the tautological section to the total space of `E` is the inclusion of `S(E)`.
  Bundle.Pullback.continuous_iff.2 ⟨continuous_id, continuous_subtypeVal⟩

/-- Pullback to the sphere bundle is injective on `H²(–; 𝔽₂)` in rank at least three. -/
private theorem injective_map_sphereProj [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [∀ x, InnerProductSpace ℝ (E x)] [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
    (hF : 2 < finrank ℝ F) :
    Injective (fun a : ModTwoCohomology (TopCat.of X) 2 ↦
      (TopCat.singularCohomologyMap (TopCat.ofHom (sphereProj F E)) 2 a :
        ModTwoCohomology (TopCat.of (sphereBundle F E)) 2)) := by
  have hp : sphereBundleProj F E = sphereProj F E :=
    ContinuousMap.ext fun v ↦ sphereBundleProj_apply F E v
  -- The unit coefficients are `ZMod 2` as a module over itself.
  have : Module.Projective (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) :=
    inferInstanceAs (Module.Projective (ZMod 2) (ZMod 2))
  rw [← hp]
  exact injective_singularCohomologyMap_sphereBundleProj F E ContinuousFiberNorm.continuous_norm
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (𝟙_ (ModuleCat.{0} (ZMod 2))) hF

end SphereBundle

/-! ### The `Spinᶜ` structure of a plane field -/

/-- For the `Spinᶜ` structure of the plane field `R^⊥` of a unit section `R` of an oriented
rank-three bundle, `c₁` reduces to `w₂`: the determinant line is `R^⊥`, and `E = ℝ R ⊕ R^⊥`. -/
private theorem modTwo_firstChernClass_planeFieldSpinCStructure {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3)) {R : ∀ x, E x}
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hF : finrank ℝ F = 3) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)] :
    modTwo (TopCat.of X)
        (OrthonormalFrameBundle.planeFieldSpinCStructure s o hR hR₁ hF).firstChernClass =
      stiefelWhitneyClass F E V 2 := by
  -- The determinant line is a complex line, regarded as a real plane bundle.
  let : InnerProductSpace ℝ (DeterminantModel 3) := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ (DeterminantModel 3) := FiniteDimensional.complexToReal _
  have hL : finrank ℝ (DeterminantModel 3) = 2 := by
    rw [finrank_real_of_complex, DeterminantModel.finrank_eq_one]
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ (DeterminantModel 3)) :=
    ⟨by simp [hL]⟩
  rw [modTwo, firstChernClass_def, ← firstChernClass_eq_lineFirstChernClass,
    ← stiefelWhitneyClass_two_eq_singularCohomologyRingCoefficientMap_firstChernClass
      (F := DeterminantModel 3)
      (E := (OrthonormalFrameBundle.planeFieldSpinCStructure s o hR hR₁ hF).determinantLine)
      (W := EuclideanSpace ℝ (Fin 2))]
  exact (stiefelWhitneyClass_eq_of_inner_eq_zero (T := R)
    (φ := fun x ↦ (ℝ ∙ R x)ᗮ.subtype ∘ₗ
      (OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane s o hR hR₁ hF x).toLinearMap)
    hR (fun x h ↦ by simpa [h] using hR₁ x)
    OrthonormalFrameBundle.continuous_planeFieldDeterminantLineEquivPlane
    (fun x ↦ Subtype.val_injective.comp (LinearEquiv.injective _))
    (fun x v ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.1 (Subtype.property _))
    (by rw [hF, hL]) 2).symm

/-! ### The comparison -/

/-- The comparison `c₁ ≡ w₂` for all `Spinᶜ` structures of rank `n`, with a fixed model space. -/
private def Holds (n : ℕ) [NeZero n] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContinuousFiberNorm F E]
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F)] (s : SpinCStructure F E n),
    modTwo (TopCat.of X) s.firstChernClass =
      stiefelWhitneyClass F E (EuclideanSpace ℝ (Fin n)) 2

/-- In rank three, pull back to the sphere bundle and compare with the `Spinᶜ` structure of the
tautological plane field: two `Spinᶜ` structures with the same orientation have first Chern classes
differing by twice a class. -/
private theorem holds_three : Holds 3 := by
  intro X _ _ _ F _ _ _ E _ _ _ _ _ _ hfact s
  have hF : finrank ℝ F = 3 := by simpa using hfact.out.symm
  have : CompactSpace (sphereBundle F E) := compactSpace_sphereBundle ℝ F E
  let p := sphereProj F E
  let o := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  let t := OrthonormalFrameBundle.planeFieldSpinCStructure
    ((s.orientation det_toSpecialOrthogonal_pos o).pullback p) o
    (continuous_tautologicalSection F E) (norm_tautologicalSection F E) hF
  obtain ⟨v, hv⟩ := exists_firstChernClass_eq_add_two_nsmul t (s.pullback p) o fun y ↦ by
    rw [s.fiberOrientation_pullback det_toSpecialOrthogonal_pos p o y,
      OrthonormalFrameBundle.fiberOrientation_planeFieldSpinCStructure,
      VectorBundleOrientation.pullback_apply, OrthonormalFrameLift.orientation_apply]
  refine injective_map_sphereProj F E (by omega) ?_
  dsimp only
  rw [← modTwo_map, ← firstChernClass_pullback, hv, modTwo_add_two_nsmul,
    modTwo_firstChernClass_planeFieldSpinCStructure (V := EuclideanSpace ℝ (Fin 3))]
  exact stiefelWhitneyClass_pullback p 2

/-- The comparison passes from rank `n ≥ 2` to rank `n + 1`: pull back to the sphere bundle and
restrict to the complement of the tautological section, which changes neither class. -/
private theorem Holds.succ {n : ℕ} [NeZero n] (hn : 1 < n) (h : Holds n) : Holds (n + 1) := by
  intro X _ _ _ F _ _ _ E _ _ _ _ _ _ hfact s
  have hF : finrank ℝ F = n + 1 := by simpa using hfact.out.symm
  have : CompactSpace (sphereBundle F E) := compactSpace_sphereBundle ℝ F E
  let p := sphereProj F E
  let R := tautologicalSection F E
  have hR := continuous_tautologicalSection F E
  have hR₁ := norm_tautologicalSection F E
  have hR₀ (y : sphereBundle F E) : R y ≠ 0 := norm_ne_zero_iff.1 ((hR₁ y).trans_ne one_ne_zero)
  -- The complement `W = R^⊥`, a subbundle of rank `n` of the pullback of `E` to `S(E)`.
  let W (y : sphereBundle F E) : Submodule ℝ (((p : _ → X) *ᵖ E) y) := (ℝ ∙ R y)ᗮ
  have hW : HasLocalSubbundleFrames F (Fin n) W :=
    hasLocalSubbundleFrames_orthogonal_span_singleton hR hR₀ hF
  let := subbundleTopology F (F' := Fin n → ℝ) W
  let := hW.fiberBundle
  have := hW.vectorBundle
  have := continuousFiberNorm_subbundle F (Fin n → ℝ) W
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (Fin n → ℝ)) := ⟨by simp⟩
  have hι := isEmbedding_totalSpace_subbundle F (Fin n → ℝ) W
  refine injective_map_sphereProj F E (by omega) ?_
  dsimp only
  rw [← modTwo_map, ← firstChernClass_pullback,
    ← firstChernClass_restrict (E := fun y ↦ W y) (F := Fin n → ℝ) hR hR₁
      (ι := fun y ↦ LinearIsometryEquiv.refl ℝ (W y)) hι.isInducing (s.pullback p),
    h _ (Fin n → ℝ) (fun y ↦ W y)]
  exact (stiefelWhitneyClass_eq_of_inner_eq_zero (φ := fun y ↦ (W y).subtype) hR hR₀ hι.continuous
    (fun y ↦ (W y).injective_subtype)
    (fun y v ↦ Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.property)
    (by simp [hF]) 2).symm.trans (stiefelWhitneyClass_pullback p 2)

private theorem holds_add_three (k : ℕ) : Holds (k + 3) := by
  induction k with
  | zero => exact holds_three
  | succ k ih => exact ih.succ (by omega)

/-- The comparison descends from rank `n + 1` to rank `n`, by stabilizing to `ℝ ⊕ E`. -/
private theorem Holds.of_succ {n : ℕ} [NeZero n] (h : Holds (n + 1)) : Holds n := by
  intro X _ _ _ F _ _ _ E _ _ _ _ _ _ hfact s
  have hF : finrank ℝ F = n := by simpa using hfact.out.symm
  have hF' : finrank ℝ (ℝ × F) = n + 1 := by rw [finrank_prod, finrank_self, hF, add_comm]
  have hfact' : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = finrank ℝ (ℝ × F)) :=
    ⟨by simp [hF']⟩
  -- The unit of the trivial line, and the inclusion of `E`.
  let T (x : X) : HermitianSum ℝ (Trivial X ℝ) E x := HermitianSum.inl ℝ E x (1 : ℝ)
  let ι (x : X) : E x →ₗᵢ[ℝ] HermitianSum ℝ (Trivial X ℝ) E x :=
    HermitianSum.inr ℝ (Trivial X ℝ) x
  have hT₁ (x : X) : ‖T x‖ = 1 :=
    ((HermitianSum.inl (E₁ := Trivial X ℝ) ℝ E x).norm_map (1 : ℝ)).trans (norm_one (α := ℝ))
  have hTι (x : X) (v : E x) : ⟪T x, ι x v⟫_ℝ = 0 := by
    rw [HermitianSum.inner_apply, HermitianSum.toProd_inl, HermitianSum.toProd_inr,
      inner_zero_right, inner_zero_left, add_zero]
  have hone : Continuous fun x : X ↦ (⟨x, (1 : ℝ)⟩ : TotalSpace ℝ (Trivial X ℝ)) :=
    (Trivial.homeomorphProd X ℝ).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace (ℝ × F) (HermitianSum ℝ (Trivial X ℝ) E)) :=
    (HermitianSum.continuous_totalSpaceMk_inl F).comp hone
  have hι : Continuous fun v : TotalSpace F E ↦
      (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace (ℝ × F) (HermitianSum ℝ (Trivial X ℝ) E)) :=
    HermitianSum.continuous_totalSpaceMk_inr ℝ
  rw [← firstChernClass_stabilize hT₁ hTι hF' hT hι s,
    h X (ℝ × F) (HermitianSum ℝ (Trivial X ℝ) E) (s.stabilize hT₁ hTι hF' hT hι)]
  exact stiefelWhitneyClass_eq_of_inner_eq_zero (φ := fun x ↦ (ι x).toLinearMap) hT
    (fun x ↦ norm_ne_zero_iff.1 ((hT₁ x).trans_ne one_ne_zero)) hι (fun x ↦ (ι x).injective) hTι
    (by rw [hF', hF]) 2

private theorem holds (n : ℕ) [NeZero n] : Holds n := by
  have hn := NeZero.pos n
  obtain hn' | rfl | rfl : 3 ≤ n ∨ n = 2 ∨ n = 1 := by omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn'
    exact holds_add_three k
  · exact Holds.of_succ (n := 2) (holds_add_three 0)
  · exact Holds.of_succ (n := 1) (Holds.of_succ (n := 2) (holds_add_three 0))

/-- **The determinant line of a `Spinᶜ` structure reduces mod two to `w₂`.** For a `Spinᶜ`
structure `𝔰` on a real vector bundle `E` with fibre inner products over a compact Hausdorff base,
the image of `c₁(𝔰) ∈ H²(X; ℤ)` in `H²(X; 𝔽₂)` is the second Stiefel–Whitney class of `E`. -/
theorem singularCohomologyRingCoefficientMap_firstChernClass {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ F)] {n : ℕ} [NeZero n] (s : SpinCStructure F E n) :
    (TopCat.of X).singularCohomologyRingCoefficientMap (Int.castRingHom (ZMod 2)) 2
        ((TopCat.of X).uliftIntegralCohomologyEquiv 2 s.firstChernClass) =
      stiefelWhitneyClass F E V 2 := by
  obtain hX | ⟨⟨x⟩⟩ := isEmpty_or_nonempty X
  · have : IsEmpty (TopCat.of X) := hX
    have : Subsingleton (ModTwoCohomology (TopCat.of X) 2) :=
      ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty _ (ZMod 2) _ _ 2)
    exact Subsingleton.elim _ _
  -- A frame of the fibre over `x` identifies the rank `n` with the dimension of `F`.
  obtain ⟨p⟩ := s.nonempty_P x
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ F) :=
    ⟨(s.frameAt p).toLinearEquiv.finrank_eq.trans (VectorBundle.finrank_eq ℝ F E x)⟩
  exact (holds n X F E s).trans (stiefelWhitneyClass_modelSpace_eq 2)

end TauCeti.SpinCStructure

namespace TauCeti.SpinStructure

/-- **A bundle with a Spin structure has `w₂(E) = 0`**, over a compact Hausdorff base: the induced
`Spinᶜ` structure has first Chern class `0`. -/
theorem stiefelWhitneyClass_two_eq_zero {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ F)] {n : ℕ} [NeZero n] (s : SpinStructure F E n) :
    stiefelWhitneyClass F E V 2 = 0 := by
  rw [← s.toSpinC.singularCohomologyRingCoefficientMap_firstChernClass, s.firstChernClass_toSpinC,
    map_zero, map_zero]

end TauCeti.SpinStructure
