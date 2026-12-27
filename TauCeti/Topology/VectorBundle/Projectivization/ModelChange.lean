/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney

import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Associated
import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Changing the model space of a projectivization

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` with fibre inner products. Its projectivization
`P(E) = TauCeti.ProjectiveBundle 𝕜 F E V` is built from the orthonormal frames of `E` modelled on an
auxiliary inner product space `V` of the rank of `E`. A point of `P(E)` over `b` is a line of `E b`
(`TauCeti.ProjectiveBundle.fiberHomeomorph`), whatever `V` is. So for a second such space `V'`,
sending a point of `P(E)` built on `V` to the point built on `V'` representing the same line is a
homeomorphism over `B` (`TauCeti.ProjectiveBundle.modelChangeHomeomorph`). In a frame it reads
`[φ, ℓ] ↦ [φ ∘ e⁻¹, e ℓ]` for any linear isometric equivalence `e : V ≃ V'`
(`TauCeti.ProjectiveBundle.modelChange_mk`), which is how its continuity is proved: a point
`[φ, ℓ]` depends continuously on the pair `(φ, ℓ)`, and the pairs form a quotient map onto `P(E)`.

The homeomorphism keeps tautological lines
(`TauCeti.ProjectiveBundle.tautologicalLine_modelChange`), so it restricts to an isomorphism of
the tautological line bundles (`TauCeti.ProjectiveBundle.tautologicalModelChangeEquiv`). Over
`𝕜 = ℝ`, Euler classes are natural for such isomorphisms and mod `2` Thom classes are unique, so it
pulls the line class back to the line class
(`TauCeti.ProjectiveBundle.singularCohomologyMap_modelChangeHomeomorph_modTwoLineClass`). It
therefore carries the projective relation `aⁿ = ∑ π^* wᵢ(E) ⌣ aⁿ⁻ⁱ` defining the Stiefel–Whitney
classes from one model space to the other, and the classes do not depend on the model space:
`wᵢ(E)` computed with `V` equals `wᵢ(E)` computed with `V'`
(`TauCeti.stiefelWhitneyClass_modelSpace_eq`).

## Main definitions

* `TauCeti.ProjectiveBundle.modelChange V' y`: the point of `P(E)` built on `V'` representing the
  same line as `y`.
* `TauCeti.ProjectiveBundle.modelChangeHomeomorph V V'`: the change of model space as a
  homeomorphism of projectivizations over `B`.

## Main results

* `TauCeti.ProjectiveBundle.modelChange_mk`: in a frame, `[φ, ℓ] ↦ [φ ∘ e⁻¹, e ℓ]`.
* `TauCeti.ProjectiveBundle.tautologicalLine_modelChange`: the tautological line is unchanged.
* `TauCeti.ProjectiveBundle.modelChange_self`, `TauCeti.ProjectiveBundle.modelChange_modelChange`:
  changing to the same model space is the identity, and two changes compose to one.
* `TauCeti.ProjectiveBundle.continuous_modelChange`: the change of model space is continuous.
* `TauCeti.ProjectiveBundle.tautologicalModelChangeEquiv`,
  `TauCeti.ProjectiveBundle.continuous_tautologicalModelChangeEquiv`: it restricts to an
  isomorphism of the tautological line bundles.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_modelChangeHomeomorph_modTwoLineClass`: it pulls
  the line class back to the line class.
* `TauCeti.stiefelWhitneyClass_modelSpace_eq`: the Stiefel–Whitney classes do not depend on the
  model space.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the Stiefel–Whitney classes from the projective relation, with `P(E)` the space of
  lines in the fibres of `E`).
* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 17, §2 (the projective bundle associated with a vector bundle).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti

namespace ProjectiveBundle

section ModelChange

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 F)]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace 𝕜 V'] [CompleteSpace V']
  [FiniteDimensional 𝕜 V'] [Fact (finrank 𝕜 V' = finrank 𝕜 F)]
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace 𝕜 V''] [CompleteSpace V'']
  [FiniteDimensional 𝕜 V''] [Fact (finrank 𝕜 V'' = finrank 𝕜 F)]

variable (V') in
/-- **Changing the model space of `P(E)`.** The point of the projectivization built on frames
modelled on `V'` that represents the same line of `E` as the point `y` of the projectivization built
on `V` (`TauCeti.ProjectiveBundle.fiberHomeomorph_modelChange`). Its body is exposed so that the
base point of `modelChange V' y` is definitionally that of `y`, which the statements comparing the
tautological lines need. -/
@[expose] def modelChange (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    TotalSpace (ℙ 𝕜 V') (ProjectiveBundle 𝕜 F E V') :=
  ⟨y.proj, (fiberHomeomorph y.proj).symm (fiberHomeomorph y.proj y.snd)⟩

/-- The change of model space lies over the identity of the base. -/
@[simp]
theorem proj_modelChange (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    (modelChange V' y).proj = y.proj :=
  (rfl)

/-- **The change of model space keeps the line.** The point `modelChange V' y` represents the same
line of `E` as `y`. -/
@[simp]
theorem fiberHomeomorph_modelChange (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    fiberHomeomorph y.proj (modelChange V' y).snd = fiberHomeomorph y.proj y.snd :=
  (fiberHomeomorph y.proj).apply_symm_apply _

/-- **The change of model space keeps the tautological line.** -/
@[simp]
theorem tautologicalLine_modelChange (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    tautologicalLine (modelChange V' y) = tautologicalLine y := by
  rw [tautologicalLine_def, tautologicalLine_def]
  exact congrArg Projectivization.submodule (fiberHomeomorph_modelChange y)

/-- Changing the model space from `V` to `V` is the identity. -/
@[simp]
theorem modelChange_self (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    modelChange V y = y :=
  congrArg (TotalSpace.mk y.proj) ((fiberHomeomorph y.proj).symm_apply_apply y.snd)

/-- Changing the model space to `V'` and then to `V''` is changing it to `V''`. -/
@[simp]
theorem modelChange_modelChange (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    modelChange V'' (modelChange V' y) = modelChange V'' y :=
  congrArg (TotalSpace.mk y.proj) <| congrArg (fiberHomeomorph y.proj).symm
    (fiberHomeomorph_modelChange (V' := V') y)

/-- **The change of model space in a frame.** For a linear isometric equivalence `e : V ≃ V'`, the
class `[φ, ℓ]` of a frame `φ : V ≃ E b` and a line `ℓ` of `V` goes to the class `[φ ∘ e⁻¹, e ℓ]`:
both represent the line `φ ℓ` of `E b`. -/
theorem modelChange_mk (e : V ≃ₗᵢ[𝕜] V') {b : B} (φ : OrthonormalFrameBundle.Fiber 𝕜 F E V b)
    (ℓ : ℙ 𝕜 V) :
    modelChange V' ⟨b, AssociatedBundle.mk (unitary (V →L[𝕜] V)) φ ℓ⟩ =
      ⟨b, AssociatedBundle.mk (unitary (V' →L[𝕜] V'))
        (OrthonormalFrameBundle.Fiber.ofFrame (e.symm.trans φ.frame))
        (e.toLinearEquiv.mapProjectivization ℓ)⟩ := by
  refine congrArg (TotalSpace.mk b) ((fiberHomeomorph b).symm_apply_eq.2 ?_)
  rw [fiberHomeomorph_mk, fiberHomeomorph_mk, LinearEquiv.mapProjectivization_mapProjectivization,
    OrthonormalFrameBundle.Fiber.frame_ofFrame]
  have h : e.toLinearEquiv.trans (e.symm.trans φ.frame).toLinearEquiv = φ.frame.toLinearEquiv :=
    LinearEquiv.ext fun v ↦ by simp
  rw [h]

variable (V') in
/-- **The change of model space is continuous.** The map `modelChange V'` from the projectivization
built on `V` to the one built on `V'` is continuous. -/
theorem continuous_modelChange :
    Continuous (modelChange (𝕜 := 𝕜) (F := F) (E := E) (V := V) V') := by
  -- In a frame the map is `[φ, ℓ] ↦ [φ ∘ e⁻¹, e ℓ]` (`modelChange_mk`), which depends continuously
  -- on the pair `(φ, ℓ)`; and `(φ, ℓ) ↦ [φ, ℓ]` is a quotient map onto `P(E)`.
  let e : V ≃ₗᵢ[𝕜] V' := (stdOrthonormalBasis 𝕜 V).equiv (stdOrthonormalBasis 𝕜 V')
    (finCongr ((Fact.out : finrank 𝕜 V = finrank 𝕜 F).trans (Fact.out : finrank 𝕜 V' = _).symm))
  rw [(AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk (unitary (V →L[𝕜] V))
    (OrthonormalFrameBundle.Fiber 𝕜 F E V) (ℙ 𝕜 V)).isQuotientMap.continuous_iff]
  have hφ : Continuous fun x : TotalSpace (unitary (V →L[𝕜] V))
      (OrthonormalFrameBundle.Fiber 𝕜 F E V) × ℙ 𝕜 V ↦
      TotalSpace.mk' (unitary (V' →L[𝕜] V')) x.1.proj
        (OrthonormalFrameBundle.Fiber.ofFrame (F := F) (e.symm.trans x.1.snd.frame)) :=
    OrthonormalFrameBundle.continuous_totalSpace_iff.2 fun v ↦
      OrthonormalFrameBundle.continuous_totalSpace_frame_apply.comp
        (continuous_fst.prodMk continuous_const : Continuous fun x : TotalSpace
          (unitary (V →L[𝕜] V)) (OrthonormalFrameBundle.Fiber 𝕜 F E V) × ℙ 𝕜 V ↦ (x.1, e.symm v))
  refine (hφ.totalSpaceMk_associatedBundleMk
    ((e.toLinearEquiv.continuous_mapProjectivization e.continuous).comp continuous_snd)).congr
    fun ⟨⟨b, φ⟩, ℓ⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [modelChange_mk e φ ℓ]

variable (V V') in
/-- **The change of model space** as a homeomorphism over `B` from the projectivization of `E`
built on frames modelled on `V` to the one built on frames modelled on `V'`. -/
def modelChangeHomeomorph :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) ≃ₜ
      TotalSpace (ℙ 𝕜 V') (ProjectiveBundle 𝕜 F E V') where
  toFun := modelChange (𝕜 := 𝕜) (F := F) (E := E) V'
  invFun := modelChange (𝕜 := 𝕜) (F := F) (E := E) V
  left_inv y := (modelChange_modelChange y).trans (modelChange_self y)
  right_inv y := (modelChange_modelChange y).trans (modelChange_self y)
  continuous_toFun := continuous_modelChange V'
  continuous_invFun := continuous_modelChange V

@[simp]
theorem coe_modelChangeHomeomorph :
    ⇑(modelChangeHomeomorph (𝕜 := 𝕜) (F := F) (E := E) V V') = modelChange V' :=
  (rfl)

@[simp]
theorem modelChangeHomeomorph_symm :
    (modelChangeHomeomorph (𝕜 := 𝕜) (F := F) (E := E) V V').symm = modelChangeHomeomorph V' V :=
  (rfl)

@[simp]
theorem modelChangeHomeomorph_refl :
    modelChangeHomeomorph (𝕜 := 𝕜) (F := F) (E := E) V V = Homeomorph.refl _ :=
  Homeomorph.ext modelChange_self

@[simp]
theorem modelChangeHomeomorph_trans :
    (modelChangeHomeomorph (𝕜 := 𝕜) (F := F) (E := E) V V').trans (modelChangeHomeomorph V' V'') =
      modelChangeHomeomorph V V'' :=
  Homeomorph.ext modelChange_modelChange

/-- **The change of model space on tautological lines.** The tautological line of `y` is that of
`modelChange V y` (`TauCeti.ProjectiveBundle.tautologicalLine_modelChange`): the identity of
`E y.proj` restricts to an isomorphism of the fibres of the two tautological line bundles. -/
def tautologicalModelChangeEquiv
    (y : TotalSpace (ℙ 𝕜 V') (ProjectiveBundle 𝕜 F E V')) :
    TautologicalBundle 𝕜 F E V' y ≃L[𝕜] TautologicalBundle 𝕜 F E V (modelChange V y) :=
  ContinuousLinearEquiv.ofEq _ _ <| Submodule.ext fun _ ↦ mem_pullbackTautologicalLine_iff.trans <|
    (tautologicalLine_modelChange (V' := V) y).symm ▸ mem_pullbackTautologicalLine_iff.symm

/-- The isomorphism `TauCeti.ProjectiveBundle.tautologicalModelChangeEquiv` is the identity on the
underlying vectors of `E y.proj`. -/
@[simp]
theorem coe_tautologicalModelChangeEquiv_apply
    (y : TotalSpace (ℙ 𝕜 V') (ProjectiveBundle 𝕜 F E V')) (v : TautologicalBundle 𝕜 F E V' y) :
    (tautologicalModelChangeEquiv (V := V) y v).val = v.val :=
  (rfl)

/-- The inverse of `TauCeti.ProjectiveBundle.tautologicalModelChangeEquiv` is the identity on the
underlying vectors of `E y.proj`. -/
@[simp]
theorem coe_tautologicalModelChangeEquiv_symm_apply
    (y : TotalSpace (ℙ 𝕜 V') (ProjectiveBundle 𝕜 F E V'))
    (v : TautologicalBundle 𝕜 F E V (modelChange V y)) :
    ((tautologicalModelChangeEquiv (V := V) y).symm v).val = v.val :=
  (rfl)

/-- The isomorphism of tautological lines over the change of model space is continuous on total
spaces: the total spaces of the tautological line bundles are subspaces of `P(E) × E`. -/
theorem continuous_tautologicalModelChangeEquiv :
    Continuous fun v : TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F E V') ↦
      TotalSpace.mk' (Fin 1 → 𝕜) (E := TautologicalBundle 𝕜 F E V) (modelChange V v.proj)
        (tautologicalModelChangeEquiv v.proj v.snd) := by
  refine (isEmbedding_totalSpace_subbundle F (Fin 1 → 𝕜)
    (pullbackTautologicalLine 𝕜 F E V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff.2
    (((continuous_modelChange V).comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact continuous_tautologicalBundle_inclusion (𝕜 := 𝕜) (F := F) (E := E) (V := V')

end ModelChange

/-! ### The line class -/

section LineClass

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ F)]

/-- **The change of model space preserves the line class.** Changing the model space of `P(E)`
from `V'` to `V` pulls the line class back to the line class. -/
theorem singularCohomologyMap_modelChangeHomeomorph_modTwoLineClass :
    TopCat.singularCohomologyMap (TopCat.ofHom (modelChangeHomeomorph V' V).toContinuousMap) 1
      (modTwoLineClass F E V) = modTwoLineClass F E V' := by
  obtain ⟨u, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ F E V) (ZMod 2)).exists
  have hψ :=
    continuous_tautologicalModelChangeEquiv (𝕜 := ℝ) (F := F) (E := E) (V := V) (V' := V')
  -- Pulling the Thom class back along the isomorphism of tautological line bundles over the change
  -- of model space gives a Thom class of the tautological line bundle built on `V'`, whose Euler
  -- class is the pull-back of the Euler class.
  have key := (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise
      (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (g := (modelChangeHomeomorph V' V).toContinuousMap) hψ (finrank ℝ (Fin 1 → ℝ))) u).trans
      (ConcreteCategory.comp_apply _ _ _))
  rw [singularCohomologyMap_modTwoLineClass _ hu,
    modTwoLineClass_eq
      (hu.thomPairMapOfFiberwise (g := (modelChangeHomeomorph V' V).toContinuousMap) hψ),
    key]
  -- Both sides are the same `finrank_fin_fun ▸` cast of the same class, elaborated separately in
  -- `singularCohomologyMap_modTwoLineClass` and in `modTwoLineClass_eq`.
  rfl

end LineClass

end ProjectiveBundle

/-! ### Independence of the Stiefel–Whitney classes from the model space -/

variable {B : Type} [TopologicalSpace B] [CompactSpace B] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]
  {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [FiniteDimensional ℝ V'] [Fact (finrank ℝ V' = finrank ℝ F)]

open ProjectiveBundle in
/-- **The Stiefel–Whitney classes do not depend on the model space.** The classes `wᵢ(E)` defined
through the projectivization built on frames modelled on `V` are those defined through frames
modelled on any other inner product space `V'` of the rank of `E`. -/
theorem stiefelWhitneyClass_modelSpace_eq (i : ℕ) :
    stiefelWhitneyClass F E V i = stiefelWhitneyClass F E V' i := by
  rcases i with _ | i
  · rw [stiefelWhitneyClass_zero, stiefelWhitneyClass_zero]
  by_cases hi : i + 1 ≤ finrank ℝ F
  swap
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega),
      stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega)]
  obtain ⟨N, hN⟩ : ∃ N, finrank ℝ F = N + 1 := ⟨finrank ℝ F - 1, by omega⟩
  let m : TopCat.of (TotalSpace (ℙ ℝ V') (ProjectiveBundle ℝ F E V')) ⟶
      TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)) :=
    TopCat.ofHom (modelChangeHomeomorph V' V).toContinuousMap
  -- The change of model space lies over the identity of `B`.
  have hm : m ≫ projHom ℝ F E V = projHom ℝ F E V' := rfl
  refine (singularCohomologyPow_modTwoLineClass_eq_sum_iff (E := E) (V := V') hN
    (fun j ↦ stiefelWhitneyClass F E V (j + 1))).1 ?_ ⟨i, by omega⟩
  -- Pull the projective relation built on `V` back along the change of model space.
  have h := congrArg (TopCat.singularCohomologyMap m (N + 1))
    (singularCohomologyPow_modTwoLineClass_eq_sum (E := E) (V := V) hN)
  rw [TopCat.singularCohomologyMap_singularCohomologyPow,
    singularCohomologyMap_modelChangeHomeomorph_modTwoLineClass, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TopCat.singularCup_naturality, TopCat.singularCohomologyMap_singularCohomologyPow,
    singularCohomologyMap_modelChangeHomeomorph_modTwoLineClass, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, hm]

end TauCeti
