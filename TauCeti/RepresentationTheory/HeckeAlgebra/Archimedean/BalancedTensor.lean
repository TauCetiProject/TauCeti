/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Induced.FrobeniusReciprocity
public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.LieAction
public import TauCeti.RepresentationTheory.GKModule.Compatible
public import TauCeti.RepresentationTheory.GKModule.Hom

/-!
# The balanced tensor product `U(𝔤) ⊗_{U(𝔨)} R(K)` and its action on `(𝔤, K)`-modules

Let `K` be a compact Lie group with Lie algebra `𝔨`, let `R(K)` be its Hecke algebra of matrix
coefficients under convolution (`TauCeti.CompactHeckeAlgebra`), and let `ι : 𝔨 → 𝔤` be a
homomorphism into a Lie algebra over `𝕜 = ℝ` or `ℂ`. The Lie algebra `𝔨` acts on `R(K)` by
differentiating left translation. This file constructs the balanced tensor product
`U(𝔤) ⊗_{U(𝔨)} R(K)`, in which `u * ι X ⊗ a = u ⊗ X · a`, and its action on compatible
`(𝔤, K)`-modules, `(u ⊗ a) · v = u · (a · v)`.

The space itself is defined for any Lie group `K`, with `R(K)` the space of matrix coefficients of
`K`; right multiplication by `R(K)` and the action on modules need `K` compact.

For the complexified Lie algebra `𝔤` of a real reductive group with maximal compact subgroup `K`,
this space is an algebraic model of the Hecke algebra of the pair `(𝔤, K)`, which is defined through
distributions in `TauCeti.archimedeanHeckeAlgebra`. This file does not compare the two. It does not
construct the product either, which involves the adjoint action of `K` on `U(𝔤)` and is not that of
the tensor product of the two algebras.

The actions of `𝕜` and `𝔤` on the balanced tensor product, by left multiplication, are the scoped
instances of `TauCeti.BalancedExtension.LieAction`.

## Main definitions

* `TauCeti.HeckeTensor`: the `U(𝔤)`-module `U(𝔤) ⊗_{U(𝔨)} R(K)`.
* `TauCeti.HeckeTensor.mulRight`: right multiplication by elements of `R(K)`.
* `TauCeti.HeckeTensor.oneTmulEquiv`: if `𝔤` is the extension of scalars of `𝔨`, the isomorphism
  `a ↦ 1 ⊗ a` from `R(K)` to `U(𝔤) ⊗_{U(𝔨)} R(K)`.
* `TauCeti.GKModule.IsCompatible.heckeTensorAction`: the action on a compatible `(𝔤, K)`-module.

## Main statements

* `TauCeti.HeckeTensor.tmul_lie`, `TauCeti.HeckeTensor.tmul_one_tmul_lie`: the balancing relation
  `u ⊗ X · a = u * ι X ⊗ a`.
* `TauCeti.GKModule.IsCompatible.heckeTensorAction_tmul`: `(u ⊗ a) · v = u · (a · v)`.
* `TauCeti.GKModule.IsCompatible.heckeTensorAction_mulRight`: `(t * b) · v = t · (b · v)`.
* `TauCeti.GKModule.IsCompatible.map_heckeTensorAction`: naturality in the module.
* `TauCeti.GKModule.IsCompatible.exists_heckeTensorAction_eq_self`: every vector is fixed by some
  `1 ⊗ e_S`, with `e_S` the idempotent of a finite set of irreducible types of `K`.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold TensorProduct TauCeti.BalancedExtension.LieAction

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
  [IsTopologicalGroup K]

namespace TauCeti

/-! ### The balanced tensor product -/

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra 𝕜 𝔤] [LieAlgebra ℝ 𝔤] [IsScalarTower ℝ 𝕜 𝔤]

variable (𝕜) in
/-- **The balanced tensor product `U(𝔤) ⊗_{U(𝔨)} R(K)`** for a homomorphism `ι` from the Lie algebra
`𝔨` of `K` to `𝔤`, as a left `U(𝔤)`-module. Here `U(𝔨)` is the enveloping algebra over `𝕜` of
`𝕜 ⊗ 𝔨`; it acts on `U(𝔤)` on the right through `ι` and on `R(K)` by differentiating left
translation. -/
abbrev HeckeTensor (ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤) : Type _ :=
  BalancedExtension (RingHomClass.toRingHom
    (UniversalEnvelopingAlgebra.map 𝕜 (ι.liftBaseChange 𝕜))) (CompactHeckeAlgebra 𝕜 K)

namespace HeckeTensor

open BalancedExtension (tmul)

/-- **The balancing relation** over `𝕜 ⊗ 𝔨`: `u ⊗ y · a = u * ι y ⊗ a`, where `ι` is extended
linearly. -/
theorem tmul_lie {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤} (u : UniversalEnvelopingAlgebra 𝕜 𝔤)
    (y : 𝕜 ⊗[ℝ] GroupLieAlgebra I K) (a : CompactHeckeAlgebra 𝕜 K) :
    (tmul _ u ⁅y, a⁆ : HeckeTensor 𝕜 ι) =
      tmul _ (u * _root_.UniversalEnvelopingAlgebra.ι 𝕜 (ι.liftBaseChange 𝕜 y)) a := by
  rw [← CompactHeckeAlgebra.ι_smul, BalancedExtension.tmul_smul, RingHom.coe_coe,
    UniversalEnvelopingAlgebra.map_ι]

/-- **The balancing relation** over `𝔨`: `u ⊗ X · a = u * ι X ⊗ a`. -/
theorem tmul_one_tmul_lie {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤} (u : UniversalEnvelopingAlgebra 𝕜 𝔤)
    (X : GroupLieAlgebra I K) (a : CompactHeckeAlgebra 𝕜 K) :
    (tmul _ u ⁅(1 : 𝕜) ⊗ₜ[ℝ] X, a⁆ : HeckeTensor 𝕜 ι) =
      tmul _ (u * _root_.UniversalEnvelopingAlgebra.ι 𝕜 (ι X)) a := by
  rw [tmul_lie, LieHom.liftBaseChange_tmul, one_smul]

section MulRight

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}

/-- **Right multiplication** by an element `b` of the Hecke algebra of `K` on
`U(𝔤) ⊗_{U(𝔨)} R(K)`: the `U(𝔤)`-linear map `u ⊗ a ↦ u ⊗ (a * b)`. -/
def mulRight (b : CompactHeckeAlgebra 𝕜 K) :
    HeckeTensor 𝕜 ι →ₗ[UniversalEnvelopingAlgebra 𝕜 𝔤] HeckeTensor 𝕜 ι :=
  BalancedExtension.map _ (CompactHeckeAlgebra.mulRightEnveloping I b)

@[simp]
theorem mulRight_tmul (b : CompactHeckeAlgebra 𝕜 K) (u : UniversalEnvelopingAlgebra 𝕜 𝔤)
    (a : CompactHeckeAlgebra 𝕜 K) :
    mulRight (ι := ι) b (tmul _ u a) = tmul _ u (a * b) := by
  simp [mulRight]

@[simp]
theorem mulRight_zero (t : HeckeTensor 𝕜 ι) : mulRight 0 t = 0 := by
  induction t using BalancedExtension.induction_on with
  | tmul u c => simp
  | add s t hs ht => rw [map_add, hs, ht, add_zero]

/-- Right multiplication is additive in the element of `R(K)`. -/
@[simp]
theorem mulRight_add (a b : CompactHeckeAlgebra 𝕜 K) (t : HeckeTensor 𝕜 ι) :
    mulRight (a + b) t = mulRight a t + mulRight b t := by
  induction t using BalancedExtension.induction_on with
  | tmul u c =>
    rw [mulRight_tmul, mulRight_tmul, mulRight_tmul, mul_add, BalancedExtension.tmul_add]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, add_add_add_comm]

/-- Right multiplication is `𝕜`-linear in the element of `R(K)`. -/
@[simp]
theorem mulRight_smul (c : 𝕜) (b : CompactHeckeAlgebra 𝕜 K) (t : HeckeTensor 𝕜 ι) :
    mulRight (c • b) t = c • mulRight b t := by
  induction t using BalancedExtension.induction_on with
  | tmul u a =>
    rw [mulRight_tmul, mulRight_tmul, mul_smul_comm, BalancedExtension.tmul_smul',
      BalancedExtension.smul_tmul']
  | add s t hs ht => simp only [map_add, hs, ht, smul_add]

/-- Right multiplications compose in the opposite order: `(t * a) * b = t * (a * b)`. -/
@[simp]
theorem mulRight_mulRight (a b : CompactHeckeAlgebra 𝕜 K) (t : HeckeTensor 𝕜 ι) :
    mulRight b (mulRight a t) = mulRight (a * b) t := by
  induction t using BalancedExtension.induction_on with
  | tmul u c => simp [mul_assoc]
  | add s t hs ht => simp only [map_add, hs, ht]

end MulRight

/-- **If `𝔤` is the extension of scalars of `𝔨`, the balanced tensor product collapses to `R(K)`**:
`a ↦ 1 ⊗ a` is an isomorphism from `R(K)` to `U(𝔤) ⊗_{U(𝔨)} R(K)`. -/
def oneTmulEquiv {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}
    (hι : Function.Bijective (ι.liftBaseChange 𝕜)) :
    CompactHeckeAlgebra 𝕜 K ≃ₗ[𝕜] HeckeTensor 𝕜 ι :=
  have h : Function.Bijective (RingHomClass.toRingHom
      (UniversalEnvelopingAlgebra.map 𝕜 (ι.liftBaseChange 𝕜))) := by
    rw [RingHom.coe_coe]
    exact UniversalEnvelopingAlgebra.map_bijective_of_bijective 𝕜 _ hι
  (BalancedExtension.untwistEquiv h).symm.toLinearEquiv fun c a ↦ by
    rw [BalancedExtension.untwistEquiv_symm_apply, BalancedExtension.untwistEquiv_symm_apply,
      BalancedExtension.tmul_smul', BalancedExtension.smul_tmul']

@[simp]
theorem oneTmulEquiv_apply {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}
    (hι : Function.Bijective (ι.liftBaseChange 𝕜)) (a : CompactHeckeAlgebra 𝕜 K) :
    oneTmulEquiv hι a = tmul _ 1 a := by
  rw [oneTmulEquiv, AddEquiv.coe_toLinearEquiv, BalancedExtension.untwistEquiv_symm_apply]

/-- The collapse is linear over the enveloping algebra of `𝕜 ⊗ 𝔨`, which acts on
`U(𝔤) ⊗_{U(𝔨)} R(K)` through `ι`. -/
theorem oneTmulEquiv_smul {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}
    (hι : Function.Bijective (ι.liftBaseChange 𝕜))
    (u : UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K))
    (a : CompactHeckeAlgebra 𝕜 K) :
    oneTmulEquiv hι (u • a) =
      UniversalEnvelopingAlgebra.map 𝕜 (ι.liftBaseChange 𝕜) u • oneTmulEquiv hι a := by
  rw [oneTmulEquiv_apply, oneTmulEquiv_apply, BalancedExtension.one_tmul_smul, RingHom.coe_coe]

/-- The inverse of the collapse sends `u ⊗ a` to `u · a`, for `u` read in the enveloping algebra of
`𝕜 ⊗ 𝔨` through the isomorphism `ι`. -/
@[simp]
theorem oneTmulEquiv_symm_tmul {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}
    (hι : Function.Bijective (ι.liftBaseChange 𝕜)) (u : UniversalEnvelopingAlgebra 𝕜 𝔤)
    (a : CompactHeckeAlgebra 𝕜 K) :
    (oneTmulEquiv hι).symm (tmul _ u a) =
      (UniversalEnvelopingAlgebra.mapEquiv 𝕜 (LieEquiv.ofBijective _ hι)).symm u • a := by
  let e := UniversalEnvelopingAlgebra.mapEquiv 𝕜 (LieEquiv.ofBijective _ hι)
  have he (w) : UniversalEnvelopingAlgebra.map 𝕜 (ι.liftBaseChange 𝕜) w = e w := by
    rw [← AlgEquiv.coe_toAlgHom, UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
    -- The homomorphism underlying `LieEquiv.ofBijective f h` is `f`, by definition.
    rfl
  rw [LinearEquiv.symm_apply_eq, oneTmulEquiv_smul, he, AlgEquiv.apply_symm_apply,
    oneTmulEquiv_apply, BalancedExtension.smul_tmul, mul_one]

@[simp]
theorem oneTmulEquiv_symm_map_smul {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}
    (hι : Function.Bijective (ι.liftBaseChange 𝕜))
    (u : UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K)) (t : HeckeTensor 𝕜 ι) :
    (oneTmulEquiv hι).symm (UniversalEnvelopingAlgebra.map 𝕜 (ι.liftBaseChange 𝕜) u • t) =
      u • (oneTmulEquiv hι).symm t := by
  rw [LinearEquiv.symm_apply_eq, oneTmulEquiv_smul, LinearEquiv.apply_symm_apply]

end HeckeTensor

/-! ### The action on compatible `(𝔤, K)`-modules -/

namespace GKModule.IsCompatible

open BalancedExtension (tmul)

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {Ad : Representation 𝕜 K 𝔤} [Ad.IsLieAction]
  {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [LieRingModule 𝔤 V] [LieModule 𝕜 𝔤 V]
  [AddCommGroup W] [Module 𝕜 W] [LieRingModule 𝔤 W] [LieModule 𝕜 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W} {ι : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}

/-- On a compatible `(𝔤, K)`-module, `(u · a) · v = u · (a · v)` for `u` in the enveloping algebra
of `𝕜 ⊗ Lie K`, which acts on the module through `ι`. -/
theorem heckeAction_enveloping_smul (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤))
    (u : UniversalEnvelopingAlgebra 𝕜 (𝕜 ⊗[ℝ] GroupLieAlgebra I K))
    (a : CompactHeckeAlgebra 𝕜 K) (v : V) :
    hM.isContinuousGFinite.heckeAction (u • a) v =
      UniversalEnvelopingAlgebra.representation 𝕜 𝔤 V
        (UniversalEnvelopingAlgebra.map 𝕜 (ι.liftBaseChange 𝕜) u)
        (hM.isContinuousGFinite.heckeAction a v) := by
  let T := (hM.isContinuousGFinite.heckeOrbitMap v).toLinearMap
  have hT (b : CompactHeckeAlgebra 𝕜 K) : T b = hM.isContinuousGFinite.heckeAction b v := by
    simp [T]
  rw [CompactHeckeAlgebra.enveloping_smul_def, ← hT, ← hT]
  refine UniversalEnvelopingAlgebra.map_representation_of_map_lie _ T (fun y a ↦ ?_) u a
  rw [hT, hT, hM.isContinuousGFinite.heckeAction_lie, hM.derivedAction_apply,
    ← LieHom.coe_liftBaseChange, LieHom.coe_toLinearMap]

/-- **The action of `U(𝔤) ⊗_{U(𝔨)} R(K)` on a compatible `(𝔤, K)`-module**,
`(u ⊗ a) · v = u · (a · v)`. -/
def heckeTensorAction (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤)) :
    HeckeTensor 𝕜 ι →ₗ[𝕜] Module.End 𝕜 V :=
  let _ : Module (UniversalEnvelopingAlgebra 𝕜 𝔤) V := UniversalEnvelopingAlgebra.asModule 𝕜 𝔤 V
  have : IsScalarTower 𝕜 (UniversalEnvelopingAlgebra 𝕜 𝔤) V :=
    UniversalEnvelopingAlgebra.isScalarTower_asModule 𝕜 𝔤 V
  (BalancedExtension.lift
    { toFun a := hM.isContinuousGFinite.heckeAction a
      map_add' := map_add _
      map_smul' u a := LinearMap.ext fun v ↦ by
        rw [hM.heckeAction_enveloping_smul, LinearMap.smul_apply,
          UniversalEnvelopingAlgebra.asModule_smul_def, RingHom.coe_coe] }).restrictScalars 𝕜

/-- **The action on pure tensors**: `(u ⊗ a) · v = u · (a · v)`. -/
@[simp]
theorem heckeTensorAction_tmul (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤))
    (u : UniversalEnvelopingAlgebra 𝕜 𝔤) (a : CompactHeckeAlgebra 𝕜 K) (v : V) :
    hM.heckeTensorAction (tmul _ u a) v = UniversalEnvelopingAlgebra.representation 𝕜 𝔤 V u
      (hM.isContinuousGFinite.heckeAction a v) := by
  let _ : Module (UniversalEnvelopingAlgebra 𝕜 𝔤) V := UniversalEnvelopingAlgebra.asModule 𝕜 𝔤 V
  have : IsScalarTower 𝕜 (UniversalEnvelopingAlgebra 𝕜 𝔤) V :=
    UniversalEnvelopingAlgebra.isScalarTower_asModule 𝕜 𝔤 V
  rw [heckeTensorAction, LinearMap.restrictScalars_apply, BalancedExtension.lift_tmul,
    LinearMap.smul_apply, UniversalEnvelopingAlgebra.asModule_smul_def]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

/-- The action is linear over the enveloping algebra of `𝔤`: `(u * t) · v = u · (t · v)`. -/
@[simp]
theorem heckeTensorAction_smul (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤))
    (u : UniversalEnvelopingAlgebra 𝕜 𝔤) (t : HeckeTensor 𝕜 ι) (v : V) :
    hM.heckeTensorAction (u • t) v =
      UniversalEnvelopingAlgebra.representation 𝕜 𝔤 V u (hM.heckeTensorAction t v) := by
  induction t using BalancedExtension.induction_on with
  | tmul u' a => simp
  | add s t hs ht => simp only [smul_add, map_add, LinearMap.add_apply, hs, ht]

/-- The action is equivariant for `𝔤`: `(X * t) · v = X · (t · v)`. -/
@[simp]
theorem heckeTensorAction_lie (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤))
    (X : 𝔤) (t : HeckeTensor 𝕜 ι) (v : V) :
    hM.heckeTensorAction ⁅X, t⁆ v = ⁅X, hM.heckeTensorAction t v⁆ := by
  rw [← BalancedExtension.LieAction.ι_smul (R := 𝕜), heckeTensorAction_smul,
    UniversalEnvelopingAlgebra.representation_ι_apply]

/-- **Right multiplication by `R(K)` acts first**: `(t * b) · v = t · (b · v)`. -/
@[simp]
theorem heckeTensorAction_mulRight (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤))
    (t : HeckeTensor 𝕜 ι) (b : CompactHeckeAlgebra 𝕜 K) (v : V) :
    hM.heckeTensorAction (HeckeTensor.mulRight b t) v =
      hM.heckeTensorAction t (hM.isContinuousGFinite.heckeAction b v) := by
  induction t using BalancedExtension.induction_on with
  | tmul u a => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- **Naturality**: morphisms of compatible `(𝔤, K)`-modules commute with the action. -/
theorem map_heckeTensorAction (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤))
    (hN : N.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤)) (φ : GKModule.Hom M N)
    (t : HeckeTensor 𝕜 ι) (v : V) :
    φ (hM.heckeTensorAction t v) = hN.heckeTensorAction t (φ v) := by
  induction t using BalancedExtension.induction_on with
  | tmul u a =>
    have h := hM.isContinuousGFinite.map_heckeAction hN.isContinuousGFinite
      φ.toIntertwiningMap a v
    rw [GKModule.Hom.coe_toIntertwiningMap] at h
    rw [heckeTensorAction_tmul, heckeTensorAction_tmul, ← h]
    simpa only [GKModule.Hom.coe_toLieModuleHom] using
      UniversalEnvelopingAlgebra.map_representation (f := φ.toLieModuleHom) (u := u) (m := _) ..
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- **The action is nondegenerate**: over an algebraically closed field, for a skeleton of the
unitary dual of `K`, every vector is fixed by `1 ⊗ e_S` for a finite set `S` of types. -/
theorem exists_heckeTensorAction_eq_self [IsAlgClosed 𝕜]
    (hM : M.IsCompatible (ι : GroupLieAlgebra I K →ₗ[ℝ] 𝔤)) {J : Type*}
    {models : J → IrrepModel 𝕜 K} (h : IsIrrepSkeleton models) (v : V) :
    ∃ S, hM.heckeTensorAction
      (tmul _ 1 (CompactHeckeAlgebra.finiteTypeIdempotent models S)) v = v := by
  simpa using hM.isContinuousGFinite.exists_finiteTypeIdempotent_heckeAction_eq_self h v

end GKModule.IsCompatible

end TauCeti
