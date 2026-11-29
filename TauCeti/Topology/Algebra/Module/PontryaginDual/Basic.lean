/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Algebra.Module.LinearMap.Precomp
import TauCeti.Topology.CompactOpen

/-!
# The compact-open topological dual of a module

For a semiring `R` and topological `R`-semimodules `E` and `M`, `TauCeti.ModulePontryaginDual R E M`
is the type of continuous `R`-linear maps `M →L[R] E` equipped with the compact-open topology
induced from `C(M, E)`. When `E` and `M` are additive groups with `E` a topological additive
group, `ModulePontryaginDual R E M` is a topological additive group under pointwise operations,
and any commuting `S`-action on `E` with `ContinuousConstSMul S E` induces a pointwise
`S`-module structure (in particular an `R`-module structure when `R` is commutative and
`ContinuousConstSMul R E`). For discrete `M` the compact-open topology coincides with pointwise
convergence (`isEmbedding_coe`, which is moreover a closed embedding `isClosedEmbedding_coe` when
`E` is Hausdorff with continuous addition and scalar action); for compact `M` and discrete `E` it
is discrete (`instDiscreteTopology`). For commutative `R` and topological `R`-modules `E` and `M`
as above, we provide contravariant (`ContinuousLinearMap.pontryaginDualMap`,
`ContinuousLinearEquiv.pontryaginDualCongr`) and covariant
(`ContinuousLinearMap.pontryaginDualMapCodomain`,
`ContinuousLinearEquiv.pontryaginDualCongrCodomain`) functoriality, transport along linear
equivalences with continuous realizations (`LinearEquiv.pontryaginDualEquiv`), evaluation
(`eval`, continuous when `M` is discrete via `continuous_eval_of_discrete` or when `M` is compact
and `E` is discrete via `continuous_eval_of_compact`), and `TauCeti.PrecompModulePontryaginDual` for
equipping `ModulePontryaginDual R E M` with a precomposition scalar action from an `(R, B)`-bimodule
`M`.

## References

* A. Brumer, *Pseudocompact algebras, profinite groups and class formations*, J. Algebra 4 (1966),
  §1.
* V. Paškūnas, *The image of Colmez's Montreal functor*, Publ. Math. IHÉS 118 (2013), §2.
-/

public section

open Filter Topology

namespace TauCeti

universe u v w w'

/-- The continuous `R`-linear dual `Hom_R^cont(M, E)` equipped with the compact-open topology
induced from `C(M, E)`. -/
structure ModulePontryaginDual (R : Type u) (E : Type v) (M : Type w)
    [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] where
  /-- The underlying continuous `R`-linear map. -/
  toContinuousLinearMap : M →L[R] E

namespace ModulePontryaginDual

section Basic

variable {R : Type u} {E : Type v} {M : Type w}
  [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]

instance : FunLike (ModulePontryaginDual R E M) M E where
  coe φ := φ.toContinuousLinearMap
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk (DFunLike.coe_injective h)

instance : ContinuousLinearMapClass (ModulePontryaginDual R E M) R M E where
  map_add φ := map_add φ.toContinuousLinearMap
  map_smulₛₗ φ := map_smul φ.toContinuousLinearMap
  map_continuous φ := φ.toContinuousLinearMap.continuous

/-- Extensionality for elements of `ModulePontryaginDual R E M`. -/
@[ext] theorem ext {φ ψ : ModulePontryaginDual R E M} (h : ∀ x : M, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] theorem coe_mk (f : M →L[R] E) : ⇑(mk f : ModulePontryaginDual R E M) = ⇑f := (rfl)
@[simp] theorem mk_apply (f : M →L[R] E) (x : M) :
    (mk f : ModulePontryaginDual R E M) x = f x := (rfl)
@[simp] theorem toContinuousLinearMap_apply (φ : ModulePontryaginDual R E M) (x : M) :
    φ.toContinuousLinearMap x = φ x := (rfl)
@[simp] theorem mk_toContinuousLinearMap (φ : ModulePontryaginDual R E M) :
    mk φ.toContinuousLinearMap = φ := (rfl)

/-- The underlying continuous map `M → E`. -/
def toContinuousMap (φ : ModulePontryaginDual R E M) : C(M, E) := ⟨φ, map_continuous φ⟩

@[simp] theorem coe_toContinuousMap (φ : ModulePontryaginDual R E M) :
    ⇑φ.toContinuousMap = ⇑φ := (rfl)
@[simp] theorem toContinuousMap_apply (φ : ModulePontryaginDual R E M) (x : M) :
    φ.toContinuousMap x = φ x := (rfl)

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : ModulePontryaginDual R E M → C(M, E)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- The compact-open topology on `ModulePontryaginDual R E M`, induced from `C(M, E)`. -/
instance : TopologicalSpace (ModulePontryaginDual R E M) :=
  TopologicalSpace.induced toContinuousMap ContinuousMap.compactOpen

theorem isInducing_toContinuousMap :
    IsInducing (toContinuousMap : ModulePontryaginDual R E M → C(M, E)) := ⟨rfl⟩
theorem isEmbedding_toContinuousMap :
    IsEmbedding (toContinuousMap : ModulePontryaginDual R E M → C(M, E)) :=
  ⟨isInducing_toContinuousMap, toContinuousMap_injective⟩
theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : ModulePontryaginDual R E M → C(M, E)) :=
  isInducing_toContinuousMap.continuous

instance : ContinuousEvalConst (ModulePontryaginDual R E M) M E :=
  .of_continuous_forget continuous_toContinuousMap
instance [T2Space E] : T2Space (ModulePontryaginDual R E M) :=
  isEmbedding_toContinuousMap.t2Space

theorem range_toContinuousMap :
    Set.range (toContinuousMap : ModulePontryaginDual R E M → C(M, E)) =
      {f : C(M, E) | (∀ x y : M, f (x + y) = f x + f y) ∧
        ∀ (r : R) (x : M), f (r • x) = r • f x} := by
  ext f
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨fun x y ↦ map_add φ x y, fun r x ↦ map_smul φ r x⟩,
    fun ⟨hadd, hsmul⟩ ↦
      ⟨⟨{ toFun := f, map_add' := hadd, map_smul' := hsmul, cont := f.continuous }⟩,
        ContinuousMap.ext fun _ ↦ rfl⟩⟩

/-- The image of `ModulePontryaginDual R E M` in `C(M, E)` is closed when `E` is Hausdorff with
continuous addition and scalar action. -/
theorem isClosedEmbedding_toContinuousMap [ContinuousAdd E] [ContinuousConstSMul R E] [T2Space E] :
    IsClosedEmbedding (toContinuousMap : ModulePontryaginDual R E M → C(M, E)) where
  toIsEmbedding := isEmbedding_toContinuousMap
  isClosed_range := by
    simp only [range_toContinuousMap, Set.ofPred_and, Set.ofPred_forall]
    refine .inter
      (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (continuous_eval_const (x + y))
          ((continuous_eval_const x).add (continuous_eval_const y)))
      (isClosed_iInter fun r ↦ isClosed_iInter fun x ↦
        isClosed_eq (continuous_eval_const (r • x)) ((continuous_eval_const x).const_smul r))

/-- For discrete `M`, the compact-open topology coincides with pointwise convergence on `M → E`. -/
theorem isEmbedding_coe [DiscreteTopology M] :
    IsEmbedding ((⇑) : ModulePontryaginDual R E M → M → E) :=
  ContinuousMap.isHomeomorph_coe.isEmbedding.comp isEmbedding_toContinuousMap

/-- For discrete `M` and Hausdorff `E` with continuous addition and scalar action,
`ModulePontryaginDual R E M` embeds as a closed subspace of `M → E`. -/
theorem isClosedEmbedding_coe [DiscreteTopology M] [ContinuousAdd E] [ContinuousConstSMul R E]
    [T2Space E] : IsClosedEmbedding ((⇑) : ModulePontryaginDual R E M → M → E) :=
  ContinuousMap.isHomeomorph_coe.isClosedEmbedding.comp isClosedEmbedding_toContinuousMap

/-- For discrete `M`, a map into `ModulePontryaginDual R E M` is continuous if evaluation at every
element of `M` is continuous. -/
theorem continuous_of_continuous_eval [DiscreteTopology M] {X : Type*} [TopologicalSpace X]
    {f : X → ModulePontryaginDual R E M} (h : ∀ x : M, Continuous fun a : X ↦ f a x) :
    Continuous f := isEmbedding_coe.continuous_iff.mpr (continuous_pi h)

/-- When `M` is compact and `E` is discrete, `ModulePontryaginDual R E M` is discrete. -/
instance instDiscreteTopology [CompactSpace M] [DiscreteTopology E] :
    DiscreteTopology (ModulePontryaginDual R E M) :=
  .of_continuous_injective continuous_toContinuousMap toContinuousMap_injective

end Basic

section AddCommGroup

variable {R : Type u} {E : Type v} {M : Type w}
  [Semiring R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]

instance : AddCommGroup (ModulePontryaginDual R E M) :=
  letI : Zero (ModulePontryaginDual R E M) := ⟨⟨0⟩⟩
  letI : Add (ModulePontryaginDual R E M) :=
    ⟨fun φ ψ ↦ ⟨φ.toContinuousLinearMap + ψ.toContinuousLinearMap⟩⟩
  letI : Neg (ModulePontryaginDual R E M) :=
    ⟨fun φ ↦ ⟨⟨-φ.toContinuousLinearMap.toLinearMap, (map_continuous φ).neg⟩⟩⟩
  letI : Sub (ModulePontryaginDual R E M) :=
    ⟨fun φ ψ ↦ ⟨⟨φ.toContinuousLinearMap.toLinearMap - ψ.toContinuousLinearMap.toLinearMap,
      (map_continuous φ).sub (map_continuous ψ)⟩⟩⟩
  letI : SMul ℕ (ModulePontryaginDual R E M) :=
    ⟨fun n φ ↦ ⟨n • φ.toContinuousLinearMap⟩⟩
  letI : SMul ℤ (ModulePontryaginDual R E M) :=
    ⟨fun n φ ↦ ⟨⟨n • φ.toContinuousLinearMap.toLinearMap,
      (continuous_const_smul n).comp (map_continuous φ)⟩⟩⟩
  DFunLike.coe_injective.addCommGroup (⇑) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_apply (x : M) : (0 : ModulePontryaginDual R E M) x = 0 := (rfl)
@[simp] theorem add_apply (φ ψ : ModulePontryaginDual R E M) (x : M) :
    (φ + ψ) x = φ x + ψ x := (rfl)
@[simp] theorem neg_apply (φ : ModulePontryaginDual R E M) (x : M) : (-φ) x = -φ x := (rfl)
@[simp] theorem sub_apply (φ ψ : ModulePontryaginDual R E M) (x : M) :
    (φ - ψ) x = φ x - ψ x := (rfl)

instance : IsTopologicalAddGroup (ModulePontryaginDual R E M) where
  continuous_add := isInducing_toContinuousMap.continuous_iff.mpr <|
    (continuous_add.comp (continuous_toContinuousMap.prodMap continuous_toContinuousMap)).congr
      fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
  continuous_neg := isInducing_toContinuousMap.continuous_iff.mpr <|
    (continuous_neg.comp continuous_toContinuousMap).congr fun _ ↦ ContinuousMap.ext fun _ ↦ rfl

end AddCommGroup

section SMul

variable {R : Type u} {S : Type*} {E : Type v} {M : Type w}
  [Semiring R] [Semiring S] [AddCommGroup E] [Module R E] [Module S E] [SMulCommClass R S E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul S E]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]

/-- An `S`-action on `E` that commutes with the `R`-action and is continuous for each fixed
scalar (`ContinuousConstSMul S E`) induces a pointwise `S`-module structure on
`ModulePontryaginDual R E M`. -/
instance : Module S (ModulePontryaginDual R E M) :=
  letI : SMul S (ModulePontryaginDual R E M) := ⟨fun s φ ↦ ⟨s • φ.toContinuousLinearMap⟩⟩
  DFunLike.coe_injective.module S
    { toFun := (⇑), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

@[simp] theorem smul_apply (s : S) (φ : ModulePontryaginDual R E M) (x : M) :
    (s • φ) x = s • φ x := (rfl)

instance [TopologicalSpace S] [ContinuousSMul S E] :
    ContinuousSMul S (ModulePontryaginDual R E M) where
  continuous_smul := isInducing_toContinuousMap.continuous_iff.mpr <|
    (continuous_smul.comp (continuous_id.prodMap continuous_toContinuousMap)).congr
      fun _ ↦ ContinuousMap.ext fun _ ↦ rfl

instance {S₁ S₂ : Type*} [Semiring S₁] [Semiring S₂] [SMul S₁ S₂]
    [Module S₁ E] [Module S₂ E] [SMulCommClass R S₁ E] [SMulCommClass R S₂ E]
    [ContinuousConstSMul S₁ E] [ContinuousConstSMul S₂ E] [IsScalarTower S₁ S₂ E] :
    IsScalarTower S₁ S₂ (ModulePontryaginDual R E M) where
  smul_assoc _ _ _ := ext fun _ ↦ smul_assoc _ _ _

end SMul

section Module

variable {R : Type u} {E : Type v} {M : Type w}
  [CommSemiring R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E] [AddCommGroup M] [Module R M] [TopologicalSpace M]

variable (R E M) in
/-- The underlying `R`-module of `ModulePontryaginDual R E M` is `M →L[R] E`. -/
def equivContinuousLinearMap : ModulePontryaginDual R E M ≃ₗ[R] (M →L[R] E) :=
  { toFun := toContinuousLinearMap, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem equivContinuousLinearMap_apply (φ : ModulePontryaginDual R E M) (x : M) :
    equivContinuousLinearMap R E M φ x = φ x := (rfl)
@[simp] theorem equivContinuousLinearMap_symm_apply (f : M →L[R] E) (x : M) :
    (equivContinuousLinearMap R E M).symm f x = f x := (rfl)

variable (R E M) in
/-- For discrete `M`, `ModulePontryaginDual R E M` is linearly equivalent to `M →ₗ[R] E`. -/
def equivLinearMap [DiscreteTopology M] : ModulePontryaginDual R E M ≃ₗ[R] (M →ₗ[R] E) :=
  { toFun := fun φ ↦ φ.toContinuousLinearMap.toLinearMap,
    invFun := fun f ↦ ⟨⟨f, continuous_of_discreteTopology⟩⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem equivLinearMap_apply [DiscreteTopology M] (φ : ModulePontryaginDual R E M) (x : M) :
    equivLinearMap R E M φ x = φ x := (rfl)
@[simp] theorem equivLinearMap_symm_apply [DiscreteTopology M] (f : M →ₗ[R] E) (x : M) :
    (equivLinearMap R E M).symm f x = f x := (rfl)

variable (R E M) in
/-- Evaluation into the double dual, sending `x : M` to the continuous functional `φ ↦ φ x`. -/
def eval : M →ₗ[R] ModulePontryaginDual R E (ModulePontryaginDual R E M) where
  toFun x := ⟨{ toFun := (· x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
                cont := continuous_eval_const x }⟩
  map_add' _ _ := ext fun φ ↦ map_add φ _ _
  map_smul' _ _ := ext fun φ ↦ map_smul φ _ _
@[simp] theorem eval_apply (x : M) (φ : ModulePontryaginDual R E M) : eval R E M x φ = φ x := (rfl)

/-- Evaluation into the double dual is continuous when `M` is discrete. -/
theorem continuous_eval_of_discrete [DiscreteTopology M] : Continuous (eval R E M) :=
  continuous_of_discreteTopology

/-- Evaluation into the double dual is continuous when `M` is compact and `E` is discrete. -/
theorem continuous_eval_of_compact [CompactSpace M] [DiscreteTopology E] :
    Continuous (eval R E M) := continuous_of_continuous_eval fun φ ↦ map_continuous φ

end Module

end ModulePontryaginDual

/-- Continuous `R`-linear dual of an `(R, B)`-bimodule `M` with values in `E`, carrying the
compact-open topology from `ModulePontryaginDual R E M` and the precomposition `B`-action
`(b • ψ) m = ψ (b • m)`. -/
structure PrecompModulePontryaginDual (R : Type u) (B : Type*) (E : Type v) (M : Type w)
    [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M] where
  /-- The underlying element of `ModulePontryaginDual R E M`. -/
  toModulePontryaginDual : ModulePontryaginDual R E M

namespace PrecompModulePontryaginDual

section Basic

variable {R : Type u} {B : Type*} {E : Type v} {M : Type w}
  [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]

instance : FunLike (PrecompModulePontryaginDual R B E M) M E where
  coe φ := φ.toModulePontryaginDual
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk (DFunLike.coe_injective h)

instance : ContinuousLinearMapClass (PrecompModulePontryaginDual R B E M) R M E where
  map_add φ := map_add φ.toModulePontryaginDual
  map_smulₛₗ φ := map_smul φ.toModulePontryaginDual
  map_continuous φ := map_continuous φ.toModulePontryaginDual

/-- Extensionality for elements of `PrecompModulePontryaginDual R B E M`. -/
@[ext] theorem ext {φ ψ : PrecompModulePontryaginDual R B E M} (h : ∀ m : M, φ m = ψ m) :
    φ = ψ :=
  DFunLike.ext φ ψ h

@[simp] theorem coe_mk (φ : ModulePontryaginDual R E M) :
    ⇑(mk φ : PrecompModulePontryaginDual R B E M) = ⇑φ := (rfl)
@[simp] theorem mk_apply (φ : ModulePontryaginDual R E M) (m : M) :
    (mk φ : PrecompModulePontryaginDual R B E M) m = φ m := (rfl)
@[simp] theorem toModulePontryaginDual_apply (φ : PrecompModulePontryaginDual R B E M) (m : M) :
    φ.toModulePontryaginDual m = φ m := (rfl)
@[simp] theorem mk_toModulePontryaginDual (φ : PrecompModulePontryaginDual R B E M) :
    (mk φ.toModulePontryaginDual : PrecompModulePontryaginDual R B E M) = φ := (rfl)

/-- The compact-open topology on `PrecompModulePontryaginDual R B E M`, induced from
`ModulePontryaginDual R E M`. -/
instance : TopologicalSpace (PrecompModulePontryaginDual R B E M) :=
  TopologicalSpace.induced toModulePontryaginDual inferInstance

theorem isInducing_toModulePontryaginDual :
    IsInducing
      (toModulePontryaginDual : PrecompModulePontryaginDual R B E M → ModulePontryaginDual R E M) :=
  ⟨rfl⟩

theorem isEmbedding_toModulePontryaginDual :
    IsEmbedding
      (toModulePontryaginDual : PrecompModulePontryaginDual R B E M → ModulePontryaginDual R E M) :=
  ⟨isInducing_toModulePontryaginDual, fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h⟩

theorem continuous_toModulePontryaginDual :
    Continuous
      (toModulePontryaginDual : PrecompModulePontryaginDual R B E M → ModulePontryaginDual R E M) :=
  isInducing_toModulePontryaginDual.continuous

instance [T2Space E] : T2Space (PrecompModulePontryaginDual R B E M) :=
  isEmbedding_toModulePontryaginDual.t2Space

instance [CompactSpace M] [DiscreteTopology E] :
    DiscreteTopology (PrecompModulePontryaginDual R B E M) :=
  .of_continuous_injective continuous_toModulePontryaginDual
    isEmbedding_toModulePontryaginDual.injective

end Basic

section AddCommGroup

variable {R : Type u} {B : Type*} {E : Type v} {M : Type w}
  [Semiring R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]

instance : AddCommGroup (PrecompModulePontryaginDual R B E M) :=
  letI : Zero (PrecompModulePontryaginDual R B E M) := ⟨⟨0⟩⟩
  letI : Add (PrecompModulePontryaginDual R B E M) :=
    ⟨fun φ ψ ↦ ⟨φ.toModulePontryaginDual + ψ.toModulePontryaginDual⟩⟩
  letI : Neg (PrecompModulePontryaginDual R B E M) :=
    ⟨fun φ ↦ ⟨-φ.toModulePontryaginDual⟩⟩
  letI : Sub (PrecompModulePontryaginDual R B E M) :=
    ⟨fun φ ψ ↦ ⟨φ.toModulePontryaginDual - ψ.toModulePontryaginDual⟩⟩
  letI : SMul ℕ (PrecompModulePontryaginDual R B E M) :=
    ⟨fun n φ ↦ ⟨n • φ.toModulePontryaginDual⟩⟩
  letI : SMul ℤ (PrecompModulePontryaginDual R B E M) :=
    ⟨fun n φ ↦ ⟨n • φ.toModulePontryaginDual⟩⟩
  DFunLike.coe_injective.addCommGroup (⇑) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem zero_apply (m : M) : (0 : PrecompModulePontryaginDual R B E M) m = 0 := (rfl)
@[simp] theorem add_apply (φ ψ : PrecompModulePontryaginDual R B E M) (m : M) :
    (φ + ψ) m = φ m + ψ m := (rfl)
@[simp] theorem neg_apply (φ : PrecompModulePontryaginDual R B E M) (m : M) :
    (-φ) m = -φ m := (rfl)
@[simp] theorem sub_apply (φ ψ : PrecompModulePontryaginDual R B E M) (m : M) :
    (φ - ψ) m = φ m - ψ m := (rfl)

instance : IsTopologicalAddGroup (PrecompModulePontryaginDual R B E M) where
  continuous_add := isInducing_toModulePontryaginDual.continuous_iff.mpr <|
    continuous_add.comp
      (continuous_toModulePontryaginDual.prodMap continuous_toModulePontryaginDual)
  continuous_neg := isInducing_toModulePontryaginDual.continuous_iff.mpr <|
    continuous_neg.comp continuous_toModulePontryaginDual

end AddCommGroup

section SMul

variable {R : Type u} {B : Type*} {E : Type v} {M : Type w}
  [Semiring R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [CommSemiring B] [Module B M] [SMulCommClass R B M] [ContinuousConstSMul B M]

/-- Precomposition scalar multiplication `(s • φ) m = φ (algebraMap S B s • m)` makes
`PrecompModulePontryaginDual R B E M` an `S`-module whenever `B` is an `S`-algebra. -/
instance {S : Type*} [CommSemiring S] [Algebra S B] :
    Module S (PrecompModulePontryaginDual R B E M) :=
  letI : SMul S (PrecompModulePontryaginDual R B E M) :=
    ⟨fun s φ ↦
      ⟨⟨{ toFun := fun m ↦ φ (algebraMap S B s • m)
          map_add' := fun m₁ m₂ ↦ by rw [smul_add, map_add]
          map_smul' := fun r m ↦ by rw [RingHom.id_apply, ← smul_comm r, map_smul]
          cont := (map_continuous φ).comp (continuous_const_smul (algebraMap S B s)) }⟩⟩⟩
  let f : S →+* Bᵈᵐᵃ := (RingEquiv.toOpposite B).toRingHom.comp (algebraMap S B)
  letI : Module S (M →ₗ[R] E) := Module.compHom (M →ₗ[R] E) f
  let toLinear : PrecompModulePontryaginDual R B E M →+ (M →ₗ[R] E) :=
    { toFun := fun φ ↦ φ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  Function.Injective.module S toLinear
    (fun _ _ h ↦ ext fun m ↦ LinearMap.congr_fun h m) fun _ _ ↦ rfl

@[simp] theorem algebra_smul_apply {S : Type*} [CommSemiring S] [Algebra S B]
    (s : S) (φ : PrecompModulePontryaginDual R B E M) (m : M) :
    (s • φ) m = φ (algebraMap S B s • m) := (rfl)

theorem smul_apply (b : B) (φ : PrecompModulePontryaginDual R B E M) (m : M) :
    (b • φ) m = φ (b • m) := (rfl)

instance {S T : Type*} [CommSemiring S] [CommSemiring T] [Algebra S B] [Algebra T B]
    [SMul S T] [IsScalarTower S T B] :
    IsScalarTower S T (PrecompModulePontryaginDual R B E M) where
  smul_assoc s t φ := ext fun m ↦ by
    have h : algebraMap T B (s • t) = algebraMap T B t * algebraMap S B s := by
      simpa [Algebra.smul_def, mul_comm] using smul_assoc s t (1 : B)
    rw [algebra_smul_apply, algebra_smul_apply, algebra_smul_apply, h, mul_smul]

instance {S : Type*} [CommSemiring S] [Algebra S B] :
    ContinuousConstSMul S (PrecompModulePontryaginDual R B E M) where
  continuous_const_smul s :=
    isInducing_toModulePontryaginDual.continuous_iff.mpr <|
      ModulePontryaginDual.isInducing_toContinuousMap.continuous_iff.mpr <|
        (ContinuousMap.continuous_precomp
          ⟨(algebraMap S B s • ·), continuous_const_smul _⟩).comp
          (ModulePontryaginDual.continuous_toContinuousMap.comp continuous_toModulePontryaginDual)

end SMul

section Module

/-- Forget the precomposition scalar action as a continuous `R`-linear equivalence
`PrecompModulePontryaginDual R B E M ≃L[R] ModulePontryaginDual R E M`. -/
def equivDual (R : Type u) (B : Type*) (E : Type v) (M : Type w)
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M] [TopologicalSpace M]
    [ContinuousConstSMul B M] :
    PrecompModulePontryaginDual R B E M ≃L[R] ModulePontryaginDual R E M where
  toFun := toModulePontryaginDual
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r φ := ModulePontryaginDual.ext fun m ↦ by
    rw [toModulePontryaginDual_apply, ModulePontryaginDual.smul_apply,
      algebra_smul_apply, algebraMap_smul, map_smul, RingHom.id_apply,
      toModulePontryaginDual_apply]
  continuous_toFun := continuous_toModulePontryaginDual
  continuous_invFun := isInducing_toModulePontryaginDual.continuous_iff.mpr continuous_id

@[simp] theorem equivDual_apply {R : Type u} {B : Type*} {E : Type v} {M : Type w}
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M] [TopologicalSpace M]
    [ContinuousConstSMul B M] (φ : PrecompModulePontryaginDual R B E M) (m : M) :
    equivDual R B E M φ m = φ m := (rfl)

@[simp] theorem equivDual_symm_apply {R : Type u} {B : Type*} {E : Type v} {M : Type w}
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul R E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M] [TopologicalSpace M]
    [ContinuousConstSMul B M] (φ : ModulePontryaginDual R E M) (m : M) :
    (equivDual R B E M).symm φ m = φ m := (rfl)

/-- For discrete `M`, `PrecompModulePontryaginDual R B E M` is `B`-linearly equivalent to
`PrecompModuleLinearMap R B M E`. -/
def equivLinearMap (R : Type u) (B : Type*) (E : Type v) (M : Type w)
    [Semiring R] [CommSemiring B] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup M] [Module R M] [Module B M] [SMulCommClass R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M] [DiscreteTopology M] :
    PrecompModulePontryaginDual R B E M ≃ₗ[B] TauCeti.Algebra.PrecompModuleLinearMap R B M E where
  toFun φ := ⟨φ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap⟩
  invFun f := ⟨⟨⟨f.linearMap, continuous_of_discreteTopology⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := TauCeti.Algebra.PrecompModuleLinearMap.ext fun _ ↦ by simp
  map_smul' b φ := TauCeti.Algebra.PrecompModuleLinearMap.ext fun m ↦ by
    simp [TauCeti.Algebra.PrecompModuleLinearMap.algebra_smul_apply, algebra_smul_apply]

@[simp] theorem equivLinearMap_apply {R : Type u} {B : Type*} {E : Type v} {M : Type w}
    [Semiring R] [CommSemiring B] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup M] [Module R M] [Module B M] [SMulCommClass R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M] [DiscreteTopology M]
    (φ : PrecompModulePontryaginDual R B E M) (m : M) :
    equivLinearMap R B E M φ m = φ m := (rfl)

@[simp] theorem equivLinearMap_symm_apply {R : Type u} {B : Type*} {E : Type v} {M : Type w}
    [Semiring R] [CommSemiring B] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup M] [Module R M] [Module B M] [SMulCommClass R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M] [DiscreteTopology M]
    (f : TauCeti.Algebra.PrecompModuleLinearMap R B M E) (m : M) :
    (equivLinearMap R B E M).symm f m = f m := (rfl)

end Module

end PrecompModulePontryaginDual

end TauCeti

section Functoriality

open TauCeti TauCeti.ModulePontryaginDual

variable {R : Type u} {E : Type v} {M : Type w} {N : Type w'}
  [CommSemiring R] [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousConstSMul R E]
  [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

namespace ContinuousLinearMap

section Domain

/-- Contravariant functoriality on Pontryagin duals: precomposition by `f : M →L[R] N` is
continuous. -/
def pontryaginDualMap (f : M →L[R] N) :
    ModulePontryaginDual R E N →L[R] ModulePontryaginDual R E M where
  toFun ψ := ⟨ψ.toContinuousLinearMap.comp f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := isInducing_toContinuousMap.continuous_iff.mpr <|
    (ContinuousMap.continuous_precomp ⟨f, f.continuous⟩).comp continuous_toContinuousMap
@[simp] theorem pontryaginDualMap_apply (f : M →L[R] N) (ψ : ModulePontryaginDual R E N) (x : M) :
    f.pontryaginDualMap (E := E) ψ x = ψ (f x) := (rfl)
@[simp] theorem pontryaginDualMap_id :
    (ContinuousLinearMap.id R M).pontryaginDualMap (E := E) = ContinuousLinearMap.id R _ := by
  ext; rfl
@[simp] theorem pontryaginDualMap_comp {P : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] (g : N →L[R] P) (f : M →L[R] N) :
    (g.comp f).pontryaginDualMap (E := E) =
      (f.pontryaginDualMap (E := E)).comp (g.pontryaginDualMap (E := E)) := by ext; rfl

/-- Naturality of double-dual evaluation with respect to continuous linear maps. -/
theorem pontryaginDualMap_pontryaginDualMap_eval (f : M →L[R] N) (x : M) :
    (f.pontryaginDualMap (E := E)).pontryaginDualMap (eval R E M x) = eval R E N (f x) :=
  ModulePontryaginDual.ext fun _ ↦ rfl

end Domain

section Codomain

variable {F : Type*} [AddCommGroup F] [Module R F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul R F]

/-- Covariant functoriality in the dualizing module: postcomposition by `f : E →L[R] F`. -/
def pontryaginDualMapCodomain (f : E →L[R] F) :
    ModulePontryaginDual R E M →L[R] ModulePontryaginDual R F M where
  toFun φ := ⟨f.comp φ.toContinuousLinearMap⟩
  map_add' _ _ := ModulePontryaginDual.ext fun _ ↦ map_add f _ _
  map_smul' _ _ := ModulePontryaginDual.ext fun _ ↦ map_smul f _ _
  cont := isInducing_toContinuousMap.continuous_iff.mpr <|
    (ContinuousMap.continuous_postcomp ⟨f, f.continuous⟩).comp continuous_toContinuousMap
@[simp] theorem pontryaginDualMapCodomain_apply (f : E →L[R] F) (φ : ModulePontryaginDual R E M)
    (x : M) : f.pontryaginDualMapCodomain (M := M) φ x = f (φ x) := (rfl)
@[simp] theorem pontryaginDualMapCodomain_id :
    (ContinuousLinearMap.id R E).pontryaginDualMapCodomain (M := M) =
      ContinuousLinearMap.id R _ := by ext; rfl
@[simp] theorem pontryaginDualMapCodomain_comp {G : Type*} [AddCommGroup G] [Module R G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul R G]
    (g : F →L[R] G) (f : E →L[R] F) :
    (g.comp f).pontryaginDualMapCodomain (M := M) =
      (g.pontryaginDualMapCodomain (M := M)).comp (f.pontryaginDualMapCodomain (M := M)) := by
  ext; rfl

end Codomain

section Precomp

/-- Contravariant functoriality on `PrecompModulePontryaginDual` under continuous `B`-linear
maps. -/
def pontryaginDualPrecompMap {R B E M N : Type*}
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    [TopologicalSpace N] [ContinuousConstSMul B N]
    (f : M →L[B] N) :
    PrecompModulePontryaginDual R B E N →L[B] PrecompModulePontryaginDual R B E M where
  toFun ψ :=
    ⟨⟨{ toLinearMap :=
          ψ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap.comp
            (f.toLinearMap.restrictScalars R)
        cont := (map_continuous ψ).comp f.continuous }⟩⟩
  map_add' _ _ := rfl
  map_smul' b ψ := PrecompModulePontryaginDual.ext fun m ↦
    congrArg ψ (map_smul f b m).symm
  cont := PrecompModulePontryaginDual.isInducing_toModulePontryaginDual.continuous_iff.mpr <|
    ModulePontryaginDual.isInducing_toContinuousMap.continuous_iff.mpr <|
      (ContinuousMap.continuous_precomp ⟨f, f.continuous⟩).comp
        (continuous_toContinuousMap.comp
          PrecompModulePontryaginDual.continuous_toModulePontryaginDual)

@[simp] theorem pontryaginDualPrecompMap_apply {R B E M N : Type*}
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    [TopologicalSpace N] [ContinuousConstSMul B N]
    (f : M →L[B] N) (ψ : PrecompModulePontryaginDual R B E N) (m : M) :
    f.pontryaginDualPrecompMap (R := R) (E := E) ψ m = ψ (f m) := (rfl)

@[simp] theorem pontryaginDualPrecompMap_id {R B E M : Type*}
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M] :
    (ContinuousLinearMap.id B M).pontryaginDualPrecompMap (R := R) (E := E) =
      ContinuousLinearMap.id B _ := by
  ext; rfl

@[simp] theorem pontryaginDualPrecompMap_comp {R B E M N P : Type*}
    [CommSemiring R] [CommSemiring B] [Algebra R B]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [TopologicalSpace M] [ContinuousConstSMul B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    [TopologicalSpace N] [ContinuousConstSMul B N]
    [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]
    [TopologicalSpace P] [ContinuousConstSMul B P]
    (g : N →L[B] P) (f : M →L[B] N) :
    (g.comp f).pontryaginDualPrecompMap (R := R) (E := E) =
      (f.pontryaginDualPrecompMap (R := R) (E := E)).comp
        (g.pontryaginDualPrecompMap (R := R) (E := E)) := by
  ext; rfl

end Precomp

end ContinuousLinearMap

namespace ContinuousLinearEquiv

/-- A continuous linear equivalence dualizes to one in the opposite direction. -/
def pontryaginDualCongr (e : M ≃L[R] N) :
    ModulePontryaginDual R E N ≃L[R] ModulePontryaginDual R E M :=
  .ofContinuousLinearMap (e.toContinuousLinearMap.pontryaginDualMap (E := E))
    (e.symm.toContinuousLinearMap.pontryaginDualMap (E := E)) (by ext; simp) (by ext; simp)
@[simp] theorem pontryaginDualCongr_apply (e : M ≃L[R] N) (ψ : ModulePontryaginDual R E N)
    (x : M) : e.pontryaginDualCongr (E := E) ψ x = ψ (e x) := (rfl)
@[simp] theorem pontryaginDualCongr_symm (e : M ≃L[R] N) :
    (e.pontryaginDualCongr (E := E)).symm = e.symm.pontryaginDualCongr (E := E) := (rfl)
@[simp] theorem pontryaginDualCongr_refl :
    (ContinuousLinearEquiv.refl R M).pontryaginDualCongr (E := E) =
      ContinuousLinearEquiv.refl R _ := by ext; rfl
@[simp] theorem pontryaginDualCongr_trans {P : Type*} [AddCommGroup P] [Module R P]
    [TopologicalSpace P] (e : M ≃L[R] N) (e' : N ≃L[R] P) :
    (e.trans e').pontryaginDualCongr (E := E) =
      (e'.pontryaginDualCongr (E := E)).trans (e.pontryaginDualCongr (E := E)) := by ext; rfl

variable {F : Type*} [AddCommGroup F] [Module R F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul R F]

/-- A continuous linear equivalence of dualizing modules induces one on Pontryagin duals. -/
def pontryaginDualCongrCodomain (e : E ≃L[R] F) :
    ModulePontryaginDual R E M ≃L[R] ModulePontryaginDual R F M :=
  .ofContinuousLinearMap (e.toContinuousLinearMap.pontryaginDualMapCodomain (M := M))
    (e.symm.toContinuousLinearMap.pontryaginDualMapCodomain (M := M))
    (by ext; simp) (by ext; simp)
@[simp] theorem pontryaginDualCongrCodomain_apply (e : E ≃L[R] F) (φ : ModulePontryaginDual R E M)
    (x : M) : e.pontryaginDualCongrCodomain (M := M) φ x = e (φ x) := (rfl)
@[simp] theorem pontryaginDualCongrCodomain_symm (e : E ≃L[R] F) :
    (e.pontryaginDualCongrCodomain (M := M)).symm =
      e.symm.pontryaginDualCongrCodomain (M := M) := (rfl)
@[simp] theorem pontryaginDualCongrCodomain_refl :
    (ContinuousLinearEquiv.refl R E).pontryaginDualCongrCodomain (M := M) = .refl R _ := by
  ext; rfl
@[simp] theorem pontryaginDualCongrCodomain_trans {G : Type*} [AddCommGroup G] [Module R G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul R G]
    (e : E ≃L[R] F) (e' : F ≃L[R] G) :
    (e.trans e').pontryaginDualCongrCodomain (M := M) =
      (e.pontryaginDualCongrCodomain (M := M)).trans
        (e'.pontryaginDualCongrCodomain (M := M)) := by ext; rfl

end ContinuousLinearEquiv

namespace LinearEquiv

/-- Transport a linear equivalence between linear maps to a continuous linear equivalence on
`ModulePontryaginDual`, given continuous realizations of both directions on `C(M, E)`. -/
def pontryaginDualEquiv {R₁ R₂ S E₁ E₂ M : Type*}
    [Semiring R₁] [Semiring R₂] [Semiring S]
    [AddCommGroup E₁] [Module R₁ E₁] [Module S E₁] [SMulCommClass R₁ S E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul S E₁]
    [AddCommGroup E₂] [Module R₂ E₂] [Module S E₂] [SMulCommClass R₂ S E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousConstSMul S E₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] [TopologicalSpace M]
    (e : (M →ₗ[R₁] E₁) ≃ₗ[S] (M →ₗ[R₂] E₂))
    (F : C(M, E₁) → C(M, E₂)) (hF : Continuous F)
    (heF : ∀ (φ : ModulePontryaginDual R₁ E₁ M) (m : M),
      e φ.toContinuousLinearMap.toLinearMap m = F φ.toContinuousMap m)
    (G : C(M, E₂) → C(M, E₁)) (hG : Continuous G)
    (heG : ∀ (ψ : ModulePontryaginDual R₂ E₂ M) (m : M),
      e.symm ψ.toContinuousLinearMap.toLinearMap m = G ψ.toContinuousMap m) :
    ModulePontryaginDual R₁ E₁ M ≃L[S] ModulePontryaginDual R₂ E₂ M where
  toFun φ :=
    ⟨⟨e φ.toContinuousLinearMap.toLinearMap,
      (F φ.toContinuousMap).continuous.congr fun m ↦ (heF φ m).symm⟩⟩
  invFun ψ :=
    ⟨⟨e.symm ψ.toContinuousLinearMap.toLinearMap,
      (G ψ.toContinuousMap).continuous.congr fun m ↦ (heG ψ m).symm⟩⟩
  left_inv _ := ModulePontryaginDual.ext fun m ↦ LinearMap.congr_fun (e.symm_apply_apply _) m
  right_inv _ := ModulePontryaginDual.ext fun m ↦ LinearMap.congr_fun (e.apply_symm_apply _) m
  map_add' _ _ := ModulePontryaginDual.ext fun m ↦ LinearMap.congr_fun (e.map_add _ _) m
  map_smul' a _ := ModulePontryaginDual.ext fun m ↦ LinearMap.congr_fun (e.map_smul a _) m
  continuous_toFun := isInducing_toContinuousMap.continuous_iff.mpr <|
    (hF.comp continuous_toContinuousMap).congr fun φ ↦
      ContinuousMap.ext fun m ↦ (heF φ m).symm
  continuous_invFun := isInducing_toContinuousMap.continuous_iff.mpr <|
    (hG.comp continuous_toContinuousMap).congr fun ψ ↦
      ContinuousMap.ext fun m ↦ (heG ψ m).symm

@[simp] theorem pontryaginDualEquiv_apply {R₁ R₂ S E₁ E₂ M : Type*}
    [Semiring R₁] [Semiring R₂] [Semiring S]
    [AddCommGroup E₁] [Module R₁ E₁] [Module S E₁] [SMulCommClass R₁ S E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul S E₁]
    [AddCommGroup E₂] [Module R₂ E₂] [Module S E₂] [SMulCommClass R₂ S E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousConstSMul S E₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] [TopologicalSpace M]
    (e : (M →ₗ[R₁] E₁) ≃ₗ[S] (M →ₗ[R₂] E₂))
    (F : C(M, E₁) → C(M, E₂)) (hF : Continuous F)
    (heF : ∀ (φ : ModulePontryaginDual R₁ E₁ M) (m : M),
      e φ.toContinuousLinearMap.toLinearMap m = F φ.toContinuousMap m)
    (G : C(M, E₂) → C(M, E₁)) (hG : Continuous G)
    (heG : ∀ (ψ : ModulePontryaginDual R₂ E₂ M) (m : M),
      e.symm ψ.toContinuousLinearMap.toLinearMap m = G ψ.toContinuousMap m)
    (φ : ModulePontryaginDual R₁ E₁ M) (m : M) :
    e.pontryaginDualEquiv F hF heF G hG heG φ m =
      e φ.toContinuousLinearMap.toLinearMap m := by
  simp [pontryaginDualEquiv]

@[simp] theorem pontryaginDualEquiv_symm_apply {R₁ R₂ S E₁ E₂ M : Type*}
    [Semiring R₁] [Semiring R₂] [Semiring S]
    [AddCommGroup E₁] [Module R₁ E₁] [Module S E₁] [SMulCommClass R₁ S E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul S E₁]
    [AddCommGroup E₂] [Module R₂ E₂] [Module S E₂] [SMulCommClass R₂ S E₂]
    [TopologicalSpace E₂] [IsTopologicalAddGroup E₂] [ContinuousConstSMul S E₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] [TopologicalSpace M]
    (e : (M →ₗ[R₁] E₁) ≃ₗ[S] (M →ₗ[R₂] E₂))
    (F : C(M, E₁) → C(M, E₂)) (hF : Continuous F)
    (heF : ∀ (φ : ModulePontryaginDual R₁ E₁ M) (m : M),
      e φ.toContinuousLinearMap.toLinearMap m = F φ.toContinuousMap m)
    (G : C(M, E₂) → C(M, E₁)) (hG : Continuous G)
    (heG : ∀ (ψ : ModulePontryaginDual R₂ E₂ M) (m : M),
      e.symm ψ.toContinuousLinearMap.toLinearMap m = G ψ.toContinuousMap m)
    (ψ : ModulePontryaginDual R₂ E₂ M) (m : M) :
    (e.pontryaginDualEquiv F hF heF G hG heG).symm ψ m =
      e.symm ψ.toContinuousLinearMap.toLinearMap m := (rfl)

/-- Transport a linear equivalence from `M →ₗ[R₁] E₁` to `PrecompModuleLinearMap R₂ B M E₂` into
a continuous linear equivalence
`ModulePontryaginDual R₁ E₁ M ≃L[S] PrecompModulePontryaginDual R₂ B E₂ M`,
given continuous realizations of both directions on `C(M, -)`. -/
def pontryaginDualPrecompEquiv {R₁ R₂ B S E₁ E₂ M : Type*}
    [Semiring R₁] [Semiring R₂] [CommSemiring B] [CommSemiring S] [Algebra S B]
    [AddCommGroup E₁] [Module R₁ E₁] [Module S E₁] [SMulCommClass R₁ S E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul S E₁]
    [AddCommGroup E₂] [Module R₂ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] [Module B M] [SMulCommClass R₂ B M]
    [TopologicalSpace M] [ContinuousConstSMul B M]
    (e : (M →ₗ[R₁] E₁) ≃ₗ[S] TauCeti.Algebra.PrecompModuleLinearMap R₂ B M E₂)
    (F : C(M, E₁) → C(M, E₂)) (hF : Continuous F)
    (heF : ∀ (φ : ModulePontryaginDual R₁ E₁ M) (m : M),
      e φ.toContinuousLinearMap.toLinearMap m = F φ.toContinuousMap m)
    (G : C(M, E₂) → C(M, E₁)) (hG : Continuous G)
    (heG : ∀ (ψ : PrecompModulePontryaginDual R₂ B E₂ M) (m : M),
      e.symm ((TauCeti.Algebra.PrecompModuleLinearMap.equivFun).symm
        ψ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap) m =
        G ψ.toModulePontryaginDual.toContinuousMap m) :
    ModulePontryaginDual R₁ E₁ M ≃L[S] PrecompModulePontryaginDual R₂ B E₂ M where
  toFun φ :=
    ⟨⟨⟨(e φ.toContinuousLinearMap.toLinearMap).linearMap,
      (F φ.toContinuousMap).continuous.congr fun m ↦ (heF φ m).symm⟩⟩⟩
  invFun ψ :=
    ⟨⟨e.symm ((TauCeti.Algebra.PrecompModuleLinearMap.equivFun).symm
        ψ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap),
      (G ψ.toModulePontryaginDual.toContinuousMap).continuous.congr fun m ↦ (heG ψ m).symm⟩⟩
  left_inv φ := ModulePontryaginDual.ext fun m ↦ by
    simp [← TauCeti.Algebra.PrecompModuleLinearMap.equivFun_apply]
  right_inv ψ := PrecompModulePontryaginDual.ext fun m ↦ by
    simp [e.apply_symm_apply]
  map_add' φ₁ φ₂ := PrecompModulePontryaginDual.ext fun m ↦ by
    have hadd : (φ₁ + φ₂).toContinuousLinearMap.toLinearMap =
        φ₁.toContinuousLinearMap.toLinearMap + φ₂.toContinuousLinearMap.toLinearMap := rfl
    simp [hadd]
  map_smul' a φ := PrecompModulePontryaginDual.ext fun m ↦ by
    have hsmul : (a • φ).toContinuousLinearMap.toLinearMap =
        a • φ.toContinuousLinearMap.toLinearMap := rfl
    simp [hsmul]
  continuous_toFun :=
    (PrecompModulePontryaginDual.isInducing_toModulePontryaginDual.continuous_iff.trans
      ModulePontryaginDual.isInducing_toContinuousMap.continuous_iff).mpr <|
      (hF.comp continuous_toContinuousMap).congr fun φ ↦
        ContinuousMap.ext fun m ↦ (heF φ m).symm
  continuous_invFun := isInducing_toContinuousMap.continuous_iff.mpr <|
    (hG.comp (continuous_toContinuousMap.comp
      PrecompModulePontryaginDual.continuous_toModulePontryaginDual)).congr fun ψ ↦
        ContinuousMap.ext fun m ↦ (heG ψ m).symm

@[simp] theorem pontryaginDualPrecompEquiv_apply {R₁ R₂ B S E₁ E₂ M : Type*}
    [Semiring R₁] [Semiring R₂] [CommSemiring B] [CommSemiring S] [Algebra S B]
    [AddCommGroup E₁] [Module R₁ E₁] [Module S E₁] [SMulCommClass R₁ S E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul S E₁]
    [AddCommGroup E₂] [Module R₂ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] [Module B M] [SMulCommClass R₂ B M]
    [TopologicalSpace M] [ContinuousConstSMul B M]
    (e : (M →ₗ[R₁] E₁) ≃ₗ[S] TauCeti.Algebra.PrecompModuleLinearMap R₂ B M E₂)
    (F : C(M, E₁) → C(M, E₂)) (hF : Continuous F)
    (heF : ∀ (φ : ModulePontryaginDual R₁ E₁ M) (m : M),
      e φ.toContinuousLinearMap.toLinearMap m = F φ.toContinuousMap m)
    (G : C(M, E₂) → C(M, E₁)) (hG : Continuous G)
    (heG : ∀ (ψ : PrecompModulePontryaginDual R₂ B E₂ M) (m : M),
      e.symm ((TauCeti.Algebra.PrecompModuleLinearMap.equivFun).symm
        ψ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap) m =
        G ψ.toModulePontryaginDual.toContinuousMap m)
    (φ : ModulePontryaginDual R₁ E₁ M) (m : M) :
    e.pontryaginDualPrecompEquiv F hF heF G hG heG φ m =
      e φ.toContinuousLinearMap.toLinearMap m := (rfl)

@[simp] theorem pontryaginDualPrecompEquiv_symm_apply {R₁ R₂ B S E₁ E₂ M : Type*}
    [Semiring R₁] [Semiring R₂] [CommSemiring B] [CommSemiring S] [Algebra S B]
    [AddCommGroup E₁] [Module R₁ E₁] [Module S E₁] [SMulCommClass R₁ S E₁]
    [TopologicalSpace E₁] [IsTopologicalAddGroup E₁] [ContinuousConstSMul S E₁]
    [AddCommGroup E₂] [Module R₂ E₂] [TopologicalSpace E₂] [IsTopologicalAddGroup E₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] [Module B M] [SMulCommClass R₂ B M]
    [TopologicalSpace M] [ContinuousConstSMul B M]
    (e : (M →ₗ[R₁] E₁) ≃ₗ[S] TauCeti.Algebra.PrecompModuleLinearMap R₂ B M E₂)
    (F : C(M, E₁) → C(M, E₂)) (hF : Continuous F)
    (heF : ∀ (φ : ModulePontryaginDual R₁ E₁ M) (m : M),
      e φ.toContinuousLinearMap.toLinearMap m = F φ.toContinuousMap m)
    (G : C(M, E₂) → C(M, E₁)) (hG : Continuous G)
    (heG : ∀ (ψ : PrecompModulePontryaginDual R₂ B E₂ M) (m : M),
      e.symm ((TauCeti.Algebra.PrecompModuleLinearMap.equivFun).symm
        ψ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap) m =
        G ψ.toModulePontryaginDual.toContinuousMap m)
    (ψ : PrecompModulePontryaginDual R₂ B E₂ M) (m : M) :
    (e.pontryaginDualPrecompEquiv F hF heF G hG heG).symm ψ m =
      e.symm ((TauCeti.Algebra.PrecompModuleLinearMap.equivFun).symm
        ψ.toModulePontryaginDual.toContinuousLinearMap.toLinearMap) m := (rfl)

end LinearEquiv

end Functoriality
