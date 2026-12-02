/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.LocallyConstant.Compact
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# The translation representation on locally constant functions

Let a group `G` act on a topological space `X` by homeomorphisms. Then `G` acts on the `R`-module
`LocallyConstant X M` of locally constant `M`-valued functions by translation,
`(g • f)(x) = f(g⁻¹ • x)`. For `X = G ⧸ H` a coset space this is the representation of `G` on the
locally constant functions on `G ⧸ H`, from which the generalized Steinberg representations are
built as quotients when `H` runs over the standard parabolic subgroups.

A continuous `G`-equivariant map `φ : X → Y` pulls locally constant functions back along `φ`,
and this pullback intertwines the translation representations; it is injective when `φ` is
surjective. For coset spaces, `H ≤ K` gives the projection `G ⧸ H → G ⧸ K` and so an
intertwining map from the functions on `G ⧸ K` to the functions on `G ⧸ H`.

When `X` is compact and the action of the topological group `G` on `X` is jointly continuous,
the translation representation is smooth: a locally constant function on a compact space is fixed
by a neighbourhood of `1`. The compactly supported analogue on a noncompact `X` is
`TauCeti.compactlySupportedRep`.

## Main definitions

* `TauCeti.locallyConstantRep R G X M`: the translation representation of `G` on
  `LocallyConstant X M`.
* `TauCeti.locallyConstantRepComap R M φ hφ`: pullback along a continuous equivariant map, as an
  intertwining map.
* `TauCeti.locallyConstantRepQuotientComap R M h`: pullback along `G ⧸ H → G ⧸ K` for `H ≤ K`.
* `TauCeti.locallyConstantRepMap R G X φ`: composition with a linear map `φ : M → N` of
  coefficients, as an intertwining map.

## Main results

* `TauCeti.locallyConstantRep_apply_const`: constant functions are fixed.
* `TauCeti.isTrivial_locallyConstantRep`: on a subsingleton space such as `G ⧸ G`, the translation
  representation is trivial.
* `TauCeti.locallyConstantRepComap_injective`: pullback along a surjection is injective.
* `TauCeti.isSmooth_locallyConstantRep`: for a compact space with a continuous action, the
  translation representation is smooth.
-/

public section

noncomputable section

open Function

namespace TauCeti

variable (R G X M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Group G]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The translation representation** of `G` on `LocallyConstant X M`:
`(g • f)(x) = f(g⁻¹ • x)`. -/
def locallyConstantRep : Representation R G (LocallyConstant X M) where
  toFun g := LocallyConstant.comapₗ R ⟨(g⁻¹ • ·), continuous_const_smul _⟩
  map_one' := LinearMap.ext fun _ ↦ LocallyConstant.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun _ ↦ LocallyConstant.ext fun x ↦ by simp [mul_smul]

variable {R G X M}

@[simp]
theorem locallyConstantRep_apply (g : G) (f : LocallyConstant X M) (x : X) :
    locallyConstantRep R G X M g f x = f (g⁻¹ • x) :=
  (rfl)

/-- Translation by `g` sends the value at `x` to the value at `g • x`. -/
theorem locallyConstantRep_apply_smul (g : G) (f : LocallyConstant X M) (x : X) :
    locallyConstantRep R G X M g f (g • x) = f x := by
  simp

/-- Constant functions are fixed by translation. -/
@[simp]
theorem locallyConstantRep_apply_const (g : G) (m : M) :
    locallyConstantRep R G X M g (LocallyConstant.const X m) = LocallyConstant.const X m :=
  LocallyConstant.ext fun _ ↦ (rfl)

/-- On a subsingleton space, for instance `G ⧸ G`, translation is the identity. -/
@[simp]
theorem locallyConstantRep_apply_of_subsingleton [Subsingleton X] (g : G)
    (f : LocallyConstant X M) : locallyConstantRep R G X M g f = f :=
  LocallyConstant.ext fun _ ↦ congrArg f (Subsingleton.elim _ _)

/-- On a subsingleton space, for instance `G ⧸ G`, the translation representation is trivial. -/
instance isTrivial_locallyConstantRep [Subsingleton X] :
    (locallyConstantRep R G X M).IsTrivial where
  out g := LinearMap.ext (locallyConstantRep_apply_of_subsingleton g)

section Comap

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

variable (R M) in
/-- Pulling locally constant functions back along a continuous `G`-equivariant map
`φ : X → Y` intertwines the translation representations on `Y` and on `X`. -/
def locallyConstantRepComap (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    (locallyConstantRep R G Y M).IntertwiningMap (locallyConstantRep R G X M) where
  toLinearMap := LocallyConstant.comapₗ R φ
  isIntertwining' g := LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by
    simp [hφ]

@[simp]
theorem locallyConstantRepComap_apply (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (f : LocallyConstant Y M) (x : X) :
    locallyConstantRepComap R M φ hφ f x = f (φ x) :=
  (rfl)

/-- Pullback sends a constant function to the constant function with the same value. -/
@[simp]
theorem locallyConstantRepComap_const (φ : C(X, Y))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (m : M) :
    locallyConstantRepComap R M φ hφ (LocallyConstant.const Y m) = LocallyConstant.const X m :=
  (rfl)

/-- Pullback along a surjective map is injective. -/
theorem locallyConstantRepComap_injective {φ : C(X, Y)}
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hs : Surjective φ) :
    Injective (locallyConstantRepComap R M φ hφ) :=
  LocallyConstant.comap_injective φ hs

end Comap

section Map

variable {N : Type*} [AddCommMonoid N] [Module R N]

variable (R G X) in
/-- Composing locally constant functions with an `R`-linear map `φ : M → N` intertwines the
translation representations on `M`-valued and on `N`-valued functions. -/
def locallyConstantRepMap (φ : M →ₗ[R] N) :
    (locallyConstantRep R G X M).IntertwiningMap (locallyConstantRep R G X N) where
  toLinearMap := LocallyConstant.mapₗ R φ
  isIntertwining' _ := LinearMap.ext fun _ ↦ LocallyConstant.ext fun _ ↦ (rfl)

@[simp]
theorem locallyConstantRepMap_apply (φ : M →ₗ[R] N) (f : LocallyConstant X M) (x : X) :
    locallyConstantRepMap R G X φ f x = φ (f x) :=
  (rfl)

end Map

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

variable (R M) in
/-- For subgroups `H ≤ K`, pullback along the projection `G ⧸ H → G ⧸ K` as an intertwining map
from the translation representation on `LocallyConstant (G ⧸ K) M` to the one on
`LocallyConstant (G ⧸ H) M`. -/
def locallyConstantRepQuotientComap {H K : Subgroup G} (h : H ≤ K) :
    (locallyConstantRep R G (G ⧸ K) M).IntertwiningMap (locallyConstantRep R G (G ⧸ H) M) :=
  locallyConstantRepComap R M
    ⟨Subgroup.quotientMapOfLE h,
      (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 QuotientGroup.continuous_mk⟩
    fun g x ↦ by
      induction x using QuotientGroup.induction_on
      rfl

@[simp]
theorem locallyConstantRepQuotientComap_apply_mk {H K : Subgroup G} (h : H ≤ K)
    (f : LocallyConstant (G ⧸ K) M) (g : G) :
    locallyConstantRepQuotientComap R M h f (g : G ⧸ H) = f (g : G ⧸ K) :=
  (rfl)

/-- Pullback along `G ⧸ H → G ⧸ K` sends constant functions to constant functions. -/
@[simp]
theorem locallyConstantRepQuotientComap_const {H K : Subgroup G} (h : H ≤ K) (m : M) :
    locallyConstantRepQuotientComap R M h (LocallyConstant.const _ m) =
      LocallyConstant.const _ m :=
  (rfl)

/-- Pullback along `G ⧸ H → G ⧸ K` is injective, the projection being surjective. -/
theorem locallyConstantRepQuotientComap_injective {H K : Subgroup G} (h : H ≤ K) :
    Injective (locallyConstantRepQuotientComap R M h) :=
  locallyConstantRepComap_injective _ fun x ↦ by
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, rfl⟩

/-- Pulling back along `G ⧸ H → G ⧸ H` is the identity. -/
@[simp]
theorem locallyConstantRepQuotientComap_refl (H : Subgroup G) :
    locallyConstantRepQuotientComap R M (le_refl H) =
      Representation.IntertwiningMap.id (locallyConstantRep R G (G ⧸ H) M) := by
  ext f x
  induction x using QuotientGroup.induction_on
  rfl

/-- Pullbacks along `G ⧸ H → G ⧸ K → G ⧸ L` compose to the pullback along `G ⧸ H → G ⧸ L`. -/
theorem locallyConstantRepQuotientComap_comp {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L) :
    (locallyConstantRepQuotientComap R M hHK).comp (locallyConstantRepQuotientComap R M hKL) =
      locallyConstantRepQuotientComap R M (hHK.trans hKL) := by
  ext f x
  induction x using QuotientGroup.induction_on
  rfl

end Quotient

section Smooth

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [ContinuousSMul G X] [CompactSpace X]

/-- For a jointly continuous action on a compact space, every locally constant
function is fixed by a neighbourhood of `1`: **the translation representation is smooth**. -/
instance isSmooth_locallyConstantRep : (locallyConstantRep R G X M).IsSmooth where
  isOpen_stabilizer f := by
    -- Uniform local constancy of `(x, g) ↦ f (g • x)` over the compact space `X`, near `1`.
    obtain ⟨V, hVopen, hV1, hV⟩ := (f.isLocallyConstant.comp_continuous
      (continuous_snd.smul continuous_fst)).exists_isOpen_forall_mem_eq isCompact_univ (1 : G)
    refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hVopen.mem_nhds hV1)
      fun g hg ↦ ?_)
    rw [SetLike.mem_coe, Representation.mem_stabilizer]
    exact LocallyConstant.ext fun x ↦ by simpa using (hV g hg (g⁻¹ • x) (Set.mem_univ _)).symm

end Smooth

end TauCeti
