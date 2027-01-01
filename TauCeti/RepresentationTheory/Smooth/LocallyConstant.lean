/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.LocallyConstant.Compact
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Quotient.Basic
import TauCeti.Topology.Algebra.GroupAction.Transitive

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
by a neighbourhood of `1`. On a noncompact `X`, its restriction to the compactly supported
functions is `TauCeti.compactlySupportedRep`.

## Main definitions

* `TauCeti.locallyConstantRep R G X M`: the translation representation of `G` on
  `LocallyConstant X M`.
* `TauCeti.locallyConstantRepConst R G X M`: the inclusion of the constant functions, as an
  intertwining map from the trivial representation on `M`.
* `TauCeti.locallyConstantRepComap R M φ hφ`: pullback along a continuous equivariant map, as an
  intertwining map.
* `TauCeti.locallyConstantRepQuotientComap R M h`: pullback along `G ⧸ H → G ⧸ K` for `H ≤ K`.
* `TauCeti.locallyConstantRepMap R G X φ`: composition with a linear map `φ : M → N` of
  coefficients, as an intertwining map.
* `Representation.matrixCoefficientMapCompInv ρ f`: for a linear map `f : V → M` on a smooth
  representation, the intertwining map from `V` to the locally constant functions `G → M` sending
  `v` to `g ↦ f (ρ g⁻¹ v)`.
* `Representation.matrixCoefficientMapCompInvEquiv ρ M`: these are all the intertwining maps, and
  `f` is recovered by evaluation at `1`.
* `TauCeti.locallyConstantRepInvariantsEquiv R M H K`: the invariants of an open subgroup `K` in
  `LocallyConstant (G ⧸ H) M` are the functions on the set of `K`-orbits in `G ⧸ H`.

## Main results

* `TauCeti.locallyConstantRep_apply_const`: constant functions are fixed.
* `TauCeti.locallyConstantRep_apply_mk`: on `G ⧸ H`, the translate by `a` of a function `f` has the
  value `f (a⁻¹ g)` at the class of `g`.
* `TauCeti.locallyConstantRep_apply_mk_one_of_mem`: on `G ⧸ H`, translation by `h ∈ H` does not
  change the value at the basepoint.
* `TauCeti.isTrivial_locallyConstantRep`: on a subsingleton space such as `G ⧸ G`, the translation
  representation is trivial.
* `TauCeti.locallyConstantRepConst_injective`: on a nonempty space the inclusion of the constant
  functions is injective.
* `TauCeti.locallyConstantRepComap_injective`: pullback along a surjection is injective.
* `TauCeti.locallyConstantRepMap_locallyConstantRepComap`: change of coefficients commutes with
  pullback.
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

theorem coe_locallyConstantRep (g : G) (f : LocallyConstant X M) :
    ⇑(locallyConstantRep R G X M g f) = f ∘ Homeomorph.smul g⁻¹ :=
  funext (locallyConstantRep_apply g f)

/-- Translation by `g` sends the value at `x` to the value at `g • x`. -/
theorem locallyConstantRep_apply_smul (g : G) (f : LocallyConstant X M) (x : X) :
    locallyConstantRep R G X M g f (g • x) = f x := by
  simp

/-- Constant functions are fixed by translation. -/
@[simp]
theorem locallyConstantRep_apply_const (g : G) (m : M) :
    locallyConstantRep R G X M g (LocallyConstant.const X m) = LocallyConstant.const X m :=
  LocallyConstant.ext fun _ ↦ (rfl)

variable (R G X M) in
/-- The inclusion of the constant functions intertwines the trivial representation on `M` with the
translation representation on `LocallyConstant X M`. -/
def locallyConstantRepConst :
    (Representation.trivial R G M).IntertwiningMap (locallyConstantRep R G X M) where
  toLinearMap := LocallyConstant.constₗ R
  isIntertwining' g := LinearMap.ext fun m ↦ (locallyConstantRep_apply_const (R := R) g m).symm

@[simp]
theorem locallyConstantRepConst_apply (m : M) :
    locallyConstantRepConst R G X M m = LocallyConstant.const X m :=
  (rfl)

/-- On a nonempty space the inclusion of the constant functions is injective. -/
theorem locallyConstantRepConst_injective [Nonempty X] :
    Injective (locallyConstantRepConst R G X M) := fun a b h ↦ by
  simpa using congr($h (Classical.arbitrary X))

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

/-- Change of coefficients commutes with pullback along a continuous equivariant map. -/
theorem locallyConstantRepMap_locallyConstantRepComap {Y : Type*} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (φ : M →ₗ[R] N) (ψ : C(X, Y))
    (hψ : ∀ (g : G) (x : X), ψ (g • x) = g • ψ x) (f : LocallyConstant Y M) :
    locallyConstantRepMap R G X φ (locallyConstantRepComap R M ψ hψ f) =
      locallyConstantRepComap R N ψ hψ (locallyConstantRepMap R G Y φ f) :=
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
  locallyConstantRepComap R M ⟨Subgroup.quotientMapOfLE h, Subgroup.continuous_quotientMapOfLE h⟩
    fun g x ↦ by
      induction x using QuotientGroup.induction_on
      rfl

@[simp]
theorem locallyConstantRepQuotientComap_apply_mk {H K : Subgroup G} (h : H ≤ K)
    (f : LocallyConstant (G ⧸ K) M) (g : G) :
    locallyConstantRepQuotientComap R M h f (g : G ⧸ H) = f (g : G ⧸ K) :=
  (rfl)

/-- On `G ⧸ H`, translation by `a` sends the value at the class of `g` to the value at the class of
`a⁻¹ g`. -/
theorem locallyConstantRep_apply_mk {H : Subgroup G} (a : G) (f : LocallyConstant (G ⧸ H) M)
    (g : G) : locallyConstantRep R G (G ⧸ H) M a f (g : G ⧸ H) = f ((a⁻¹ * g : G) : G ⧸ H) := by
  rw [locallyConstantRep_apply, MulAction.Quotient.smul_mk, smul_eq_mul]

/-- On `G ⧸ H`, translation by an element `h ∈ H` does not change the value at the basepoint
`H`, which `h` fixes. -/
theorem locallyConstantRep_apply_mk_one_of_mem {H : Subgroup G} {h : G} (hh : h ∈ H)
    (f : LocallyConstant (G ⧸ H) M) :
    locallyConstantRep R G (G ⧸ H) M h f ((1 : G) : G ⧸ H) = f ((1 : G) : G ⧸ H) := by
  rw [locallyConstantRep_apply_mk, mul_one]
  exact congrArg f (QuotientGroup.eq.2 (by simpa using hh))

/-- On `G ⧸ H`, translation by an element of the normal core of `H`, for instance a central element
of `G` in `H`, is the identity. -/
theorem locallyConstantRep_apply_of_mem_normalCore {H : Subgroup G} {g : G} (hg : g ∈ H.normalCore)
    (f : LocallyConstant (G ⧸ H) M) : locallyConstantRep R G (G ⧸ H) M g f = f := by
  refine LocallyConstant.ext fun x ↦ ?_
  rw [locallyConstantRep_apply, QuotientGroup.smul_eq_self_of_mem_normalCore (inv_mem hg)]

/-- Pullback along `G ⧸ H → G ⧸ K` sends constant functions to constant functions. -/
@[simp]
theorem locallyConstantRepQuotientComap_const {H K : Subgroup G} (h : H ≤ K) (m : M) :
    locallyConstantRepQuotientComap R M h (LocallyConstant.const _ m) =
      LocallyConstant.const _ m :=
  (rfl)

/-- Pullback along `G ⧸ H → G ⧸ K` is injective, the projection being surjective. -/
theorem locallyConstantRepQuotientComap_injective {H K : Subgroup G} (h : H ≤ K) :
    Injective (locallyConstantRepQuotientComap R M h) :=
  locallyConstantRepComap_injective _ (Subgroup.quotientMapOfLE_surjective h)

/-- Pulling back along `G ⧸ H → G ⧸ H` is the identity. -/
@[simp]
theorem locallyConstantRepQuotientComap_refl (H : Subgroup G) :
    locallyConstantRepQuotientComap R M (le_refl H) =
      Representation.IntertwiningMap.id (locallyConstantRep R G (G ⧸ H) M) := by
  ext f x
  induction x using QuotientGroup.induction_on
  rfl

/-- Pullbacks along `G ⧸ H → G ⧸ K → G ⧸ L` compose to the pullback along `G ⧸ H → G ⧸ L`. -/
@[simp]
theorem locallyConstantRepQuotientComap_comp {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L) :
    (locallyConstantRepQuotientComap R M hHK).comp (locallyConstantRepQuotientComap R M hKL) =
      locallyConstantRepQuotientComap R M (hHK.trans hKL) := by
  ext f x
  induction x using QuotientGroup.induction_on
  rfl

/-- Change of coefficients commutes with pullback along `G ⧸ H → G ⧸ K`. -/
theorem locallyConstantRepMap_locallyConstantRepQuotientComap {N : Type*} [AddCommMonoid N]
    [Module R N] {H K : Subgroup G} (h : H ≤ K) (φ : M →ₗ[R] N) (f : LocallyConstant (G ⧸ K) M) :
    locallyConstantRepMap R G _ φ (locallyConstantRepQuotientComap R M h f) =
      locallyConstantRepQuotientComap R N h (locallyConstantRepMap R G _ φ f) :=
  locallyConstantRepMap_locallyConstantRepComap _ _ _ f

end Quotient

section Invariants

variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

variable (R M) in
/-- **The invariants of an open subgroup.** The locally constant functions on `G ⧸ H` which are
fixed by an open subgroup `K` are the functions on the set of `K`-orbits in `G ⧸ H`. -/
def locallyConstantRepInvariantsEquiv (H : Subgroup G) (K : OpenSubgroup G) :
    Representation.invariants
        ((locallyConstantRep R G (G ⧸ H) M).comp (K : Subgroup G).subtype) ≃ₗ[R]
      (MulAction.orbitRel.Quotient (K : Subgroup G) (G ⧸ H) → M) where
  toFun f := TauCeti.MulAction.orbitRelQuotientLift (f : LocallyConstant (G ⧸ H) M) fun k x ↦ by
    simpa [Subgroup.smul_def] using congr($(f.property k⁻¹) x)
  map_add' _ _ := funext fun q ↦ q.inductionOn fun _ ↦ by simp
  map_smul' _ _ := funext fun q ↦ q.inductionOn fun _ ↦ by simp
  invFun c := ⟨⟨c ∘ Quotient.mk'', (QuotientGroup.isLocallyConstant_orbitRel_mk H K).comp c⟩,
    fun k ↦ LocallyConstant.ext fun x ↦ by
      rw [MonoidHom.comp_apply, locallyConstantRep_apply]
      exact congrArg c (Quotient.sound' ⟨k⁻¹, rfl⟩)⟩
  left_inv _ := Subtype.ext <| LocallyConstant.ext fun _ ↦
    TauCeti.MulAction.orbitRelQuotientLift_mk _
  right_inv _ := funext fun q ↦ q.inductionOn TauCeti.MulAction.orbitRelQuotientLift_mk

@[simp]
theorem locallyConstantRepInvariantsEquiv_apply_mk {H : Subgroup G} {K : OpenSubgroup G}
    (f : Representation.invariants
      ((locallyConstantRep R G (G ⧸ H) M).comp (K : Subgroup G).subtype))
    (x : G ⧸ H) :
    locallyConstantRepInvariantsEquiv R M H K f (Quotient.mk'' x) =
      (f : LocallyConstant (G ⧸ H) M) x :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

theorem locallyConstantRepInvariantsEquiv_apply {H : Subgroup G} {K : OpenSubgroup G}
    (f : Representation.invariants
      ((locallyConstantRep R G (G ⧸ H) M).comp (K : Subgroup G).subtype))
    (q : MulAction.orbitRel.Quotient (K : Subgroup G) (G ⧸ H)) :
    locallyConstantRepInvariantsEquiv R M H K f q = (f : LocallyConstant (G ⧸ H) M) q.out := by
  rw [← locallyConstantRepInvariantsEquiv_apply_mk, Quotient.out_eq']

@[simp]
theorem coe_locallyConstantRepInvariantsEquiv_symm_apply {H : Subgroup G} {K : OpenSubgroup G}
    (c : MulAction.orbitRel.Quotient (K : Subgroup G) (G ⧸ H) → M) (x : G ⧸ H) :
    ((locallyConstantRepInvariantsEquiv R M H K).symm c : LocallyConstant (G ⧸ H) M) x =
      c (Quotient.mk'' x) :=
  (rfl)

end Invariants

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

namespace Representation

open TauCeti

variable {R G V M : Type*} [Semiring R] [Group G] [TopologicalSpace G]
  [ContinuousConstSMul G G] [AddCommMonoid V] [Module R V] [AddCommMonoid M]
  [Module R M] (ρ : Representation R G V) [IsSmooth ρ]

/-- **Matrix coefficients of a functional, at the inverse.** For a smooth representation `ρ` and a
linear map `f : V → M`, the map sending `v` to the locally constant function `g ↦ f (ρ g⁻¹ v)`
intertwines `ρ` with the translation representation. -/
def matrixCoefficientMapCompInv (f : V →ₗ[R] M) :
    ρ.IntertwiningMap (locallyConstantRep R G G M) where
  toFun v := ⟨fun g ↦ f (ρ g⁻¹ v), (ρ.isLocallyConstant_orbit_inv v).comp f⟩
  map_add' _ _ := LocallyConstant.ext fun _ ↦ by simp
  map_smul' _ _ := LocallyConstant.ext fun _ ↦ by simp
  isIntertwining' g := LinearMap.ext fun v ↦ LocallyConstant.ext fun h ↦ by simp

@[simp]
theorem matrixCoefficientMapCompInv_apply_apply (f : V →ₗ[R] M) (v : V) (g : G) :
    ρ.matrixCoefficientMapCompInv f v g = f (ρ g⁻¹ v) :=
  (rfl)

variable (M) in
/-- **The universal property of the matrix coefficients.** The intertwining maps from a smooth
representation `V` of `G` to the locally constant functions `G → M` correspond to the linear maps
`V → M`: a linear map is sent to its matrix coefficients, and an intertwining map to its composite
with evaluation at `1`. -/
def matrixCoefficientMapCompInvEquiv :
    (V →ₗ[R] M) ≃+ ρ.IntertwiningMap (locallyConstantRep R G G M) where
  toFun := ρ.matrixCoefficientMapCompInv
  invFun Φ :=
    { toFun := fun v ↦ Φ v 1
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  left_inv f := LinearMap.ext fun v ↦ by simp
  right_inv Φ := IntertwiningMap.ext (LinearMap.ext fun v ↦ LocallyConstant.ext fun g ↦ by
    simp [Φ.isIntertwining])
  map_add' f f' := IntertwiningMap.ext (LinearMap.ext fun v ↦ LocallyConstant.ext fun g ↦ by simp)

@[simp]
theorem matrixCoefficientMapCompInvEquiv_apply (f : V →ₗ[R] M) :
    ρ.matrixCoefficientMapCompInvEquiv M f = ρ.matrixCoefficientMapCompInv f :=
  (rfl)

@[simp]
theorem matrixCoefficientMapCompInvEquiv_symm_apply_apply
    (Φ : ρ.IntertwiningMap (locallyConstantRep R G G M)) (v : V) :
    (ρ.matrixCoefficientMapCompInvEquiv M).symm Φ v = Φ v 1 :=
  (rfl)

end Representation
