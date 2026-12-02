/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport

/-!
# The translation representation on locally constant functions

Let a group `G` act on a topological space `X` by homeomorphisms. Then `G` acts on the `R`-module
`LC(X, M)` of all locally constant functions `X → M` by translation,
`(g • f)(x) = f(g⁻¹ • x)`. For a closed subgroup `H` of a topological group `G` and `X = G ⧸ H`,
this is the representation of `G` on the locally constant functions on the coset space from which
parabolically induced and generalized Steinberg representations are built.

Pulling back along a continuous `G`-equivariant map `X → Y` intertwines the two translation
representations, and is injective when the map is surjective. When `X` is compact and the action
is jointly continuous, every locally constant function has compact support, so the translation
representation is smooth, by the smoothness of `TauCeti.compactlySupportedRep`.

## Main definitions

* `TauCeti.locallyConstantRep R G X M`: the translation representation of `G` on `LC(X, M)`.
* `TauCeti.locallyConstantRepComap R G M φ hφ`: pullback along a continuous equivariant map `φ`,
  as an intertwining map.

## Main results

* `TauCeti.locallyConstantRep_apply_apply`: `(g • f)(x) = f(g⁻¹ • x)`.
* `TauCeti.locallyConstantRep_apply_const`: constant functions are fixed.
* `TauCeti.locallyConstantRep_apply_eq_one`: an element acting trivially on `X` acts trivially.
* `TauCeti.isSmooth_locallyConstantRep`: on a compact space, the translation representation is
  smooth.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2.
-/

public section

noncomputable section

namespace TauCeti

variable (R G X M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Group G]
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- **The translation representation** of `G` on the locally constant functions `LC(X, M)`:
`(g • f)(x) = f(g⁻¹ • x)`. -/
def locallyConstantRep : Representation R G (LocallyConstant X M) where
  toFun g := LocallyConstant.comapₗ R ⟨(g⁻¹ • ·), continuous_const_smul _⟩
  map_one' := LinearMap.ext fun _ ↦ LocallyConstant.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by simp [mul_smul]

variable {R G X M}

@[simp]
theorem locallyConstantRep_apply_apply (g : G) (f : LocallyConstant X M) (x : X) :
    locallyConstantRep R G X M g f x = f (g⁻¹ • x) :=
  (rfl)

/-- Translation by `g` sends the value at `x` to the value at `g • x`. -/
theorem locallyConstantRep_apply_apply_smul (g : G) (f : LocallyConstant X M) (x : X) :
    locallyConstantRep R G X M g f (g • x) = f x := by
  simp

/-- Translation fixes the constant functions. -/
@[simp]
theorem locallyConstantRep_apply_const (g : G) (m : M) :
    locallyConstantRep R G X M g (LocallyConstant.const X m) = LocallyConstant.const X m := by
  ext
  simp

/-- An element acting trivially on `X` acts trivially on `LC(X, M)`. -/
theorem locallyConstantRep_apply_eq_one {g : G} (hg : ∀ x : X, g • x = x) :
    locallyConstantRep R G X M g = 1 := by
  have hg' (x : X) : g⁻¹ • x = x := by
    rw [inv_smul_eq_iff, hg]
  exact LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by simp [hg']

/-- On a space with at most one point, the translation representation is trivial. -/
instance [Subsingleton X] : (locallyConstantRep R G X M).IsTrivial where
  out _ := locallyConstantRep_apply_eq_one fun _ ↦ Subsingleton.elim _ _

section Comap

variable (R G M) {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Pullback along a continuous `G`-equivariant map** `φ : X → Y`, `f ↦ f ∘ φ`, intertwines the
translation representations on `LC(Y, M)` and `LC(X, M)`. -/
def locallyConstantRepComap (φ : C(X, Y)) (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) :
    (locallyConstantRep R G Y M).IntertwiningMap (locallyConstantRep R G X M) where
  toLinearMap := LocallyConstant.comapₗ R φ
  isIntertwining' g := LinearMap.ext fun f ↦ LocallyConstant.ext fun x ↦ by
    simp [← hφ]

variable {R G M}

@[simp]
theorem locallyConstantRepComap_apply_apply (φ : C(X, Y))
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (f : LocallyConstant Y M) (x : X) :
    locallyConstantRepComap R G M φ hφ f x = f (φ x) :=
  (rfl)

/-- Pullback along a surjective map is injective. -/
theorem locallyConstantRepComap_injective {φ : C(X, Y)}
    (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x) (hsurj : Function.Surjective φ) :
    Function.Injective (locallyConstantRepComap R G M φ hφ) :=
  LocallyConstant.comap_injective φ hsurj

end Comap

omit [ContinuousConstSMul G X] in
/-- On a compact space with a jointly continuous action of a topological group, every locally
constant function is fixed by an open subgroup: **the translation representation is smooth**. -/
instance isSmooth_locallyConstantRep [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X] [CompactSpace X] : (locallyConstantRep R G X M).IsSmooth :=
  .of_injective (σ := compactlySupportedRep R G X M)
    { toLinearMap := (LinearMap.id).codRestrict _ fun f ↦
        LocallyConstant.mem_compactlySupported.2 (HasCompactSupport.of_compactSpace f)
      isIntertwining' _ := LinearMap.ext fun _ ↦ Subtype.ext <| LocallyConstant.ext fun _ ↦ by
        simp }
    fun _ _ h ↦ congrArg Subtype.val h

end TauCeti
