/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Basic facts about continuous linear maps

A commutative square of continuous (semi)linear maps between topological modules is also a
commutative square of the underlying (semi)linear maps. This lets results about commuting squares
of linear maps, such as the module snake lemma, be applied to continuous linear maps.

A continuous linear map vanishes exactly when its underlying linear map does, and precomposing
with a continuous linear equivalence does not change whether it vanishes. Precomposition with a
surjective continuous linear map is injective. A continuous semilinear map whose scalar ring
homomorphism is surjective vanishes exactly when the submodule range of its underlying semilinear
map is trivial.

A continuous linear map out of `κ → R`, with `κ` finite, is determined by its values on the
coordinate vectors `Pi.single k 1`, and expands as `f x = ∑ k, x k • f (Pi.single k 1)`.

A semilinear family `μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃` of continuous semilinear maps becomes a
family of semilinear maps after composing with the coercion `ContinuousLinearMap.coeLMₛₗ`, and
then Mathlib's algebraic flip `LinearMap.flip` applies to it.

## Main results

* `ContinuousLinearMap.toLinearMap_comp_eq`: a commutative square of continuous semilinear maps
  commutes after coercion to semilinear maps.
* `ContinuousLinearMap.toLinearMap_eq_zero`: a continuous semilinear map is zero exactly when its
  underlying semilinear map is.
* `ContinuousLinearMap.ne_zero_of_injective`: an injective continuous semilinear map out of a
  nontrivial module is nonzero.
* `ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff`: `L ∘ e = 0` exactly when `L = 0`,
  for a continuous semilinear equivalence `e`.
* `ContinuousLinearMap.cancel_right`: precomposition with a surjective continuous semilinear map
  is injective.
* `Function.Surjective.clm_comp_ne_zero`: precomposition with a surjective continuous semilinear
  map preserves nonvanishing.
* `ContinuousLinearMap.range_toLinearMap_eq_bot`: for a surjective scalar ring homomorphism, a
  continuous semilinear map is zero exactly when the submodule range of its underlying semilinear
  map is `⊥`.
* `ContinuousLinearMap.comp_smulRight`: postcomposing a scalar-valued map multiplied by a vector
  applies the outer map to the vector.
* `ContinuousLinearMap.surjective_iff_ne_zero`: a continuous linear functional is surjective
  exactly when it is nonzero.
* `ContinuousLinearMap.pi_ext_single_one`: a continuous linear map out of `κ → R`, `κ` finite, is
  determined by its values on the coordinate vectors.
* `ContinuousLinearMap.apply_eq_sum_smul_single`: the expansion
  `f x = ∑ k, x k • f (Pi.single k 1)` of such a map in the coordinate vectors.
* `ContinuousLinearMap.units_inv_apply_apply`, `ContinuousLinearMap.units_apply_inv_apply`: a
  unit continuous linear endomorphism and its inverse undo each other pointwise.
* `Subgroup.smul_eq_apply`: an element `g` of a group of unit continuous linear endomorphisms acts
  on vectors by application, `g • x = g x`.
* `Subgroup.apply_mem_of_mapsTo`: such an element, as an operator, maps every invariant set of the
  group into itself.
* `ContinuousLinearMap.mul_self_eq_neg_one_iff_comp_eq_neg_id`: `A * A = -1` in the ring of
  continuous linear endomorphisms is `A ∘ A = -id`.
* `ContinuousLinearMap.involutive_of_mul_self_eq_one`: a continuous linear endomorphism `f` with
  `f * f = 1` is involutive.
* `ContinuousLinearMap.pow_two_mul_eq_comp`: `f ^ (2 * n) = fⁿ ∘ fⁿ`.
* `ContinuousLinearMap.ker_equiv_comp_comp_symm`: the kernel of a conjugate `e ∘ T ∘ f⁻¹` by
  continuous linear equivalences is the image of the kernel of `T` under `f`.
* `ContinuousLinearMap.ker_smul_one_sub`: for a scalar `c ≠ 0`, `ker (c - T) = ker (1 - c⁻¹ T)`.
* `LinearMap.flip_coeLMₛₗ_comp_apply`: evaluation of the algebraic flip of such a family `μ`,
  `((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip y x = μ x y`.
* `RingHom.map_apply_map_comm`: for a ring homomorphism `F` from a commutative semiring into the
  continuous linear endomorphisms, the operators `F r` and `F s` commute pointwise.
* `ContinuousLinearMap.indicator_apply`: applying the indicator of a family of continuous
  semilinear maps to a vector gives the indicator of the applied family.
-/

public section

namespace ContinuousLinearMap

variable {R₁ R₂ R₃ R₄ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃] [Semiring R₄]
  {σ₁₂ : R₁ →+* R₂} {σ₁₃ : R₁ →+* R₃} {σ₂₄ : R₂ →+* R₄} {σ₃₄ : R₃ →+* R₄} {σ₁₄ : R₁ →+* R₄}
  [RingHomCompTriple σ₁₂ σ₂₄ σ₁₄] [RingHomCompTriple σ₁₃ σ₃₄ σ₁₄]
  {M₁ M₂ M₃ M₄ : Type*}
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R₁ M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₂ M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R₃ M₃]
  [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R₄ M₄]

/-- A commutative square of continuous semilinear maps commutes as a square of semilinear
maps. -/
theorem toLinearMap_comp_eq {f : M₁ →SL[σ₁₂] M₂} {g : M₃ →SL[σ₃₄] M₄} {i : M₁ →SL[σ₁₃] M₃}
    {i' : M₂ →SL[σ₂₄] M₄} (h : g ∘SL i = i' ∘SL f) :
    (g : M₃ →ₛₗ[σ₃₄] M₄) ∘ₛₗ (i : M₁ →ₛₗ[σ₁₃] M₃) =
      (i' : M₂ →ₛₗ[σ₂₄] M₄) ∘ₛₗ (f : M₁ →ₛₗ[σ₁₂] M₂) := by
  rw [← toLinearMap_comp, h, toLinearMap_comp]

/-- A continuous semilinear map is zero exactly when its underlying semilinear map is zero. -/
@[simp, norm_cast]
theorem toLinearMap_eq_zero {f : M₁ →SL[σ₁₂] M₂} : (f : M₁ →ₛₗ[σ₁₂] M₂) = 0 ↔ f = 0 :=
  coe_injective.eq_iff' toLinearMap_zero

/-- An injective continuous semilinear map out of a nontrivial module is nonzero. This is the
continuous version of `LinearMap.ne_zero_of_injective`. -/
theorem ne_zero_of_injective [Nontrivial M₁] {f : M₁ →SL[σ₁₂] M₂} (hf : Function.Injective f) :
    f ≠ 0 := fun h ↦
  LinearMap.ne_zero_of_injective (f := (f : M₁ →ₛₗ[σ₁₂] M₂)) hf (toLinearMap_eq_zero.2 h)

/-- Precomposing with a continuous semilinear equivalence gives the zero map exactly when the
original map is zero. -/
theorem comp_continuousLinearEquiv_eq_zero_iff {σ₂₁ : R₂ →+* R₁} [RingHomInvPair σ₁₂ σ₂₁]
    [RingHomInvPair σ₂₁ σ₁₂] (L : M₂ →SL[σ₂₄] M₄)
    (e : M₁ ≃SL[σ₁₂] M₂) : L.comp (e : M₁ →SL[σ₁₂] M₂) = 0 ↔ L = 0 := by
  refine ⟨fun h ↦ ext fun v ↦ ?_, fun h ↦ by rw [h, zero_comp]⟩
  simpa using congr($h (e.symm v))

/-- Precomposition with a surjective continuous semilinear map is injective: `f ∘ g = f' ∘ g`
exactly when `f = f'`. This is `LinearMap.cancel_right` for continuous semilinear maps. -/
theorem cancel_right {g : M₁ →SL[σ₁₂] M₂} {f f' : M₂ →SL[σ₂₄] M₄}
    (hg : Function.Surjective g) : f.comp g = f'.comp g ↔ f = f' :=
  ⟨fun h ↦ ext <| hg.forall.2 fun x ↦ congr($h x), fun h ↦ h ▸ rfl⟩

/-- A nonzero continuous semilinear map remains nonzero after precomposition with a
surjective continuous semilinear map. -/
theorem _root_.Function.Surjective.clm_comp_ne_zero {g : M₁ →SL[σ₁₂] M₂}
    (hg : Function.Surjective g) {f : M₂ →SL[σ₂₄] M₄} (hf : f ≠ 0) : f.comp g ≠ 0 := by
  simpa only [zero_comp] using mt (cancel_right (f := f) (f' := 0) hg).mp hf

/-- A continuous semilinear map `f`, along a surjective scalar ring homomorphism `σ₁₂`, is the
zero map exactly when the submodule range of its underlying semilinear map is `⊥`. Surjectivity of
`σ₁₂` is what makes `LinearMap.range` a submodule of the target. -/
@[simp]
theorem range_toLinearMap_eq_bot [RingHomSurjective σ₁₂] {f : M₁ →SL[σ₁₂] M₂} :
    (f : M₁ →ₛₗ[σ₁₂] M₂).range = ⊥ ↔ f = 0 :=
  LinearMap.range_eq_bot.trans toLinearMap_eq_zero

/-- Postcomposing `ℓ.smulRight v` by a continuous linear map applies the map to `v`.
The scalar values of `ℓ` can lie in a second semiring acting compatibly on both modules. -/
theorem comp_smulRight {S : Type*} [Semiring S] [TopologicalSpace S] [Module R₁ S]
    [Module R₁ M₂] [Module R₁ M₃] [Module S M₂] [Module S M₃]
    [IsScalarTower R₁ S M₂] [IsScalarTower R₁ S M₃]
    [ContinuousSMul S M₂] [ContinuousSMul S M₃] [LinearMap.CompatibleSMul M₂ M₃ S R₁]
    (L : M₂ →L[R₁] M₃) (ℓ : M₁ →L[R₁] S) (v : M₂) :
    L ∘L (ℓ.smulRight v) = ℓ.smulRight (L v) := by
  ext x
  exact L.map_smul_of_tower (ℓ x) v

/-- A continuous linear functional with values in a division semiring is surjective exactly when
it is nonzero. -/
theorem surjective_iff_ne_zero {R M : Type*} [DivisionSemiring R] [TopologicalSpace R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] {f : M →L[R] R} :
    Function.Surjective f ↔ f ≠ 0 :=
  LinearMap.surjective_iff_ne_zero.trans (not_congr (coe_inj (g := 0)))

/-- A continuous linear map out of `κ → R`, with `κ` finite, is determined by its values on the
coordinate vectors `Pi.single k 1`. -/
theorem pi_ext_single_one {R M κ : Type*} [Semiring R] [TopologicalSpace R] [TopologicalSpace M]
    [AddCommMonoid M] [Module R M] [Finite κ] [DecidableEq κ] {f g : (κ → R) →L[R] M}
    (h : ∀ k, f (Pi.single k 1) = g (Pi.single k 1)) : f = g :=
  coe_injective <| LinearMap.pi_ext' fun k ↦ LinearMap.ext_ring <| h k

/-- A continuous linear map out of `κ → R`, with `κ` finite, expanded in the coordinate vectors:
`f x = ∑ k, x k • f (Pi.single k 1)`. -/
theorem apply_eq_sum_smul_single {R M κ : Type*} [Semiring R] [TopologicalSpace R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] [Fintype κ] [DecidableEq κ]
    (f : (κ → R) →L[R] M) (x : κ → R) : f x = ∑ k, x k • f (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [map_sum]

/-- Applying the inverse of a unit continuous linear endomorphism undoes applying the unit. -/
@[simp]
theorem units_inv_apply_apply (u : (M₁ →L[R₁] M₁)ˣ) (x : M₁) :
    (↑u⁻¹ : M₁ →L[R₁] M₁) ((u : M₁ →L[R₁] M₁) x) = x := by
  rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]

/-- Applying a unit continuous linear endomorphism undoes applying its inverse. -/
@[simp]
theorem units_apply_inv_apply (u : (M₁ →L[R₁] M₁)ˣ) (x : M₁) :
    (u : M₁ →L[R₁] M₁) ((↑u⁻¹ : M₁ →L[R₁] M₁) x) = x := by
  rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]

/-- An element of a group `G` of invertible operators acts on a vector by application.

This is not a `simp` lemma: rewriting `g • x` to an application would keep the `simp` lemmas on
group actions, such as `MulAction.orbit_smul` and `inv_smul_smul`, from applying. -/
theorem _root_.Subgroup.smul_eq_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [ContinuousAdd M] {G : Subgroup (M →L[R] M)ˣ} (g : G) (x : M) :
    g • x = ((g : (M →L[R] M)ˣ) : M →L[R] M) x := by
  rw [Subgroup.smul_def, Units.smul_def, ContinuousLinearMap.smul_def]

/-- The elements of a group `G` of invertible operators, as operators, map a `G`-invariant set into
itself. -/
theorem _root_.Subgroup.apply_mem_of_mapsTo {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [ContinuousAdd M] {G : Subgroup (M →L[R] M)ˣ} {Y : Set M}
    (hY : ∀ g : G, Set.MapsTo (g • ·) Y Y) {g : (M →L[R] M)ˣ} (hg : g ∈ G) {x : M} (hx : x ∈ Y) :
    (g : M →L[R] M) x ∈ Y := by
  simpa only [Subgroup.smul_eq_apply] using hY ⟨g, hg⟩ hx

/-- `A * A = -1` in the ring of continuous linear endomorphisms is `A ∘ A = -id`. -/
theorem mul_self_eq_neg_one_iff_comp_eq_neg_id {R M : Type*} [Ring R] [TopologicalSpace M]
    [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M] {A : M →L[R] M} :
    A * A = -1 ↔ A.comp A = -ContinuousLinearMap.id R M := by
  rw [mul_def, one_def]

/-- A continuous linear endomorphism `f` with `f * f = 1` is involutive. -/
theorem involutive_of_mul_self_eq_one {f : M₁ →L[R₁] M₁} (h : f * f = 1) :
    Function.Involutive f :=
  fun x ↦ by rw [← mul_apply_eq_comp, h, one_apply_eq_self]

/-- The `2 n`-th power of a continuous linear endomorphism `f` is the composite `fⁿ ∘ fⁿ`. -/
theorem pow_two_mul_eq_comp (f : M₁ →L[R₁] M₁) (n : ℕ) : f ^ (2 * n) = (f ^ n) ∘L (f ^ n) := by
  rw [two_mul, pow_add, mul_def]

/-- The kernel of a conjugate `e ∘ T ∘ f⁻¹` by continuous linear equivalences `e` and `f` is the
image of the kernel of `T` under `f`. -/
theorem ker_equiv_comp_comp_symm {R E F E' F' : Type*} [Semiring R] [TopologicalSpace E]
    [AddCommMonoid E] [Module R E] [TopologicalSpace F] [AddCommMonoid F] [Module R F]
    [TopologicalSpace E'] [AddCommMonoid E'] [Module R E'] [TopologicalSpace F']
    [AddCommMonoid F'] [Module R F'] (e : F ≃L[R] F') (T : E →L[R] F) (f : E ≃L[R] E') :
    LinearMap.ker ((e : F →L[R] F') ∘L T ∘L (f.symm : E' →L[R] E)).toLinearMap =
      (LinearMap.ker T.toLinearMap).map (f : E →L[R] E').toLinearMap := by
  rw [toLinearMap_comp, toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearEquiv.ker_comp,
    LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, ContinuousLinearEquiv.toLinearEquiv_symm,
    LinearEquiv.symm_symm, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

/-- For a scalar `c ≠ 0`, the nullspace of `c - T` is that of `1 - c⁻¹ T`, since
`c - T = c (1 - c⁻¹ T)`. -/
theorem ker_smul_one_sub {𝕜 M : Type*} [Field 𝕜] [TopologicalSpace M] [AddCommGroup M]
    [IsTopologicalAddGroup M] [Module 𝕜 M] [ContinuousConstSMul 𝕜 M] {c : 𝕜} (hc : c ≠ 0)
    (T : M →L[𝕜] M) :
    LinearMap.ker ((c • 1 - T : M →L[𝕜] M) : M →ₗ[𝕜] M) =
      LinearMap.ker ((1 - c⁻¹ • T : M →L[𝕜] M) : M →ₗ[𝕜] M) := by
  conv_lhs => rw [← smul_inv_smul₀ hc T, ← smul_sub]
  rw [toLinearMap_smul, LinearMap.ker_smul _ _ hc]

/-- Applying the indicator of a family of continuous semilinear maps to a vector gives the
indicator of the applied family. -/
theorem indicator_apply {α : Type*} (s : Set α) (v : α → M₁ →SL[σ₁₂] M₂) (a : α) (x : M₁) :
    s.indicator v a x = s.indicator (fun a ↦ v a x) a := by
  by_cases ha : a ∈ s <;> simp [ha]

end ContinuousLinearMap

namespace LinearMap

variable {R₁ R₂ R₃ : Type*} [Semiring R₁] [Semiring R₂] [Semiring R₃]
  {σ₁₃ : R₁ →+* R₃} {σ₂₃ : R₂ →+* R₃} {M₁ M₂ M₃ : Type*}
  [AddCommMonoid M₁] [Module R₁ M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R₂ M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R₃ M₃] [ContinuousAdd M₃]
  [ContinuousConstSMul R₃ M₃] [SMulCommClass R₃ R₃ M₃]

/-- Evaluation of the algebraic flip of a semilinear family `μ` of continuous semilinear maps,
with each `μ x` viewed as a semilinear map through `ContinuousLinearMap.coeLMₛₗ`: it sends `y`
and then `x` to `μ x y`. -/
theorem flip_coeLMₛₗ_comp_apply (μ : M₁ →ₛₗ[σ₁₃] M₂ →SL[σ₂₃] M₃) (y : M₂) (x : M₁) :
    ((ContinuousLinearMap.coeLMₛₗ σ₂₃).comp μ).flip y x = μ x y := by
  rw [flip_apply, comp_apply, ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe]

end LinearMap

namespace RingHom

variable {S R M : Type*} [CommSemiring S] [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [ContinuousAdd M]

/-- The operators `F r` and `F s` commute when `F` is a ring homomorphism from a commutative
semiring into the continuous linear endomorphisms of `M`. -/
theorem map_apply_map_comm (F : S →+* (M →L[R] M)) (r s : S) (x : M) :
    F r (F s x) = F s (F r x) := by
  simpa only [mul_apply_eq_comp] using
    DFunLike.congr_fun ((Commute.all r s).map F).eq x

end RingHom
