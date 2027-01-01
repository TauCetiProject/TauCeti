/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import TauCeti.Algebra.Ring.Idempotent.Pair

/-!
# Ranges of intertwined projections

For idempotent continuous linear maps `p` and `q` on a topological module, the intertwiner
`U = TauCeti.intertwiner p q = q * p + (1 - q) * (1 - p)` satisfies `q * U = U * p`. When `U` is
invertible, it therefore carries the range of `p` isomorphically onto the range of `q`
(`ContinuousLinearMap.IsIdempotentElem.rangeEquiv`). This is the intertwining operator of a pair
of projections; it is the local chart of the image bundle of a continuous family of projections,
and it shows that nearby projections have isomorphic ranges.

For a retract `r ∘ i = id` of `M` through `N`, the extension `i ∘ e ∘ r` of an endomorphism `e`
of `M` is idempotent when `e` is, and `i` identifies the range of `e` with the range of
`i ∘ e ∘ r` (`ContinuousLinearMap.rangeEquivOfRetract`).

A pseudo-inverse `g` of `f`, with `f ∘ g ∘ f = f`, gives the projections `g ∘ f`
(`ContinuousLinearMap.isIdempotentElem_comp_of_comp_comp_eq_self`) and `f ∘ g`
(`ContinuousLinearMap.isIdempotentElem_comp_of_comp_comp_eq_self'`).

## Main definitions

* `ContinuousLinearMap.IsIdempotentElem.rangeEquiv`: the isomorphism of the ranges of `p` and
  `q` induced by the intertwiner `TauCeti.intertwiner p q`, when that operator is invertible.
* `ContinuousLinearMap.rangeEquivOfRetract`: the identification of the range of `e` with the
  range of its extension `i ∘ e ∘ r` along a retract.

## Main results

* `ContinuousLinearMap.IsIdempotentElem.comp_self`,
  `ContinuousLinearMap.IsIdempotentElem.comp_comp_self`: idempotence stated with `∘L` in place
  of `*`.
* `ContinuousLinearMap.IsIdempotentElem.comp_eq_right_iff`,
  `ContinuousLinearMap.IsIdempotentElem.mul_eq_right_iff`: an idempotent fixes a continuous
  linear map on the left iff its range contains the map's range.
* `ContinuousLinearMap.IsIdempotentElem.apply_coe_range`: an idempotent continuous linear map
  fixes every vector of its range.
* `ContinuousLinearMap.IsIdempotentElem.rangeRestrict_comp_subtypeL`: the corestriction of an
  idempotent continuous linear map to its range is a retraction of the inclusion of the range.
* `ContinuousLinearMap.IsIdempotentElem.completeSpace_range`: the range of an idempotent
  continuous linear map on a complete space is complete.
* `ContinuousLinearMap.isIdempotentElem_comp_comp_of_retract`: the extension of an idempotent
  along a retract is idempotent.
* `ContinuousLinearMap.isIdempotentElem_comp_of_comp_comp_eq_self`,
  `ContinuousLinearMap.isIdempotentElem_comp_of_comp_comp_eq_self'`: if `g` is a pseudo-inverse
  of `f`, then `g ∘ f` and `f ∘ g` are continuous projections.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter I, §4.6, for the
  intertwining operator of a pair of projections.
-/

public section

open scoped Ring

open TauCeti

namespace ContinuousLinearMap.IsIdempotentElem

section Semiring

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  {p : M →L[R] M}

/-- An idempotent continuous linear map composed with itself is itself. -/
theorem comp_self (hp : IsIdempotentElem p) : p ∘L p = p :=
  (mul_def p p).symm.trans hp.eq

/-- Idempotence in the left-associated form `(X ∘L p) ∘L p = X ∘L p`, for any `X` out of `M`. -/
theorem comp_comp_self {N : Type*} [TopologicalSpace N] [AddCommMonoid N] [Module R N]
    (hp : IsIdempotentElem p) (X : M →L[R] N) : (X ∘L p) ∘L p = X ∘L p := by
  rw [comp_assoc, comp_self hp]

/-- An idempotent continuous linear map `p` fixes `a` on the left (`p ∘L a = a`) if and only if
the range of `a` is contained in the range of `p`. -/
theorem comp_eq_right_iff (hp : IsIdempotentElem p) {N : Type*} [TopologicalSpace N]
    [AddCommMonoid N] [Module R N] (a : N →L[R] M) :
    p ∘L a = a ↔ a.range ≤ p.range := by
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.IsIdempotentElem.comp_eq_right_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp) a.toLinearMap

/-- An idempotent continuous linear endomorphism `p` satisfies `p * a = a` if and only if the
range of `a` is contained in the range of `p`. -/
theorem mul_eq_right_iff (hp : IsIdempotentElem p) (a : M →L[R] M) :
    p * a = a ↔ a.range ≤ p.range := by
  rw [ContinuousLinearMap.mul_def]
  exact comp_eq_right_iff hp a

/-- The corestriction of an idempotent continuous linear map to its range is a retraction of the
inclusion of the range. -/
theorem rangeRestrict_comp_subtypeL (hp : IsIdempotentElem p) :
    p.rangeRestrict ∘L p.range.subtypeL = .id R p.range := by
  ext ⟨_, y, rfl⟩
  simpa only [comp_apply, Submodule.subtypeL_apply, coe_rangeRestrict,
    Set.subtypeVal_rangeFactorization, id_apply, coe_coe, mul_apply_eq_comp] using congr($hp.eq y)

end Semiring

variable {R M : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  {p q : M →L[R] M}

/-- An idempotent continuous linear map fixes every vector of its range. -/
@[simp]
theorem apply_coe_range (hp : IsIdempotentElem p) (w : p.range) : p w = w :=
  (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hp)).mp w.property

variable [IsTopologicalAddGroup M]

/-- Where the intertwiner is invertible, its inverse intertwines `q` with `p`. -/
private theorem inverse_intertwiner_mul (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hU : IsUnit (intertwiner p q)) :
    (intertwiner p q)⁻¹ʳ * q = p * (intertwiner p q)⁻¹ʳ := by
  have h := congr((intertwiner p q)⁻¹ʳ * $((hp.intertwiner_mul hq).symm) * (intertwiner p q)⁻¹ʳ)
  simpa only [mul_assoc, Ring.mul_inverse_cancel _ hU, Ring.inverse_mul_cancel_left _ _ hU,
    mul_one] using h

private theorem apply_intertwiner (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (v : M) :
    q (intertwiner p q v) = intertwiner p q (p v) :=
  congr($((hp.intertwiner_mul hq).symm) v)

private theorem inverse_intertwiner_apply (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hU : IsUnit (intertwiner p q)) (v : M) :
    (intertwiner p q)⁻¹ʳ (q v) = p ((intertwiner p q)⁻¹ʳ v) :=
  congr($(inverse_intertwiner_mul hp hq hU) v)

private theorem intertwiner_mem_range (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (w : p.range) : intertwiner p q w ∈ q.range :=
  ⟨intertwiner p q w,
    (apply_intertwiner hp hq w).trans congr(intertwiner p q $(apply_coe_range hp w))⟩

private theorem inverse_intertwiner_mem_range (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hU : IsUnit (intertwiner p q)) (w : q.range) :
    (intertwiner p q)⁻¹ʳ w ∈ p.range :=
  ⟨(intertwiner p q)⁻¹ʳ w,
    (inverse_intertwiner_apply hp hq hU w).symm.trans
      congr((intertwiner p q)⁻¹ʳ $(apply_coe_range hq w))⟩

/-- **Intertwined projections have isomorphic ranges.** For idempotents `p` and `q` such that
the intertwiner `U = intertwiner p q = q * p + (1 - q) * (1 - p)` is invertible, `U` restricts to
an isomorphism from the range of `p` onto the range of `q`, with inverse the restriction of
`U⁻¹`. -/
noncomputable def rangeEquiv (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hU : IsUnit (intertwiner p q)) : p.range ≃L[R] q.range :=
  .ofContinuousLinearMap ((intertwiner p q ∘L p.range.subtypeL).codRestrict q.range
      (intertwiner_mem_range hp hq))
    (((intertwiner p q)⁻¹ʳ ∘L q.range.subtypeL).codRestrict p.range
      (inverse_intertwiner_mem_range hp hq hU))
    (ContinuousLinearMap.ext fun w ↦ Subtype.ext (congr($(Ring.mul_inverse_cancel _ hU) (w : M))))
    (ContinuousLinearMap.ext fun w ↦ Subtype.ext (congr($(Ring.inverse_mul_cancel _ hU) (w : M))))

variable (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
  (hU : IsUnit (intertwiner p q))

/-- The isomorphism of ranges applies the intertwiner `intertwiner p q`. -/
@[simp]
theorem coe_rangeEquiv_apply (w : p.range) :
    (rangeEquiv hp hq hU w : M) = intertwiner p q w :=
  (rfl)

/-- The inverse isomorphism of ranges applies the inverse of the intertwiner `intertwiner p q`. -/
@[simp]
theorem coe_rangeEquiv_symm_apply (w : q.range) :
    ((rangeEquiv hp hq hU).symm w : M) = (intertwiner p q)⁻¹ʳ w :=
  (rfl)

/-- The range of an idempotent continuous linear map on a complete space is complete. -/
theorem completeSpace_range {R M : Type*} [Ring R] [UniformSpace M] [T1Space M] [CompleteSpace M]
    [AddCommGroup M] [IsTopologicalAddGroup M] [Module R M] {p : M →L[R] M}
    (hp : IsIdempotentElem p) : CompleteSpace p.range :=
  (isClosed_range hp).completeSpace_coe

end ContinuousLinearMap.IsIdempotentElem

namespace ContinuousLinearMap

/-- If `g` is a pseudo-inverse of `f`, that is `f ∘ g ∘ f = f`, then `g ∘ f` is a projection. -/
theorem isIdempotentElem_comp_of_comp_comp_eq_self {R M N : Type*} [Semiring R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] [TopologicalSpace N] [AddCommMonoid N]
    [Module R N] {f : M →L[R] N} {g : N →L[R] M} (hfg : f ∘L g ∘L f = f) :
    IsIdempotentElem (g ∘L f) := by
  ext v
  simpa using congrArg g congr($hfg v)

/-- If `g` is a pseudo-inverse of `f`, that is `f ∘ g ∘ f = f`, then `f ∘ g` is a projection.
See `ContinuousLinearMap.isIdempotentElem_comp_of_comp_comp_eq_self` for `g ∘ f`. -/
theorem isIdempotentElem_comp_of_comp_comp_eq_self' {R M N : Type*} [Semiring R]
    [TopologicalSpace M] [AddCommMonoid M] [Module R M] [TopologicalSpace N] [AddCommMonoid N]
    [Module R N] {f : M →L[R] N} {g : N →L[R] M} (hfg : f ∘L g ∘L f = f) :
    IsIdempotentElem (f ∘L g) := by
  ext w
  exact congr($hfg (g w))

section Retract

variable {R M N : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N] {i : M →L[R] N} {r : N →L[R] M}

/-- For a retract `r ∘ i = id` of `M` through `N`, the extension `i ∘ e ∘ r` of an idempotent `e`
of `M` is an idempotent of `N`. -/
theorem isIdempotentElem_comp_comp_of_retract {e : M →L[R] M} (he : IsIdempotentElem e)
    (hri : r.comp i = .id R M) : IsIdempotentElem (i.comp (e.comp r)) := by
  have hri' (x : M) : r (i x) = x := by simpa using DFunLike.congr_fun hri x
  have hee (x : M) : e (e x) = e x := congr($he.eq x)
  ext x : 1
  simp [hri', hee]

/-- For a retract `r ∘ i = id` of `M` through `N`, the inclusion `i` identifies the range of an
endomorphism `e` of `M` with the range of its extension `i ∘ e ∘ r`. -/
noncomputable def rangeEquivOfRetract (e : M →L[R] M) (hri : r.comp i = .id R M) :
    LinearMap.range (e : M →ₗ[R] M) ≃ₗ[R]
      LinearMap.range ((i : M →ₗ[R] N) ∘ₗ (e : M →ₗ[R] M) ∘ₗ (r : N →ₗ[R] M)) :=
  have hri' (x : M) : r (i x) = x := by simpa using DFunLike.congr_fun hri x
  (Submodule.equivMapOfInjective (i : M →ₗ[R] N) (Function.LeftInverse.injective hri') _).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top]
      exact LinearMap.range_eq_top.2 (Function.LeftInverse.surjective hri')))

/-- The identification of ranges along a retract applies the inclusion `i`. -/
@[simp]
theorem coe_rangeEquivOfRetract_apply (e : M →L[R] M) (hri : r.comp i = .id R M)
    (x : LinearMap.range (e : M →ₗ[R] M)) : (rangeEquivOfRetract e hri x : N) = i x :=
  (rfl)

/-- The inverse identification of ranges along a retract applies the retraction `r`. -/
@[simp]
theorem coe_rangeEquivOfRetract_symm_apply (e : M →L[R] M) (hri : r.comp i = .id R M)
    (y : LinearMap.range ((i : M →ₗ[R] N) ∘ₗ (e : M →ₗ[R] M) ∘ₗ (r : N →ₗ[R] M))) :
    ((rangeEquivOfRetract e hri).symm y : M) = r y := by
  obtain ⟨x, rfl⟩ := (rangeEquivOfRetract e hri).surjective y
  rw [LinearEquiv.symm_apply_apply, coe_rangeEquivOfRetract_apply]
  exact (DFunLike.congr_fun hri (x : M)).symm

end Retract

end ContinuousLinearMap
