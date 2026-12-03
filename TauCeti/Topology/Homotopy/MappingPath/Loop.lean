/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Fiber
import TauCeti.Topology.Path.Trans

/-!
# Concatenating loops onto the mapping-path fibre

A point of the mapping-path fibre `MappingPathFiber f k` is a pair `(x, γ)` of a source point `x`
and a path `γ` on the unit interval from `f x` to `k`. A loop `ℓ` at `k` can be concatenated onto
the path, `(x, γ) ↦ (x, γ.trans ℓ)` (`TauCeti.MappingPathFiber.transLoop`), continuously in the
pair and the loop. This is the fixed-interval form of the action of the loops at `k` on the fibre.

It is not an action in general: concatenation of paths on the unit interval is associative and
unital only up to reparametrization (`Path.forall_trans_trans_eq_iff`,
`Path.forall_trans_trans_refl_eq_iff`). Concatenating the constant loop fixes a point `(x, γ)`
exactly when `γ` is constant at `k` away from time `0`
(`TauCeti.MappingPathFiber.transLoop_refl_eq_iff`). On a nonempty fibre, concatenation is
unital, and it is associative, exactly when `k` is the only point of its path component
(`TauCeti.MappingPathFiber.forall_transLoop_refl_eq_iff`,
`TauCeti.MappingPathFiber.forall_transLoop_transLoop_eq_iff`); then every path ending at `k` is
constant, so a point of the fibre is determined by its source point
(`TauCeti.MappingPathFiber.proj_injective`). For the path fibration of the circle, the
mapping-path fibre of the identity over a point, neither law holds. The Moore-path model of the
same fibre, `TauCeti.MooreReplacement.Fiber`, carries a strict action, and the two are compared in
`TauCeti.Topology.PathSpace.Moore.Replacement.MappingPathFiber`.

## Main definitions

* `TauCeti.MappingPathFiber.transLoop`: `((x, γ), ℓ) ↦ (x, γ.trans ℓ)`.

## Main results

* `TauCeti.MappingPathFiber.proj_injective`: when `k` is alone in its path component, a point of the
  fibre is determined by its source point.
* `TauCeti.MappingPathFiber.transLoop_refl_eq_iff`: the constant loop fixes `(x, γ)` exactly when
  `γ` is constant away from `0`.
* `TauCeti.MappingPathFiber.forall_transLoop_refl_eq_iff`,
  `TauCeti.MappingPathFiber.forall_transLoop_transLoop_eq_iff`: concatenation is unital, or
  associative, exactly when the fibre is empty or `k` is alone in its path component.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public noncomputable section

open unitInterval

universe u v

namespace TauCeti.MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K)) (k : K)

/-- **Concatenation of loops onto the mapping-path fibre**: the path of `(x, γ)` followed by a loop
`ℓ` at `k`, `((x, γ), ℓ) ↦ (x, γ.trans ℓ)`, continuous in the pair and the loop. -/
def transLoop : C(MappingPathFiber f k × Path k k, MappingPathFiber f k) where
  toFun q := ⟨(q.1.val.1, ((toPath f k q.1).trans q.2).toContinuousMap), Path.source _,
    Path.target _⟩
  continuous_toFun := by
    refine ((continuous_subtypeVal.fst.comp continuous_fst).prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous fun q : (MappingPathFiber f k × Path k k) × I ↦ toPath f k q.1.1 q.2 := by
      simp only [coe_toPath]
      exact ((continuous_subtypeVal.snd.comp continuous_fst).comp continuous_fst).eval
        continuous_snd
    exact Path.trans_continuous_family (fun q : MappingPathFiber f k × Path k k ↦ toPath f k q.1) h
      (fun q ↦ q.2) ((continuous_snd.comp continuous_fst).eval continuous_snd)

/-- Concatenating a loop keeps the source point. -/
@[simp]
theorem transLoop_val_fst (q : MappingPathFiber f k) (ℓ : Path k k) :
    (transLoop f k (q, ℓ)).val.1 = q.val.1 :=
  (rfl)

/-- The path of the concatenation is the path of `q` followed by the loop. -/
@[simp]
theorem transLoop_val_snd (q : MappingPathFiber f k) (ℓ : Path k k) :
    (transLoop f k (q, ℓ)).val.2 = ((toPath f k q).trans ℓ).toContinuousMap :=
  (rfl)

/-- The path of the concatenation, as a path from `f x` to `k`, is the path of `q` followed by
the loop. -/
@[simp]
theorem toPath_transLoop (q : MappingPathFiber f k) (ℓ : Path k k) :
    toPath f k (transLoop f k (q, ℓ)) =
      ((toPath f k q).trans ℓ).cast (congrArg f (transLoop_val_fst f k q ℓ)) rfl :=
  Path.ext <| by rw [coe_toPath, transLoop_val_snd, Path.cast_coe, Path.coe_toContinuousMap]

/-- Two points of the mapping-path fibre are equal when they have the same source point and their
paths agree at every time. -/
private theorem ext_of_apply_eq {q q' : MappingPathFiber f k} (h₁ : q.val.1 = q'.val.1)
    (h₂ : ∀ t, q.val.2 t = q'.val.2 t) : q = q' :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

/-- **When `k` is alone in its path component, a point of the mapping-path fibre is determined by
its source point**: every path ending at `k` is constant. -/
theorem proj_injective (hk : pathComponent k = {k}) : Function.Injective (proj f k) :=
  fun q q' h ↦ ext_of_apply_eq f k (by simpa using h) fun t ↦ by
    rw [← coe_toPath, ← coe_toPath, Path.apply_eq_of_pathComponent_eq_singleton hk,
      Path.apply_eq_of_pathComponent_eq_singleton hk]

/-- **Concatenating the constant loop fixes `(x, γ)` exactly when `γ` is constant at `k` away from
time `0`.** -/
theorem transLoop_refl_eq_iff (q : MappingPathFiber f k) :
    transLoop f k (q, Path.refl k) = q ↔ ∀ t : I, 0 < t → toPath f k q t = k := by
  rw [← Path.trans_refl_eq_self_iff]
  refine ⟨fun h ↦ Path.ext ?_, fun h ↦ ext_of_apply_eq f k rfl fun t ↦ ?_⟩
  · simpa using congrArg (fun q : MappingPathFiber f k ↦ ⇑q.val.2) h
  · simpa using congrArg (· t) h

/-- **Concatenation of loops onto the mapping-path fibre is unital exactly when the fibre is empty
or `k` is alone in its path component.** If `z ≠ k` is joined to `k`, concatenating a loop that
goes from `k` to `z` and back gives a point whose path is not constant away from `0`. -/
theorem forall_transLoop_refl_eq_iff :
    (∀ q : MappingPathFiber f k, transLoop f k (q, Path.refl k) = q) ↔
      IsEmpty (MappingPathFiber f k) ∨ pathComponent k = {k} := by
  constructor
  · refine fun h ↦ (isEmpty_or_nonempty _).imp_right fun ⟨q⟩ ↦
      (Path.forall_trans_trans_refl_eq_iff (toPath f k q)).1 fun ℓ ↦ Path.ext <| funext fun t ↦ ?_
    simpa [Path.trans_apply] using congrArg (·.val.2 t) (h (transLoop f k (q, ℓ)))
  · rintro (h | h) q
    · exact isEmptyElim q
    · exact proj_injective f k h (by simp)

/-- **Concatenation of loops onto the mapping-path fibre is associative exactly when the fibre is
empty or `k` is alone in its path component.** If `z ≠ k` is joined to `k`, take `ℓ` a loop from
`k` to `z` and back and `δ` the constant loop: the two bracketings of `(x, γ) · ℓ · δ` are at `k`
and at `z` at time `5/8`. -/
theorem forall_transLoop_transLoop_eq_iff :
    (∀ (q : MappingPathFiber f k) (ℓ δ : Path k k),
      transLoop f k (transLoop f k (q, ℓ), δ) = transLoop f k (q, ℓ.trans δ)) ↔
      IsEmpty (MappingPathFiber f k) ∨ pathComponent k = {k} := by
  constructor
  · refine fun h ↦ (isEmpty_or_nonempty _).imp_right fun ⟨q⟩ ↦
      (Path.forall_trans_trans_eq_iff (toPath f k q)).1 fun ℓ δ ↦ Path.ext <| funext fun t ↦ ?_
    simpa [Path.trans_apply] using congrArg (·.val.2 t) (h q ℓ δ)
  · rintro (h | h) q ℓ δ
    · exact isEmptyElim q
    · exact proj_injective f k h (by simp)

end TauCeti.MappingPathFiber
