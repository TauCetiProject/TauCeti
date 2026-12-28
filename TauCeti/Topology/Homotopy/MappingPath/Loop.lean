/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Fiber
import TauCeti.Topology.Path.Trans

/-!
# Concatenating paths onto the mapping-path fibre

A point of the mapping-path fibre `MappingPathFiber f k` is a pair `(x, γ)` of a source point `x`
and a path `γ` on the unit interval from `f x` to `k`. A path `ω` from `k` to `k'` can be
concatenated onto it, `(x, γ) ↦ (x, γ.trans ω)` (`TauCeti.MappingPathFiber.transPath`), giving a
point of the fibre over `k'`, continuously in the pair and the path. For `k' = k` this is the
fixed-interval form of the action of the loops at `k` on the fibre.

It is not an action in general: concatenation of paths on the unit interval is associative and
unital only up to reparametrization (`Path.forall_trans_trans_eq_iff`,
`Path.forall_trans_trans_refl_eq_iff`). Concatenating the constant loop fixes a point `(x, γ)`
exactly when `γ` is constant at `k` away from time `0`
(`TauCeti.MappingPathFiber.transPath_refl_eq_iff`). On a nonempty fibre, concatenation is
unital, and it is associative, exactly when `k` is the only point of its path component
(`TauCeti.MappingPathFiber.forall_transPath_refl_eq_iff`,
`TauCeti.MappingPathFiber.forall_transPath_transPath_eq_iff`); then every path ending at `k` is
constant, so a point of the fibre is determined by its source point
(`TauCeti.MappingPathFiber.proj_injective`). For the path fibration of the circle, the
mapping-path fibre of the identity over a point, neither law holds. The Moore-path model of the
same fibre, `TauCeti.MooreReplacement.Fiber`, carries a strict action, and the two are compared in
`TauCeti.Topology.PathSpace.Moore.Replacement.MappingPathFiber`.

## Main definitions

* `TauCeti.MappingPathFiber.transPath`: `((x, γ), ω) ↦ (x, γ.trans ω)`, from the fibre over `k` to
  the fibre over `k'`, for `ω` a path from `k` to `k'`.

## Main results

* `TauCeti.MappingPathFiber.transPath_refl_eq_iff`: the constant loop fixes `(x, γ)` exactly when
  `γ` is constant away from `0`.
* `TauCeti.MappingPathFiber.forall_transPath_refl_eq_iff`,
  `TauCeti.MappingPathFiber.forall_transPath_transPath_eq_iff`: concatenation is unital, or
  associative, exactly when the fibre is empty or `k` is alone in its path component.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public noncomputable section

open unitInterval

universe u v

namespace TauCeti.MappingPathFiber

variable {B : Type u} {K : Type v} [TopologicalSpace B] [TopologicalSpace K] (f : C(B, K)) (k : K)

/-- **Concatenation of paths onto the mapping-path fibre**: the path of `(x, γ)` followed by a path
`ω` from `k` to `k'`, `((x, γ), ω) ↦ (x, γ.trans ω)`, continuous in the pair and the path. -/
def transPath (k' : K) : C(MappingPathFiber f k × Path k k', MappingPathFiber f k') where
  toFun q := ⟨(q.1.val.1, ((toPath f k q.1).trans q.2).toContinuousMap), Path.source _,
    Path.target _⟩
  continuous_toFun := by
    refine ((continuous_subtypeVal.fst.comp continuous_fst).prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous fun q : (MappingPathFiber f k × Path k k') × I ↦ toPath f k q.1.1 q.2 := by
      simp only [coe_toPath]
      exact ((continuous_subtypeVal.snd.comp continuous_fst).comp continuous_fst).eval
        continuous_snd
    exact Path.trans_continuous_family (fun q : MappingPathFiber f k × Path k k' ↦ toPath f k q.1) h
      (fun q ↦ q.2) ((continuous_snd.comp continuous_fst).eval continuous_snd)

variable {k' : K}

/-- Concatenating a path keeps the source point. -/
@[simp]
theorem transPath_val_fst (q : MappingPathFiber f k) (ω : Path k k') :
    (transPath f k k' (q, ω)).val.1 = q.val.1 :=
  (rfl)

/-- The path of the concatenation is the path of `q` followed by the concatenated path. -/
@[simp]
theorem transPath_val_snd (q : MappingPathFiber f k) (ω : Path k k') :
    (transPath f k k' (q, ω)).val.2 = ((toPath f k q).trans ω).toContinuousMap :=
  (rfl)

/-- The path of the concatenation, as a path from `f x` to `k'`, is the path of `q` followed by
the concatenated path. -/
@[simp]
theorem toPath_transPath (q : MappingPathFiber f k) (ω : Path k k') :
    toPath f k' (transPath f k k' (q, ω)) =
      ((toPath f k q).trans ω).cast (congrArg f (transPath_val_fst f k q ω)) rfl :=
  Path.ext <| by rw [coe_toPath, transPath_val_snd, Path.cast_coe, Path.coe_toContinuousMap]

/-- For the constant map from a point to `b`, whose mapping-path fibre over `k` is the space of
paths from `b` to `k`, concatenation is that of paths. -/
@[simp]
theorem _root_.TauCeti.mappingPathFiberConstHomeomorphPath_transPath (b : K)
    (q : MappingPathFiber (.const Unit b) k) (ω : Path k k') :
    mappingPathFiberConstHomeomorphPath b k' (transPath _ k k' (q, ω)) =
      (mappingPathFiberConstHomeomorphPath b k q).trans ω := by
  ext t
  rw [mappingPathFiberConstHomeomorphPath_apply, transPath_val_snd, Path.coe_toContinuousMap,
    Path.trans_apply, Path.trans_apply]
  split_ifs
  · rw [mappingPathFiberConstHomeomorphPath_apply, coe_toPath]
  · rfl

/-- **Concatenating the constant loop fixes `(x, γ)` exactly when `γ` is constant at `k` away from
time `0`.** -/
theorem transPath_refl_eq_iff (q : MappingPathFiber f k) :
    transPath f k k (q, Path.refl k) = q ↔ ∀ t : I, 0 < t → toPath f k q t = k := by
  rw [← Path.trans_refl_eq_self_iff]
  refine ⟨fun h ↦ Path.ext ?_, fun h ↦ ext f k (by simp) fun t ↦ ?_⟩
  · simpa using congrArg (fun q : MappingPathFiber f k ↦ ⇑q.val.2) h
  · rw [coe_toPath, coe_toPath]
    simpa using congrArg (· t) h

/-- **Concatenation of loops onto the mapping-path fibre is unital exactly when the fibre is empty
or `k` is alone in its path component.** If `z ≠ k` is joined to `k`, concatenating a loop that
goes from `k` to `z` and back gives a point whose path is not constant away from `0`. -/
theorem forall_transPath_refl_eq_iff :
    (∀ q : MappingPathFiber f k, transPath f k k (q, Path.refl k) = q) ↔
      IsEmpty (MappingPathFiber f k) ∨ pathComponent k = {k} := by
  constructor
  · refine fun h ↦ (isEmpty_or_nonempty _).imp_right fun ⟨q⟩ ↦
      (Path.forall_trans_trans_refl_eq_iff (toPath f k q)).1 fun ℓ ↦ Path.ext <| funext fun t ↦ ?_
    simpa [Path.trans_apply] using congrArg (·.val.2 t) (h (transPath f k k (q, ℓ)))
  · rintro (h | h) q
    · exact isEmptyElim q
    · exact proj_injective f k h (by simp)

/-- **Concatenation of loops onto the mapping-path fibre is associative exactly when the fibre is
empty or `k` is alone in its path component.** If `z ≠ k` is joined to `k`, take `ℓ` a loop from
`k` to `z` and back and `δ` the constant loop: the two bracketings of `(x, γ) · ℓ · δ` are at `k`
and at `z` at time `5/8`. -/
theorem forall_transPath_transPath_eq_iff :
    (∀ (q : MappingPathFiber f k) (ℓ δ : Path k k),
      transPath f k k (transPath f k k (q, ℓ), δ) = transPath f k k (q, ℓ.trans δ)) ↔
      IsEmpty (MappingPathFiber f k) ∨ pathComponent k = {k} := by
  constructor
  · refine fun h ↦ (isEmpty_or_nonempty _).imp_right fun ⟨q⟩ ↦
      (Path.forall_trans_trans_eq_iff (toPath f k q)).1 fun ℓ δ ↦ Path.ext <| funext fun t ↦ ?_
    simpa [Path.trans_apply] using congrArg (·.val.2 t) (h q ℓ δ)
  · rintro (h | h) q ℓ δ
    · exact isEmptyElim q
    · exact proj_injective f k h (by simp)

end TauCeti.MappingPathFiber
