/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Idempotent
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# Cuts of invertible matrices over the finite adeles along disjoint sets of places

Let `𝔸_f` be the finite adeles of a Dedekind domain and `S` a set of finite places. For
`g ∈ GL_n(𝔸_f)` the cut `g_S` of `g` along the indicator `e_S` of `S` (`IsIdempotentElem.cutGL`) is
the matrix equal to `g` at the places of `S` and to `1` elsewhere. For disjoint `S` and `T`,
`e_{S ∪ T} = e_S + e_T` and `e_S e_T = 0`, so `g_{S ∪ T} = g_S g_T`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.cutGL_indicatorOne_union_of_disjoint`: `g_{S ∪ T} = g_S g_T`
  for disjoint `S` and `T`.

## Attribution

This generalizes, to any disjoint `S` and `T` and any `g`, the factorization along `S ∪ conj S`
inside the proof of `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.finitePart_det_eq_sq`
in `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant.Splitting`.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Set (HeightOneSpectrum R)}

/-- For disjoint sets `S` and `T` of finite places, the cut of `g ∈ GL_n(𝔸_f)` along `S ∪ T` is the
product of its cuts along `S` and `T`. -/
theorem cutGL_indicatorOne_union_of_disjoint (h : Disjoint S T)
    (g : GL ι (FiniteAdeleRing R K)) :
    (isIdempotentElem_indicatorOne (S ∪ T)).cutGL g =
      (isIdempotentElem_indicatorOne S).cutGL g * (isIdempotentElem_indicatorOne T).cutGL g := by
  rw [← IsIdempotentElem.cutGL_add_of_mul_eq_zero _ _
    (indicatorOne_mul_indicatorOne_of_disjoint h)]
  ext : 1
  rw [IsIdempotentElem.val_cutGL, IsIdempotentElem.val_cutGL, indicatorOne_union_of_disjoint h]

end IsDedekindDomain.FiniteAdeleRing
