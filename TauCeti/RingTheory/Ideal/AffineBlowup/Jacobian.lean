/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Presentation
public import TauCeti.RingTheory.Kaehler.Hypersurface

import Mathlib.RingTheory.Kaehler.Polynomial
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Jacobian ideal of an affine blowup chart

In the chart of the first generator `a` of a weakly regular sequence `a, g₀, …, g_{m-1}`
generating `I`, the affine blowup algebra `A[I/a]` is presented by the `m` equations
`a Xᵢ - gᵢ = 0`, whose Jacobian matrix is `a • I_m`. The zeroth Fitting ideal of the relative
differentials `Ω[A[I/a]⁄A]` is therefore `(a)^m = (I · A[I/a])^m`.
Adapted from [QPainleve (Apache-2.0)][QPainleve].

[QPainleve]: https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Ramification.lean
-/

public section

open MvPolynomial RingTheory.Sequence

namespace Ideal

variable {A : Type*} [CommRing A] (S : Type*) [CommRing S]

/-- On the blowup chart of the first generator of a weakly regular sequence of length `m + 1`,
the zeroth Fitting ideal of the relative differentials is the `m`-th power of the extension of
the center ideal. -/
theorem fittingIdeal_kaehlerDifferential_affineBlowup_eq_map_pow
    {m : ℕ} {a : A} {g : Fin m → A} [Algebra A S] [IsLocalization.Away a S]
    (I : Ideal A) (hI : ofList (a :: List.ofFn g) = I) (h : IsWeaklyRegular A (a :: List.ofFn g)) :
    let B := I.affineBlowup a S
    letI : Algebra.FiniteType A B :=
      finiteType_affineBlowup_of_span_eq (List.finite_toSet (a :: List.ofFn g))
        (by simpa [ofList] using hI)
    TauCeti.fittingIdeal B Ω[B⁄A] 0 = I.map (algebraMap A B) ^ m := by
  subst I
  have : Algebra.FiniteType A ((ofList (a :: List.ofFn g)).affineBlowup a S) :=
    finiteType_affineBlowup_of_span_eq (List.finite_toSet (a :: List.ofFn g))
      (by simp [ofList])
  let B := (ofList (a :: List.ofFn g)).affineBlowup a S
  let e := mvPolynomialQuotEquivAffineBlowup S h
  let f : Fin m → MvPolynomial (Fin m) A := fun i ↦ C a * X i - C (g i)
  let b := KaehlerDifferential.mvPolynomialBasis A (Fin m)
  let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) A) :=
    Matrix.of fun i j ↦ b.coord i (KaehlerDifferential.D A (MvPolynomial (Fin m) A) (f j))
  have hM : M = (C a : MvPolynomial (Fin m) A) •
      (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) A)) := Matrix.ext fun i j ↦ by
    simp [M, f, b, Matrix.one_apply, Finsupp.single_apply, eq_comm, Algebra.smul_def,
      algebraMap_eq]
  have hcard : Fintype.card (Fin m) - 0 = m := by simp
  have hspan : span (Set.range fun rc : (Fin (Fintype.card (Fin m) - 0) → Fin m) ×
        (Fin (Fintype.card (Fin m) - 0) → Fin m) ↦ (M.submatrix rc.1 rc.2).det) =
      span {C a ^ m} := by
    refine le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr ?_)
    · rintro _ ⟨rc, rfl⟩
      have hsub : M.submatrix rc.1 rc.2 = (C a : MvPolynomial (Fin m) A) •
          ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) A)).submatrix rc.1 rc.2) := by
        ext1 i j; simp [hM]
      have hpow : Fintype.card (Fin (Fintype.card (Fin m) - 0)) = m := by simp
      dsimp only
      rw [hsub, Matrix.det_smul, hpow]
      exact mul_mem_right _ _ (subset_span rfl)
    · refine subset_span ⟨(Fin.cast hcard, Fin.cast hcard), ?_⟩
      have hsub : M.submatrix (Fin.cast hcard) (Fin.cast hcard) =
          (C a : MvPolynomial (Fin m) A) • 1 := by
        ext1 i j; simp [hM, Matrix.one_apply, Fin.ext_iff]
      dsimp only
      rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hcard]
  have hFitting : TauCeti.fittingIdeal (MvPolynomial (Fin m) A ⧸ span (Set.range f))
      Ω[(MvPolynomial (Fin m) A ⧸ span (Set.range f))⁄A] 0 =
      span {Quotient.mk (span (Set.range f)) (C a ^ m)} := by
    rw [TauCeti.fittingIdeal_kaehlerDifferential_quotient_span_range (K := A) f b 0,
      show (Matrix.of fun i j ↦ b.coord i (KaehlerDifferential.D A _ (f j))) = M from rfl,
      hspan, map_span, Set.image_singleton]
  have ha : a ∈ ofList (a :: List.ofFn g) := by
    rw [ofList_cons]
    exact mem_sup_left (subset_span rfl)
  dsimp only
  rw [TauCeti.fittingIdeal_kaehlerDifferential_eq_map_algEquiv e 0, hFitting,
    map_algebraMap_affineBlowup (S := S) ha, span_singleton_pow, map_span, Set.image_singleton]
  simp only [RingHom.coe_coe, map_pow]
  change span {e (algebraMap A _ a) ^ m} = span {algebraMap A B a ^ m}
  rw [e.commutes]

end Ideal
