/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# The `n`-adic divided power envelope of a subset

For a commutative ring `T`, a subset `J ⊆ T`, and a natural number `n`, the `n`-adic divided power
envelope `TauCeti.rationalPDEnvelope T J n` is the `(n)`-adic completion of the rational divided
power pre-envelope `TauCeti.rationalPDPreEnvelope T J`.

When `n ≠ 0`, `rationalPDEnvelope T J n` is `n`-adically complete and `n`-torsion-free
(`IsRegular (n : rationalPDEnvelope T J n)`), the image of every `x ∈ J` lies in
`TauCeti.factorialDvdPowIdeal (rationalPDEnvelope T J n)`, and for any `S`-algebra `T` and any
`ℤ`-torsion-free `n`-adically complete `S`-algebra `B`, every `S`-algebra homomorphism
`h : T →ₐ[S] B` mapping `J` into `TauCeti.factorialDvdPowIdeal B` factors uniquely through
`T → rationalPDEnvelope T J n`.

## Main definitions

* `TauCeti.rationalPDEnvelope T J n`: the `(n)`-adic completion of `rationalPDPreEnvelope T J`.
* `AlgHom.liftRationalPDEnvelope`: the unique `S`-algebra homomorphism
  `rationalPDEnvelope T J n →ₐ[S] B` extending `h : T →ₐ[S] B` when `B` is `ℤ`-torsion-free and
  `n`-adically complete and `h '' J ⊆ factorialDvdPowIdeal B`.

## Main results

* `TauCeti.rationalPDEnvelope.isAdicComplete`: `rationalPDEnvelope T J n` is `n`-adically complete.
* `TauCeti.rationalPDEnvelope.isRegular_natCast`: `n` is a regular element of
  `rationalPDEnvelope T J n` whenever `n ≠ 0`.
* `TauCeti.rationalPDEnvelope.algebraMap_mem_factorialDvdPowIdeal`: every `x ∈ J` maps into
  `factorialDvdPowIdeal (rationalPDEnvelope T J n)`.
* `AlgHom.liftRationalPDEnvelope_of`, `AlgHom.liftRationalPDEnvelope_algebraMap`,
  `AlgHom.liftRationalPDEnvelope_comp_toAlgHom`, `AlgHom.liftRationalPDEnvelope_unique`,
  `AlgHom.existsUnique_lift_rationalPDEnvelope`: universal property of `rationalPDEnvelope T J n`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/PadicComparison/Crystalline/DividedPowerEnvelope.lean`
  (`New.Variety.Envelope`, `New.Variety.Envelope.existsUnique_lift`,
  `New.Variety.Envelope.algebraMap_mem_pdIdeal`).
-/

public section

namespace TauCeti

/-- The `n`-adic divided power envelope of a subset `J ⊆ T`: the `(n)`-adic completion of
`rationalPDPreEnvelope T J`. -/
abbrev rationalPDEnvelope (T : Type*) [CommRing T] (J : Set T) (n : ℕ) : Type _ :=
  AdicCompletion (Ideal.span {(n : rationalPDPreEnvelope T J)}) (rationalPDPreEnvelope T J)

namespace rationalPDEnvelope

section Basic

universe u

/-- `rationalPDEnvelope T J n` is `n`-adically complete. -/
instance isAdicComplete (T : Type u) [CommRing T] (J : Set T) (n : ℕ) :
    IsAdicComplete (Ideal.span {(n : rationalPDEnvelope T J n)}) (rationalPDEnvelope T J n) := by
  have h (R : Type u) [CommRing R] :
      IsAdicComplete (Ideal.span {(n : AdicCompletion (Ideal.span {(n : R)}) R)})
        (AdicCompletion (Ideal.span {(n : R)}) R) := by
    have hmap : (Ideal.span {(n : R)}).map
        (algebraMap R (AdicCompletion (Ideal.span {(n : R)}) R)) =
        Ideal.span {(n : AdicCompletion (Ideal.span {(n : R)}) R)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [← hmap]
    exact AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton _)
  exact h (rationalPDPreEnvelope T J)

variable {T : Type u} [CommRing T] {J : Set T} {n : ℕ}

/-- For `n ≠ 0`, `n` is a regular element (non-zero-divisor) of `rationalPDEnvelope T J n`. -/
theorem isRegular_natCast (hn : n ≠ 0) :
    IsRegular (n : rationalPDEnvelope T J n) := by
  have h (R : Type u) [CommRing R] [Module.IsTorsionFree ℤ R] :
      IsRegular (n : AdicCompletion (Ideal.span {(n : R)}) R) := by
    have hpre : IsRegular (n : R) := by
      refine (Commute.isRegular_iff fun _ => Commute.all _ _).mpr ?_
      intro x y hxy
      have hsmul : (n : ℤ) • x = (n : ℤ) • y := by simpa [zsmul_eq_mul] using hxy
      exact smul_right_injective R (Int.natCast_ne_zero.mpr hn) hsmul
    simpa only [map_natCast] using hpre.adicCompletion
  exact h (rationalPDPreEnvelope T J)

/-- Every `x ∈ J` maps into `TauCeti.factorialDvdPowIdeal (rationalPDEnvelope T J n)`. -/
theorem algebraMap_mem_factorialDvdPowIdeal {x : T} (hx : x ∈ J) :
    algebraMap T (rationalPDEnvelope T J n) x ∈
      factorialDvdPowIdeal (rationalPDEnvelope T J n) := by
  have h (R : Type u) [CommRing R] [Algebra T R]
      (hx' : algebraMap T R x ∈ factorialDvdPowIdeal R) :
      algebraMap T (AdicCompletion (Ideal.span {(n : R)}) R) x ∈
        factorialDvdPowIdeal (AdicCompletion (Ideal.span {(n : R)}) R) := by
    rw [IsScalarTower.algebraMap_apply T R (AdicCompletion (Ideal.span {(n : R)}) R)]
    exact map_mem_factorialDvdPowIdeal _ hx'
  exact h (rationalPDPreEnvelope T J) (rationalPDPreEnvelope.algebraMap_mem_factorialDvdPowIdeal hx)

end Basic

end rationalPDEnvelope

end TauCeti

section UniversalProperty

open TauCeti

universe u v w

variable {S : Type u} {T : Type v} {B : Type w} [CommRing S] [CommRing T] [CommRing B]
  [Algebra S T] [Algebra S B] [Module.IsTorsionFree ℤ B] {J : Set T} {n : ℕ}
  [IsAdicComplete (Ideal.span {(n : B)}) B]

/-- The unique `S`-algebra lift of `h : T →ₐ[S] B` to `rationalPDEnvelope T J n`, for any
`ℤ`-torsion-free `n`-adically complete `S`-algebra `B` with `h '' J ⊆ factorialDvdPowIdeal B`. -/
noncomputable def AlgHom.liftRationalPDEnvelope (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) :
    rationalPDEnvelope T J n →ₐ[S] B :=
  let f : rationalPDPreEnvelope T J →ₐ[S] B := h.liftRationalPDPreEnvelope hJ
  have hf : Ideal.span {(n : rationalPDPreEnvelope T J)} ≤
      (Ideal.span {(n : B)}).comap f := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self (n : B)
  ((AdicCompletion.ofAlgEquiv (Ideal.span {(n : B)})).symm.toAlgHom.restrictScalars S).comp
    (AdicCompletion.mapₐ f hf)

/-- Evaluating `AlgHom.liftRationalPDEnvelope` on the image of `y : rationalPDPreEnvelope T J`
agrees with `AlgHom.liftRationalPDPreEnvelope`. -/
@[simp]
theorem AlgHom.liftRationalPDEnvelope_of (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) (y : rationalPDPreEnvelope T J) :
    h.liftRationalPDEnvelope (n := n) hJ
        (AdicCompletion.of (Ideal.span {(n : rationalPDPreEnvelope T J)}) _ y) =
      h.liftRationalPDPreEnvelope hJ y := by
  simp [AlgHom.liftRationalPDEnvelope]

/-- Evaluating `AlgHom.liftRationalPDEnvelope` on an element of `T` recovers `h`. -/
@[simp]
theorem AlgHom.liftRationalPDEnvelope_algebraMap (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) (t : T) :
    h.liftRationalPDEnvelope (n := n) hJ (algebraMap T (rationalPDEnvelope T J n) t) = h t := by
  rw [AdicCompletion.algebraMap_apply, AlgHom.liftRationalPDEnvelope_of,
    AlgHom.liftRationalPDPreEnvelope_algebraMap]

/-- Composing `AlgHom.liftRationalPDEnvelope` with `T →ₐ[S] rationalPDEnvelope T J n`
recovers `h`. -/
@[simp]
theorem AlgHom.liftRationalPDEnvelope_comp_toAlgHom (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) :
    (h.liftRationalPDEnvelope (n := n) hJ).comp
      (IsScalarTower.toAlgHom S T (rationalPDEnvelope T J n)) = h :=
  AlgHom.ext (h.liftRationalPDEnvelope_algebraMap hJ)

/-- Any `S`-algebra lift of `h` to `rationalPDEnvelope T J n` equals
`AlgHom.liftRationalPDEnvelope`. -/
theorem AlgHom.liftRationalPDEnvelope_unique (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) {g : rationalPDEnvelope T J n →ₐ[S] B}
    (hg : g.comp (IsScalarTower.toAlgHom S T (rationalPDEnvelope T J n)) = h) :
    g = h.liftRationalPDEnvelope hJ := by
  have hext (R : Type v) [CommRing R] [Algebra S R]
      {g₁ g₂ : AdicCompletion (Ideal.span {(n : R)}) R →ₐ[S] B}
      (hfg : ∀ y : R, g₁ (AdicCompletion.of _ R y) = g₂ (AdicCompletion.of _ R y)) :
      g₁ = g₂ := by
    have hle : ∀ (φ : AdicCompletion (Ideal.span {(n : R)}) R →ₐ[S] B),
        (Ideal.span {(n : R)}).map (algebraMap R (AdicCompletion (Ideal.span {(n : R)}) R)) ≤
          (Ideal.span {(n : B)}).comap φ.toRingHom := by
      intro φ
      rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_natCast]
      exact Ideal.mem_span_singleton_self (n : B)
    apply AlgHom.toRingHom_injective
    refine AdicCompletion.ringHom_ext (Submodule.fg_span_singleton _) (hle g₁) (hle g₂) ?_
    ext y
    exact hfg y
  let hinc (R : Type v) [CommRing R] [Algebra S R] :
      R →ₐ[S] AdicCompletion (Ideal.span {(n : R)}) R :=
    IsScalarTower.toAlgHom S R (AdicCompletion (Ideal.span {(n : R)}) R)
  have hcomp : g.comp (hinc (rationalPDPreEnvelope T J)) = h.liftRationalPDPreEnvelope hJ := by
    refine h.liftRationalPDPreEnvelope_unique hJ ?_
    ext t
    simpa [hinc, AdicCompletion.algebraMap_apply] using AlgHom.congr_fun hg t
  refine hext (rationalPDPreEnvelope T J) fun y => ?_
  have hy := AlgHom.congr_fun hcomp y
  simpa [hinc, AdicCompletion.algebraMap_apply, AlgHom.liftRationalPDEnvelope_of] using hy

/-- **Universal property of `rationalPDEnvelope T J n`.** Every `S`-algebra homomorphism
`h : T →ₐ[S] B` into a `ℤ`-torsion-free `n`-adically complete `S`-algebra `B` sending `J` into
`TauCeti.factorialDvdPowIdeal B` extends uniquely to `rationalPDEnvelope T J n`. -/
theorem AlgHom.existsUnique_lift_rationalPDEnvelope (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) :
    ∃! g : rationalPDEnvelope T J n →ₐ[S] B,
      g.comp (IsScalarTower.toAlgHom S T (rationalPDEnvelope T J n)) = h :=
  ⟨h.liftRationalPDEnvelope hJ, h.liftRationalPDEnvelope_comp_toAlgHom hJ,
    fun _ hg => h.liftRationalPDEnvelope_unique hJ hg⟩

end UniversalProperty
