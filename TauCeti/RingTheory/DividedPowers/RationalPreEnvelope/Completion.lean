/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# The `n`-adic divided power envelope of a subset

For a commutative ring `T`, a subset `J ⊆ T`, and a natural number `n`, the `n`-adic divided power
envelope `TauCeti.rationalPDEnvelope T J n` is the `(n)`-adic completion of the rational divided
power pre-envelope `TauCeti.rationalPDPreEnvelope T J`.

`rationalPDEnvelope T J n` is `n`-adically complete and `ℤ`-torsion-free
(`TauCeti.rationalPDEnvelope.isTorsionFree_int`). The image of every `x ∈ J` lies in
`TauCeti.factorialDvdPowIdeal (rationalPDEnvelope T J n)`, and for any `S`-algebra `T` and any
`ℤ`-torsion-free `n`-adically complete `S`-algebra `B`, every `S`-algebra homomorphism
`h : T →ₐ[S] B` mapping `J` into `TauCeti.factorialDvdPowIdeal B` factors uniquely through
`T → rationalPDEnvelope T J n`.

## Main definitions

* `TauCeti.rationalPDEnvelope T J n`: the `(n)`-adic completion of `rationalPDPreEnvelope T J`.
* `TauCeti.rationalPDEnvelope.ofPreEnvelope`: the canonical `S`-algebra homomorphism
  `rationalPDPreEnvelope T J →ₐ[S] rationalPDEnvelope T J n`.
* `AlgHom.liftRationalPDEnvelope`: the unique `S`-algebra homomorphism
  `rationalPDEnvelope T J n →ₐ[S] B` extending `h : T →ₐ[S] B` when `B` is `ℤ`-torsion-free and
  `n`-adically complete and `h '' J ⊆ factorialDvdPowIdeal B`.

## Main results

* `TauCeti.rationalPDEnvelope.ofPreEnvelope_apply`,
  `TauCeti.rationalPDEnvelope.ofPreEnvelope_algebraMap`,
  `TauCeti.rationalPDEnvelope.ofPreEnvelope_comp_toAlgHom`,
  `TauCeti.rationalPDEnvelope.of_algebraMap`: action of `ofPreEnvelope` and `AdicCompletion.of` on
  elements of the pre-envelope and on `T`.
* `TauCeti.rationalPDEnvelope.isAdicComplete`: `rationalPDEnvelope T J n` is `n`-adically complete.
* `TauCeti.rationalPDEnvelope.isTorsionFree_int`: `rationalPDEnvelope T J n` is `ℤ`-torsion-free.
* `TauCeti.rationalPDEnvelope.algebraMap_mem_factorialDvdPowIdeal`: every `x ∈ J` maps into
  `factorialDvdPowIdeal (rationalPDEnvelope T J n)`.
* `TauCeti.rationalPDEnvelope.algHom_ext`: two `S`-algebra homomorphisms from
  `rationalPDEnvelope T J n` into a `ℤ`-torsion-free `n`-adically Hausdorff `S`-algebra agree if
  they agree on `T`.
* `AlgHom.liftRationalPDEnvelope_of`, `AlgHom.liftRationalPDEnvelope_comp_ofPreEnvelope`,
  `AlgHom.liftRationalPDEnvelope_algebraMap`, `AlgHom.liftRationalPDEnvelope_comp_toAlgHom`,
  `AlgHom.liftRationalPDEnvelope_unique`, `AlgHom.existsUnique_lift_rationalPDEnvelope`: universal
  property of `rationalPDEnvelope T J n`.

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

/-- `rationalPDEnvelope T J n` is `n`-adically complete. -/
instance isAdicComplete (T : Type*) [CommRing T] (J : Set T) (n : ℕ) :
    IsAdicComplete (Ideal.span {(n : rationalPDEnvelope T J n)}) (rationalPDEnvelope T J n) := by
  simpa only [map_natCast] using
    AdicCompletion.isAdicComplete_span_singleton (n : rationalPDPreEnvelope T J)

/-- `rationalPDEnvelope T J n` is `ℤ`-torsion-free. -/
instance isTorsionFree_int (T : Type*) [CommRing T] (J : Set T) (n : ℕ) :
    Module.IsTorsionFree ℤ (rationalPDEnvelope T J n) :=
  AdicCompletion.isTorsionFree_int_span_natCast n

variable {T : Type*} [CommRing T] {J : Set T} {n : ℕ}

/-- The canonical `S`-algebra homomorphism from `rationalPDPreEnvelope T J` to its `n`-adic
completion `rationalPDEnvelope T J n`. -/
noncomputable def ofPreEnvelope (S : Type*) [CommRing S] [Algebra S T] :
    rationalPDPreEnvelope T J →ₐ[S] rationalPDEnvelope T J n :=
  -- Build via `AdicCompletion.instAlgebra` directly: `Subalgebra.toCommSemiring` otherwise
  -- prevents `AdicCompletion.instAlgebra` from firing for `Subalgebra` bases.
  let f := (AdicCompletion.instAlgebra (S := rationalPDPreEnvelope T J)
    (Ideal.span {(n : rationalPDPreEnvelope T J)})).algebraMap
  { toFun := f
    map_one' := f.map_one
    map_mul' := f.map_mul
    map_zero' := f.map_zero
    map_add' := f.map_add
    commutes' := fun s =>
      (AdicCompletion.algebraMap_apply (S := rationalPDPreEnvelope T J)
        (Ideal.span {(n : rationalPDPreEnvelope T J)})
        (algebraMap S (rationalPDPreEnvelope T J) s)).trans
        (AdicCompletion.algebraMap_apply (S := S)
          (Ideal.span {(n : rationalPDPreEnvelope T J)}) s).symm }

/-- `ofPreEnvelope` sends `y : rationalPDPreEnvelope T J` to `AdicCompletion.of _ _ y`. -/
@[simp]
theorem ofPreEnvelope_apply (S : Type*) [CommRing S] [Algebra S T]
    (y : rationalPDPreEnvelope T J) :
    ofPreEnvelope (J := J) (n := n) S y =
      AdicCompletion.of (Ideal.span {(n : rationalPDPreEnvelope T J)}) _ y :=
  AdicCompletion.algebraMap_apply (S := rationalPDPreEnvelope T J)
    (Ideal.span {(n : rationalPDPreEnvelope T J)}) y

/-- `AdicCompletion.of` sends `algebraMap T (rationalPDPreEnvelope T J) t` to
`algebraMap T (rationalPDEnvelope T J n) t`. -/
@[simp]
theorem of_algebraMap (t : T) :
    AdicCompletion.of (Ideal.span {(n : rationalPDPreEnvelope T J)}) _
        (algebraMap T (rationalPDPreEnvelope T J) t) =
      algebraMap T (rationalPDEnvelope T J n) t :=
  (AdicCompletion.algebraMap_apply _ t).symm

/-- On elements of `T`, `ofPreEnvelope` agrees with `algebraMap T (rationalPDEnvelope T J n)`. -/
theorem ofPreEnvelope_algebraMap (S : Type*) [CommRing S] [Algebra S T] (t : T) :
    ofPreEnvelope (J := J) (n := n) S (algebraMap T (rationalPDPreEnvelope T J) t) =
      algebraMap T (rationalPDEnvelope T J n) t := by
  rw [ofPreEnvelope_apply, of_algebraMap]

/-- Composing `ofPreEnvelope` with `T →ₐ[S] rationalPDPreEnvelope T J` yields
`T →ₐ[S] rationalPDEnvelope T J n`. -/
@[simp]
theorem ofPreEnvelope_comp_toAlgHom (S : Type*) [CommRing S] [Algebra S T] :
    (ofPreEnvelope (J := J) (n := n) S).comp
        (IsScalarTower.toAlgHom S T (rationalPDPreEnvelope T J)) =
      IsScalarTower.toAlgHom S T (rationalPDEnvelope T J n) :=
  AlgHom.ext (ofPreEnvelope_algebraMap (J := J) (n := n) S)

/-- Every `x ∈ J` maps into `TauCeti.factorialDvdPowIdeal (rationalPDEnvelope T J n)`. -/
theorem algebraMap_mem_factorialDvdPowIdeal {x : T} (hx : x ∈ J) :
    algebraMap T (rationalPDEnvelope T J n) x ∈
      factorialDvdPowIdeal (rationalPDEnvelope T J n) := by
  rw [← ofPreEnvelope_algebraMap (J := J) (n := n) T x]
  exact map_mem_factorialDvdPowIdeal (ofPreEnvelope T)
    (rationalPDPreEnvelope.algebraMap_mem_factorialDvdPowIdeal hx)

/-- Two `S`-algebra homomorphisms from `rationalPDEnvelope T J n` into a `ℤ`-torsion-free
`n`-adically Hausdorff `S`-algebra `B` are equal if they agree on `T`. -/
@[ext]
theorem algHom_ext {S B : Type*} [CommRing S] [CommRing B] [Algebra S T] [Algebra S B]
    [Module.IsTorsionFree ℤ B] [IsHausdorff (Ideal.span {(n : B)}) B]
    {g₁ g₂ : rationalPDEnvelope T J n →ₐ[S] B}
    (h : g₁.comp (IsScalarTower.toAlgHom S T (rationalPDEnvelope T J n)) =
      g₂.comp (IsScalarTower.toAlgHom S T (rationalPDEnvelope T J n))) :
    g₁ = g₂ := by
  have hpre : g₁.comp (ofPreEnvelope S) = g₂.comp (ofPreEnvelope S) := by
    apply rationalPDPreEnvelope.algHom_ext
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ofPreEnvelope_comp_toAlgHom]
    exact h
  have hn : AdicCompletion.of (Ideal.span {(n : rationalPDPreEnvelope T J)}) _
      (n : rationalPDPreEnvelope T J) = (n : rationalPDEnvelope T J n) :=
    (ofPreEnvelope_apply (J := J) (n := n) S _).symm.trans
      (map_natCast (ofPreEnvelope (T := T) (J := J) (n := n) S) n)
  refine AdicCompletion.algHom_ext_span_singleton (R := rationalPDPreEnvelope T J)
    (a := (n : rationalPDPreEnvelope T J)) (J := Ideal.span {(n : B)}) ?_ ?_
    (fun r => by simpa using AlgHom.congr_fun hpre r)
  all_goals
    rw [hn, map_natCast]
    exact Ideal.mem_span_singleton_self (n : B)

end Basic

end rationalPDEnvelope

end TauCeti

section UniversalProperty

open TauCeti

variable {S T B : Type*} [CommRing S] [CommRing T] [CommRing B] [Algebra S T] [Algebra S B]
  [Module.IsTorsionFree ℤ B] {J : Set T} {n : ℕ} [IsAdicComplete (Ideal.span {(n : B)}) B]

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

/-- Composing `AlgHom.liftRationalPDEnvelope` with `rationalPDEnvelope.ofPreEnvelope` recovers
`AlgHom.liftRationalPDPreEnvelope`. -/
@[simp]
theorem AlgHom.liftRationalPDEnvelope_comp_ofPreEnvelope (h : T →ₐ[S] B)
    (hJ : ∀ x ∈ J, h x ∈ factorialDvdPowIdeal B) :
    (h.liftRationalPDEnvelope (n := n) hJ).comp (rationalPDEnvelope.ofPreEnvelope S) =
      h.liftRationalPDPreEnvelope hJ :=
  AlgHom.ext fun y => by
    rw [AlgHom.comp_apply, rationalPDEnvelope.ofPreEnvelope_apply,
      AlgHom.liftRationalPDEnvelope_of]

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
    g = h.liftRationalPDEnvelope hJ :=
  rationalPDEnvelope.algHom_ext (hg.trans (h.liftRationalPDEnvelope_comp_toAlgHom hJ).symm)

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
