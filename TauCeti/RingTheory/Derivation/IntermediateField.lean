/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Derivations on generated intermediate fields

If an `R`-derivation `d : Derivation R F M` into an `F`-module vanishes on an intermediate base
field `E` and maps every generator in `s : Set F` into an `F`-submodule `S`, then `d` maps the
entire intermediate field `E(s)` into `S`.

If instead `d : Derivation R F F` maps `E` into an intermediate field `L` of `F / E`, then it maps
every element of `L` separable over `E` into `L`. So a derivation of `F` that preserves `E`
preserves every separable algebraic extension of `E` inside `F`.

## Main results

* `Derivation.map_mem_of_mem_adjoin`: derivatives on `IntermediateField.adjoin E s` stay in any
  `F`-submodule containing the derivatives of `s`, provided `d` vanishes on `E`.
* `Derivation.apply_mem_of_isSeparable`: if `d` maps `E` into an intermediate field `L`, then it
  maps every element of `L` separable over `E` into `L`.
* `Derivation.ext_of_intermediateField_adjoin_eq_top`: two `R`-derivations out of `F` agreeing
  on `E` and on a generating set `s` over `E` are equal.

## References

`Derivation.apply_mem_of_isSeparable` is the general form of an argument for derivatives of
algebraic power series, R. P. Stanley, *Enumerative Combinatorics*, Volume 2, 2nd ed., Cambridge
University Press, 2023, (6.12), formalized by C. Defant in AxiomMath/EnumerativeCombinatorics
(<https://github.com/AxiomMath/EnumerativeCombinatorics>, Apache-2.0, commit
21382f1a5df31de0b713e59fd2bd0f8318cd6bfa),
`EnumerativeCombinatorics/AlgebraicSeries/DFiniteOfAlgebraic.lean`.
-/

public section

open Polynomial

namespace Derivation

/-- If an `R`-derivation `d : Derivation R F M` into an `F`-module vanishes on an intermediate
field `E` and maps every generator in `s` into an `F`-submodule `S`, then `d` maps the entire
intermediate field `E(s)` into `S`. -/
theorem map_mem_of_mem_adjoin {R E F M : Type*} [CommRing R] [Field E] [Field F]
    [Algebra R F] [Algebra E F] [AddCommGroup M] [Module R M] [Module F M]
    (d : Derivation R F M) (S : Submodule F M) {s : Set F}
    (hE : ∀ e : E, d (algebraMap E F e) = 0) (hs : ∀ z ∈ s, d z ∈ S) {x : F}
    (hx : x ∈ IntermediateField.adjoin E s) : d x ∈ S := by
  induction hx using IntermediateField.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap e => simp [hE e]
  | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul a b _ _ ha hb => rw [d.leibniz]; exact S.add_mem (S.smul_mem a hb) (S.smul_mem b ha)
  | inv a _ ha =>
    rw [d.leibniz_inv]
    exact S.smul_mem _ ha

/-- Let `L` be an intermediate field of `F / E`, and let `d` be a derivation of `F` that maps `E`
into `L`. Then `d` maps every element of `L` that is separable over `E` into `L`. -/
theorem apply_mem_of_isSeparable {R E F : Type*} [CommRing R] [Field E] [Field F] [Algebra R F]
    [Algebra E F] (d : Derivation R F F) {L : IntermediateField E F}
    (hE : ∀ e : E, d (algebraMap E F e) ∈ L) {x : F} (hxL : x ∈ L) (hx : IsSeparable E x) :
    d x ∈ L := by
  have hmem (p : E[X]) : aeval x p ∈ L := by
    rw [← Subtype.coe_mk (p := (· ∈ L)) x hxL, IntermediateField.aeval_coe]
    exact SetLike.coe_mem _
  -- The chain rule: `d (p(x))` is `p'(x) d x` up to an element of `L`.
  have hchain (p : E[X]) : d (aeval x p) - aeval x (derivative p) * d x ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      convert L.add_mem hp hq using 1
      simp only [map_add]
      ring
    | monomial n a =>
      convert L.mul_mem (pow_mem hxL n) (hE a) using 1
      simp only [aeval_monomial, derivative_monomial, leibniz, leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, map_mul, _root_.map_natCast]
      ring
  -- Apply it to the minimal polynomial of `x`.
  have h := hchain (minpoly E x)
  rw [minpoly.aeval, map_zero, zero_sub, neg_mem_iff] at h
  have h0 := hx.aeval_derivative_ne_zero (minpoly.aeval E x)
  exact mul_div_cancel_left₀ (d x) h0 ▸ L.div_mem h (hmem _)

/-- Two `R`-derivations out of a field `F` into an `F`-module that agree on an intermediate field
`E` and on a generating set `s` of `F` over `E` are equal. -/
theorem ext_of_intermediateField_adjoin_eq_top {R E F M : Type*} [CommRing R] [Field E] [Field F]
    [Algebra R F] [Algebra E F] [AddCommGroup M] [Module R M] [Module F M]
    {s : Set F} (hs : IntermediateField.adjoin E s = ⊤) {d₁ d₂ : Derivation R F M}
    (hE : ∀ e : E, d₁ (algebraMap E F e) = d₂ (algebraMap E F e))
    (h : Set.EqOn d₁ d₂ s) : d₁ = d₂ := by
  ext x
  have hmem := (d₁ - d₂).map_mem_of_mem_adjoin (⊥ : Submodule F M)
    (fun e ↦ by simp [hE e])
    (fun z hz ↦ (Submodule.mem_bot F).mpr (sub_eq_zero.mpr (h hz)))
    (hs.symm ▸ IntermediateField.mem_top (x := x))
  exact sub_eq_zero.mp ((Submodule.mem_bot F).mp hmem)

end Derivation
