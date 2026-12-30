/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Regular.RegularSequence

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Regular.NatCast

/-!
# Regular elements and regular sequences in `AdjoinRoot`

The tail of a weakly regular sequence `a, b, tl` stays weakly regular in
`(R[X] ⧸ (a X - b)) ⧸ (a)`, by coefficient reduction and flatness of a polynomial ring.

For a monic polynomial `f`, the free `R`-module `R[X]/(f)` is flat, so the regular elements of `R`
stay regular in it (`Polynomial.Monic.isRegular_adjoinRoot_of`). In particular the nonzero integers
do if `R` is torsion-free (`Polynomial.Monic.isRegular_natCast_adjoinRoot`). If `R` is an algebra
over `S`, the elements of `S` which are regular on `R` stay regular on `R[X]/(f)`
(`Polynomial.Monic.isSMulRegular_adjoinRoot`).
-/

public section

section Monic

open Polynomial

variable {R : Type*} [CommRing R] {f : R[X]}

/-- A regular element of `R` is regular in `R[X]/(f)` for `f` monic. -/
theorem Polynomial.Monic.isRegular_adjoinRoot_of (hf : f.Monic) {r : R} (hr : IsRegular r) :
    IsRegular (AdjoinRoot.of f r) := by
  have := hf.free_adjoinRoot
  exact isLeftRegular_iff_isRegular.1 (hr.left.isSMulRegular.of_flat (S := AdjoinRoot f))

/-- Let `R` be an algebra over `S`. An element of `S` which is regular on `R` is regular on
`R[X]/(f)` for `f` monic. -/
theorem Polynomial.Monic.isSMulRegular_adjoinRoot {S : Type*} [CommSemiring S] [Algebra S R]
    (hf : f.Monic) {c : S} (hc : IsSMulRegular R c) : IsSMulRegular (AdjoinRoot f) c := by
  rw [← isSMulRegular_algebraMap_iff R] at hc ⊢
  rw [← isSMulRegular_algebraMap_iff (AdjoinRoot f), AdjoinRoot.algebraMap_eq]
  exact (hf.isRegular_adjoinRoot_of (isLeftRegular_iff_isRegular.1 hc)).left.isSMulRegular

/-- If `R` is torsion-free as a `ℤ`-module and `f` is monic, a nonzero integer is regular in
`R[X]/(f)`. -/
theorem Polynomial.Monic.isRegular_natCast_adjoinRoot [Module.IsTorsionFree ℤ R] (hf : f.Monic)
    {k : ℕ} (hk : k ≠ 0) : IsRegular (k : AdjoinRoot f) := by
  have : HasUniqueDiv R := .of_isTorsionFree ℤ R
  simpa using hf.isRegular_adjoinRoot_of (TauCeti.isRegular_natCast_of_ne_zero (S := R) hk)

end Monic

namespace RingTheory.Sequence.IsWeaklyRegular

/-- If `a, b, tl` is weakly regular, the tail remains weakly regular after adjoining a root of
`a X - b` and reducing modulo `a`. -/
theorem isWeaklyRegular_adjoinRoot_quot_of_cons_cons {R : Type*} [CommRing R]
    {a b : R} {tl : List R} (h : IsWeaklyRegular R (a :: b :: tl)) :
    let p₀ := Polynomial.C a * Polynomial.X - Polynomial.C b
    IsWeaklyRegular (AdjoinRoot p₀ ⧸ Ideal.span {AdjoinRoot.of p₀ a})
      (tl.map fun r ↦
        Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of p₀ a}) (AdjoinRoot.of p₀ r)) := by
  intro p₀
  have h₁ := (TauCeti.isWeaklyRegular_cons_iff_isWeaklyRegular_quotient a _).1 h
  have h₂ := (TauCeti.isWeaklyRegular_cons_iff_isWeaklyRegular_quotient
    (Ideal.Quotient.mk (Ideal.span {a}) b) _).1 h₁.2
  have hmap : (Ideal.span {a, b}).map (Ideal.Quotient.mk (Ideal.span {a})) =
      Ideal.span {Ideal.Quotient.mk (Ideal.span {a}) b} := by
    rw [Ideal.map_span, Set.image_pair, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span rfl), Ideal.span_insert, Ideal.span_singleton_zero, bot_sup_eq]
  have hle : Ideal.span {a} ≤ Ideal.span {a, b} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_insert a {b}))
  let e0 : ((R ⧸ Ideal.span {a}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {a}) b}) ≃+*
      (R ⧸ Ideal.span {a, b}) :=
    ((Ideal.quotEquivOfEq hmap).symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hle)
  have hq : IsWeaklyRegular (R ⧸ Ideal.span {a, b})
      (tl.map (Ideal.Quotient.mk (Ideal.span {a, b}))) := by
    have := RingHomInvPair.of_ringEquiv e0
    have := RingHomInvPair.of_ringEquiv_symm e0
    convert (e0.toSemilinearEquiv.isWeaklyRegular_congr' _).mp h₂.2
    simp only [List.map_map, Function.comp_def, e0, Ideal.quotEquivOfEq_symm]
    exact List.map_congr_left fun x _ ↦
      (DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk (h := hle) x).symm
  have : Module.Free (R ⧸ Ideal.span {a, b}) (Polynomial (R ⧸ Ideal.span {a, b})) :=
    Module.Free.of_basis (Polynomial.basisMonomials _)
  have hflat := hq.of_flat (S := Polynomial (R ⧸ Ideal.span {a, b}))
  let e1 := (AdjoinRoot.quotSpanEquivPolynomial a b).symm
  have hmap_elem (r : R) :
      e1.toRingEquiv (algebraMap (R ⧸ Ideal.span {a, b})
          (Polynomial (R ⧸ Ideal.span {a, b})) (Ideal.Quotient.mk (Ideal.span {a, b}) r)) =
        Ideal.Quotient.mk (Ideal.span {AdjoinRoot.of p₀ a}) (AdjoinRoot.of p₀ r) := by
    -- `e1` commutes with the algebra maps from `R`.
    simpa [Polynomial.algebraMap_apply, AdjoinRoot.algebraMap_eq] using
      (e1.commutes r).trans (Ideal.Quotient.mk_algebraMap R _ r).symm
  have := RingHomInvPair.of_ringEquiv e1.toRingEquiv
  have := RingHomInvPair.of_ringEquiv_symm e1.toRingEquiv
  convert (e1.toRingEquiv.toSemilinearEquiv.isWeaklyRegular_congr' _).mp hflat
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun r _ ↦ (hmap_elem r).symm

end RingTheory.Sequence.IsWeaklyRegular
