/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.Order.Ring.IsPowMul
public import TauCeti.FieldTheory.Finite.Frobenius

import TauCeti.Algebra.GroupWithZero.Units.Finite
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# The solutions of `a ^ q = a` in an algebra over a residue field

Let `O` be a local ring whose residue field `κ` is finite with `q` elements, and let `A` be an
`O`-algebra in which the maximal ideal of `O` vanishes, that is, a `κ`-algebra. The `q`-th power map
of `A` is a map of `O`-algebras, the Frobenius, and its fixed points form a subalgebra.
Geometrically these are the locally constant functions with values in `κ`: if the spectrum of `A` is
connected, then the subalgebra is the image of `O`. For a given `κ`-algebra structure on `A` the
subalgebra is `TauCeti.FiniteField.frobeniusFixedSubalgebra κ A 1`; here `A` is only an
`O`-algebra, and the fixed points are an `O`-subalgebra.

If `A` is complete for a power-multiplicative ring seminorm, then approximate solutions are close to
solutions, see `IsPowMul.exists_mem_frobeniusFixedSubalgebra_apply_sub_le`.

## Main definitions

* `TauCeti.IsLocalRing.frobeniusAlgHom`: the `q`-th power map as a map of `O`-algebras.
* `TauCeti.IsLocalRing.frobeniusFixedSubalgebra`: the subalgebra of solutions of `a ^ q = a`.
* `TauCeti.IsLocalRing.frobeniusFixedSubalgebraMap`: its functoriality in `A`.

## Main results

* `TauCeti.IsLocalRing.restrictScalars_frobeniusFixedSubalgebra`: the comparison with
  `TauCeti.FiniteField.frobeniusFixedSubalgebra` over the residue field.
* `TauCeti.IsLocalRing.frobeniusFixedSubalgebra_eq_bot`: if the spectrum of `A` is connected, then
  the solutions are the images of the elements of `O`.
* `IsPowMul.apply_le_one_of_mem_frobeniusFixedSubalgebra`: a power-multiplicative function is at
  most `1` on the solutions.
-/

public noncomputable section

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {A : Type*}

local notation "q" => Nat.card (ResidueField O)

namespace TauCeti.IsLocalRing

section CommSemiring

variable [CommSemiring A] [Algebra O A]

/-- **The Frobenius `a ↦ a ^ q`** of an algebra `A` over a local ring `O`, whose residue field is
finite with `q` elements and whose maximal ideal vanishes in `A`, as a map of `O`-algebras. If the
maximal ideal is given by a generator, see `TauCeti.maximalIdeal_le_ker_algebraMap`. -/
def frobeniusAlgHom (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) : A →ₐ[O] A where
  __ := powMonoidHom q
  map_zero' := zero_pow Nat.card_pos.ne'
  map_add' a b := by simpa using add_pow_natCard_residueField_pow h a b 1
  commutes' x := by
    have hx := congrArg (TauCeti.residueFieldLift (algebraMap O A) h)
      (TauCeti.pow_natCard (residue O x))
    rw [map_pow, TauCeti.residueFieldLift_residue] at hx
    simpa using hx

@[simp]
theorem frobeniusAlgHom_apply (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) (a : A) :
    frobeniusAlgHom h a = a ^ q :=
  (rfl)

/-- The `n`-th iterate of the Frobenius is `a ↦ a ^ (q ^ n)`. -/
@[simp]
theorem frobeniusAlgHom_pow_apply (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) (n : ℕ)
    (a : A) : (frobeniusAlgHom h ^ n) a = a ^ q ^ n := by
  rw [AlgHom.coe_pow, funext (frobeniusAlgHom_apply h), pow_iterate]

/-- **The solutions of `a ^ q = a`** in an algebra `A` over a local ring `O`, whose residue field is
finite with `q` elements and whose maximal ideal vanishes in `A`, as an `O`-subalgebra: the
equalizer of the Frobenius with the identity. -/
def frobeniusFixedSubalgebra (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) :
    Subalgebra O A :=
  AlgHom.equalizer (frobeniusAlgHom h) (AlgHom.id O A)

/-- By definition, the subalgebra of solutions of `a ^ q = a` is the equalizer of the Frobenius with
the identity. -/
theorem frobeniusFixedSubalgebra_def (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) :
    frobeniusFixedSubalgebra h = AlgHom.equalizer (frobeniusAlgHom h) (AlgHom.id O A) :=
  (rfl)

variable {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)}

@[simp]
theorem mem_frobeniusFixedSubalgebra {a : A} : a ∈ frobeniusFixedSubalgebra h ↔ a ^ q = a := by
  rw [frobeniusFixedSubalgebra_def, AlgHom.mem_equalizer, frobeniusAlgHom_apply, AlgHom.id_apply]

section Map

variable {A' : Type*} [CommSemiring A'] [Algebra O A']
  {h' : maximalIdeal O ≤ RingHom.ker (algebraMap O A')}

/-- Maps of `O`-algebras preserve the solutions of `a ^ q = a`. -/
theorem map_mem_frobeniusFixedSubalgebra (g : A →ₐ[O] A') {a : A}
    (ha : a ∈ frobeniusFixedSubalgebra h) : g a ∈ frobeniusFixedSubalgebra h' := by
  rw [mem_frobeniusFixedSubalgebra] at ha ⊢
  rw [← map_pow, ha]

/-- The map between the subalgebras of solutions of `a ^ q = a` induced by a map of
`O`-algebras. -/
def frobeniusFixedSubalgebraMap (g : A →ₐ[O] A') :
    frobeniusFixedSubalgebra h →ₐ[O] frobeniusFixedSubalgebra h' :=
  (g.comp (frobeniusFixedSubalgebra h).val).codRestrict _ fun a ↦
    map_mem_frobeniusFixedSubalgebra g a.property

@[simp]
theorem coe_frobeniusFixedSubalgebraMap (g : A →ₐ[O] A') (a : frobeniusFixedSubalgebra h) :
    (frobeniusFixedSubalgebraMap (h' := h') g a : A') = g a :=
  (rfl)

/-- The identity of `A` induces the identity on the solutions of `a ^ q = a`. -/
@[simp]
theorem frobeniusFixedSubalgebraMap_id :
    frobeniusFixedSubalgebraMap (h := h) (h' := h) (AlgHom.id O A) = AlgHom.id O _ :=
  AlgHom.ext fun a ↦ Subtype.ext (by simp)

/-- The induced maps between the subalgebras of solutions of `a ^ q = a` preserve composition. The
maximal ideal of `O` vanishes in the algebra `A'` in the middle because it vanishes in `A`. -/
@[simp]
theorem frobeniusFixedSubalgebraMap_comp {A'' : Type*} [CommSemiring A''] [Algebra O A'']
    {h'' : maximalIdeal O ≤ RingHom.ker (algebraMap O A'')} (g : A →ₐ[O] A') (g' : A' →ₐ[O] A'') :
    frobeniusFixedSubalgebraMap (h := h) (h' := h'') (g'.comp g) =
      (frobeniusFixedSubalgebraMap
        (h := fun x hx ↦ by rw [RingHom.mem_ker, ← g.commutes, h hx, map_zero]) g').comp
          (frobeniusFixedSubalgebraMap g) :=
  AlgHom.ext fun a ↦ Subtype.ext (by simp)

end Map

/-- If the spectrum of `A` is connected, then the solutions of `a ^ q = a` are the images of the
elements of `O`. -/
theorem frobeniusFixedSubalgebra_eq_bot [PreconnectedSpace (PrimeSpectrum A)] :
    frobeniusFixedSubalgebra h = ⊥ := by
  refine le_bot_iff.1 fun a ha ↦ ?_
  -- As an algebra over the ring `O`, the semiring `A` is a ring.
  let : CommRing A := { Algebra.semiringToRing O with mul_comm := mul_comm }
  let := (TauCeti.residueFieldLift (algebraMap O A) h).toAlgebra
  obtain ⟨x, rfl⟩ := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap
    (K := ResidueField O) a).1 (mem_frobeniusFixedSubalgebra.1 ha)
  obtain ⟨y, rfl⟩ := residue_surjective x
  rw [RingHom.algebraMap_toAlgebra, TauCeti.residueFieldLift_residue]
  exact algebraMap_mem _ y

end CommSemiring

section CommRing

variable [CommRing A] [Algebra O A]

/-- If `A` is an algebra over the residue field `κ`, then the solutions of `a ^ q = a` are the
elements fixed by the Frobenius of `A` over `κ`. -/
theorem restrictScalars_frobeniusFixedSubalgebra [Fintype (ResidueField O)]
    [Algebra (ResidueField O) A] [IsScalarTower O (ResidueField O) A]
    (h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)) :
    (TauCeti.FiniteField.frobeniusFixedSubalgebra (ResidueField O) A 1).restrictScalars O =
      frobeniusFixedSubalgebra h := by
  ext a
  simp

end CommRing

end TauCeti.IsLocalRing

open TauCeti.IsLocalRing

/-- A power-multiplicative function is at most `1` on the solutions of `a ^ q = a`. -/
theorem IsPowMul.apply_le_one_of_mem_frobeniusFixedSubalgebra [CommSemiring A] [Algebra O A]
    {Γ : Type*} [MonoidWithZero Γ] [LinearOrder Γ] [ZeroLEOneClass Γ] [PosMulStrictMono Γ]
    {f : A → Γ} (hpow : IsPowMul f) {h : maximalIdeal O ≤ RingHom.ker (algebraMap O A)} {a : A}
    (ha : a ∈ frobeniusFixedSubalgebra h) : f a ≤ 1 :=
  hpow.apply_le_one_of_pow_eq_self Finite.one_lt_card (mem_frobeniusFixedSubalgebra.1 ha)
