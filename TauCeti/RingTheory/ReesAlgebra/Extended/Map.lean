/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.Ideal.Maps

/-!
# Maps of extended Rees algebras

A ring homomorphism `f : R → S` taking an ideal `I` into an ideal `J` induces
a comparison homomorphism `R[It,t⁻¹] → S[Jt,t⁻¹]`. If `f` is surjective and
`J` is the image ideal of `I`, the comparison is surjective. In particular,
the affine deformation to the normal cone of a closed subscheme maps into the
ambient deformation space by a closed immersion.

## Source

Adapted from GromovWitten, `AlgebraicGeometry/Cones/DeformationSpecialization.lean`.
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- Apply a ring homomorphism to the coefficients of an extended Rees element. -/
noncomputable def map (f : R →+* S) (h : I ≤ J.comap f) :
    I.extendedReesAlgebra →+* J.extendedReesAlgebra :=
  ((AddMonoidAlgebra.mapRingHom ℤ f).comp I.extendedReesAlgebra.val.toRingHom).codRestrict
    J.extendedReesAlgebra fun g ↦ by
      apply Ideal.mem_extendedReesAlgebra_iff.mpr
      intro n
      rw [RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
      exact Ideal.map_mem_pow_of_le_comap f h (mem_extendedReesAlgebra_iff.mp g.property n)

/-- The extended Rees comparison is the coefficientwise Laurent polynomial map. -/
@[simp]
theorem coe_map (f : R →+* S) (h : I ≤ J.comap f) (g : I.extendedReesAlgebra) :
    (map f h g : S[T;T⁻¹]) = AddMonoidAlgebra.mapRingHom ℤ f (g : R[T;T⁻¹]) :=
  (rfl)

/-- The comparison preserves the deformation parameter. -/
@[simp]
theorem map_tInv (f : R →+* S) (h : I ≤ J.comap f) :
    map f h (tInv I) = tInv J := by
  apply Subtype.ext
  rw [coe_map, coe_tInv, coe_tInv]
  change AddMonoidAlgebra.mapRingHom ℤ f (AddMonoidAlgebra.single (-1) 1) =
    AddMonoidAlgebra.single (-1) 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

/-- An extended Rees element belongs to the kernel precisely when all of its
coefficients belong to the kernel of the underlying ring map. -/
theorem mem_ker_map_iff (f : R →+* S) (h : I ≤ J.comap f) (g : I.extendedReesAlgebra) :
    g ∈ RingHom.ker (map f h) ↔ ∀ n : ℤ, (g : R[T;T⁻¹]).coeff n ∈ RingHom.ker f := by
  rw [RingHom.mem_ker]
  change map f h g = 0 ↔ _
  rw [← Subtype.coe_inj, coe_map, ZeroMemClass.coe_zero, AddMonoidAlgebra.ext_iff]
  rw [Finsupp.ext_iff]
  simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero, zero_apply,
    RingHom.mem_ker]

/-- When `J = I.map f` and the ring map `f` is surjective, the induced map on extended
Rees algebras is surjective. -/
theorem map_surjective (f : R →+* S) (h : I ≤ J.comap f) (hf : Function.Surjective f)
    (hJ : J ≤ I.map f) : Function.Surjective (map f h) := by
  intro g
  obtain ⟨a, ha⟩ : ∃ a : ℤ → R, ∀ n,
      a n ∈ I ^ n.toNat ∧ f (a n) = (g : S[T;T⁻¹]).coeff n := by
    classical
    have hpre n : ∃ a : R, a ∈ I ^ n.toNat ∧ f a = (g : S[T;T⁻¹]).coeff n := by
      apply (Ideal.mem_map_iff_of_surjective f hf).mp
      rw [Ideal.map_pow]
      exact pow_le_pow_left hJ _ (mem_extendedReesAlgebra_iff.mp g.property n)
    choose a ha using hpre
    exact ⟨a, ha⟩
  classical
  let z (n : ℤ) : I.extendedReesAlgebra :=
    ⟨C (a n) * T n, C_mul_T_mem_extendedReesAlgebra_iff.mpr (ha n).1⟩
  refine ⟨∑ n ∈ (g : S[T;T⁻¹]).coeff.support, z n, ?_⟩
  rw [map_sum]
  conv_rhs => rw [as_sum_support g]
  apply Finset.sum_congr rfl
  intro n _
  apply Subtype.ext
  simp only [coe_map, z, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, (ha n).2]

end Ideal.extendedReesAlgebra
