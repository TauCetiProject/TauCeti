/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.Galois.Basic

/-!
# The product of the differences of the unequal roots

For a monic polynomial `P` over an integrally closed domain `R`, take the product of `x - y` over
all ordered pairs `(x, y)` of roots of `P` with `x ≠ y`, counted with multiplicity. This product is
a nonzero element of `R`, also when `P` has repeated roots and its discriminant vanishes.

## Main results

* `Multiset.map_prod_map_prod_map_sub_filter_ne`: an injective ring homomorphism commutes with the
  product of the differences of the unequal elements of a multiset.
* `Polynomial.Splits.map_prod_map_sub_filter_ne_aroots`: an algebra map between extensions sends
  the product over the unequal roots to the product over the unequal roots.
* `Polynomial.Monic.exists_ne_zero_algebraMap_eq_prod_map_sub_filter_ne`: the product over the
  unequal roots of a monic polynomial is the image of a nonzero element of the base ring.
-/

public section

open Polynomial

namespace Multiset

/-- An injective ring homomorphism commutes with the product of the differences `x - y` over the
ordered pairs of positions of `s` with distinct values. -/
theorem map_prod_map_prod_map_sub_filter_ne {A B : Type*} [CommRing A] [CommRing B]
    [DecidableEq A] [DecidableEq B] (φ : A →+* B) (hφ : Function.Injective φ) (s : Multiset A) :
    φ (s.map fun x ↦ ((s.filter (x ≠ ·)).map fun y ↦ x - y).prod).prod =
      ((s.map φ).map fun x ↦ (((s.map φ).filter (x ≠ ·)).map fun y ↦ x - y).prod).prod := by
  simp only [map_multiset_prod, map_map, Function.comp_def, filter_map, hφ.ne_iff, map_sub]

end Multiset

namespace Polynomial.Splits

/-- An algebra map between two extension fields, where `P` splits over the first one, sends the
product over the unequal roots in the first field to that in the second one. -/
theorem map_prod_map_sub_filter_ne_aroots {R E F : Type*} [CommRing R] [Field E] [Field F]
    [Algebra R E] [Algebra R F] [DecidableEq E] [DecidableEq F] {P : R[X]}
    (hs : (P.map (algebraMap R E)).Splits) (ψ : E →ₐ[R] F) :
    ψ ((P.aroots E).map fun x ↦ (((P.aroots E).filter (x ≠ ·)).map fun y ↦ x - y).prod).prod =
      ((P.aroots F).map fun x ↦ (((P.aroots F).filter (x ≠ ·)).map fun y ↦ x - y).prod).prod := by
  have hroots : (P.aroots E).map ψ = P.aroots F := by
    have hP : P.map (algebraMap R F) = (P.map (algebraMap R E)).map (ψ : E →+* F) := by
      rw [Polynomial.map_map, ψ.comp_algebraMap]
    rw [aroots_def, aroots_def, hP]
    exact (hs.roots_map (ψ : E →+* F)).symm
  rw [← hroots]
  exact Multiset.map_prod_map_prod_map_sub_filter_ne (ψ : E →+* F) ψ.toRingHom.injective _

end Polynomial.Splits

namespace Polynomial.Monic

/-- Let `R` be an integrally closed domain with perfect fraction field `K`, and let `P` be a monic
polynomial over `R` that splits over a field extension `L` of `K`. The product of `x - y` over the
ordered pairs of roots of `P` in `L` with `x ≠ y`, counted with multiplicity, is the image of a
nonzero element of `R`. -/
theorem exists_ne_zero_algebraMap_eq_prod_map_sub_filter_ne {R K L : Type*} [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] [Field K] [PerfectField K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [DecidableEq L] {P : R[X]} (hP : P.Monic) (hs : (P.map (algebraMap R L)).Splits) :
    ∃ z : R, z ≠ 0 ∧ algebraMap R L z =
      ((P.aroots L).map fun x ↦ (((P.aroots L).filter (x ≠ ·)).map fun y ↦ x - y).prod).prod := by
  classical
  let E := (P.map (algebraMap R K)).SplittingField
  have hE : (P.map (algebraMap R E)).Splits := by
    rw [IsScalarTower.algebraMap_eq R K E, ← Polynomial.map_map]
    exact SplittingField.splits _
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).2 <| by
    rw [IsScalarTower.algebraMap_eq R K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective R K)
  have : IsGalois K E := ⟨⟩
  set d := ((P.aroots E).map fun x ↦ (((P.aroots E).filter (x ≠ ·)).map fun y ↦ x - y).prod).prod
    with hd
  obtain ⟨k, hk⟩ : d ∈ Set.range (algebraMap K E) :=
    (IsGalois.mem_range_algebraMap_iff_fixed d).2 fun σ ↦
      hE.map_prod_map_sub_filter_ne_aroots (σ.toAlgHom.restrictScalars R)
  have hroot : ∀ x ∈ P.aroots E, IsIntegral R x := fun x hx ↦ ⟨P, hP, (mem_aroots.1 hx).2⟩
  have hint : IsIntegral R d := by
    refine IsIntegral.multiset_prod fun a ha ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    refine IsIntegral.multiset_prod fun b hb ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
    exact (hroot x hx).sub (hroot y (Multiset.mem_of_mem_filter hy))
  have hd0 : d ≠ 0 := by
    simp [hd, Multiset.prod_eq_zero_iff, sub_eq_zero]
  rw [← hk, isIntegral_algebraMap_iff] at hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hzd : algebraMap R E z = d := by
    rw [IsScalarTower.algebraMap_apply R K E, hz, hk]
  let ψ : E →ₐ[K] L := IsSplittingField.lift E (P.map (algebraMap R K)) <| by
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  refine ⟨z, fun h ↦ hd0 (by rw [← hzd, h, map_zero]), ?_⟩
  rw [← hE.map_prod_map_sub_filter_ne_aroots (ψ.restrictScalars R), ← hd, ← hzd, AlgHom.commutes]

end Polynomial.Monic
