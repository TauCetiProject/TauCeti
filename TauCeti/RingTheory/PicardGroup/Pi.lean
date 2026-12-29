/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic

/-!
# The Picard group of a finite product of rings

Let `R` be a commutative semiring and `A i`, for `i` in a finite type `ι`, a family of
`R`-algebras whose structure maps make `R → ∀ i, A i` bijective, so that `R` is the finite
product of the rings `A i`. An invertible `R`-module `M` is then the product of its base changes
`A i ⊗[R] M`, so it is free as soon as each of them is free. Hence a Picard class of `R` is
determined by its base changes to the factors: extension of scalars
`Pic R → ∀ i, Pic (A i)` is injective. In particular the Picard group of a finite product of rings
with finite Picard groups is finite; this is how the finiteness of the class groups of number
fields gives the finiteness of the Picard group of the maximal order of a finite étale
`ℚ`-algebra.

This is the finite-product form of `CommRing.Pic.prod_mapAlgebra_injective_of_bijective`.

## Main declarations

* `CommRing.Pic.pi_mapAlgebra_injective_of_bijective`: if `R → ∀ i, A i` is bijective, a Picard
  class of `R` is determined by its base changes to the `A i`.
* `CommRing.Pic.instFinitePi`: the Picard group of a finite product of rings with finite Picard
  groups is finite.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter I, Section 3 (the Picard group of a commutative ring).
-/

public section

open Module TensorProduct

namespace CommRing.Pic

variable {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι] {A : ι → Type*}
  [∀ i, CommSemiring (A i)]

/-- If `R → ∀ i, A i` is bijective for a finite family of `R`-algebras `A i`, a Picard class of
`R` is determined by its base changes to the `A i`. -/
theorem pi_mapAlgebra_injective_of_bijective [∀ i, Algebra R (A i)]
    (h : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (A i))) :
    Function.Injective (MonoidHom.pi fun i ↦ mapAlgebra R (A i)) := by
  refine (injective_iff_map_eq_one _).mpr fun M hM ↦ ?_
  have hM' (i : ι) : Nonempty (A i ⊗[R] M ≃ₗ[A i] A i) := by
    rw [← mk_eq_one_iff, ← mapAlgebra_apply]
    exact congr_fun hM i
  let e (i : ι) := (hM' i).some
  have hb : Function.Bijective fun (r : R) i ↦ r • (1 : A i) := by
    convert h using 1
    ext r i
    exact (Algebra.algebraMap_eq_smul_one r).symm
  let f : R →ₗ[R] ∀ i, A i := LinearMap.pi fun i ↦ Algebra.linearMap R (A i)
  rw [← mk_eq_self (M := M), mk_eq_one_iff]
  exact ⟨TensorProduct.equivPiOfBijective M (fun i ↦ (1 : A i)) hb ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ (e i).restrictScalars R) ≪≫ₗ
    (LinearEquiv.ofBijective f h).symm⟩

/-- The Picard group of a finite product of rings with finite Picard groups is finite: a class is
determined by its restrictions to the factors. -/
instance instFinitePi [∀ i, Finite (Pic (A i))] : Finite (Pic (∀ i, A i)) := by
  let (i : ι) : Algebra (∀ i, A i) (A i) := (Pi.evalRingHom A i).toAlgebra
  -- the structure map `∀ i, A i → ∀ i, A i` of the evaluations is the identity
  exact Finite.of_injective _ (pi_mapAlgebra_injective_of_bijective (R := ∀ i, A i) (A := A)
    ⟨fun _ _ hxy ↦ funext fun i ↦ congr_fun hxy i, fun y ↦ ⟨y, rfl⟩⟩)

end CommRing.Pic
