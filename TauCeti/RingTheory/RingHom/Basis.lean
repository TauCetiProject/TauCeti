/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Rank
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Ring maps with explicit coordinates

Let `φ : A →+* B` be a ring map and `L : B ≃+ (ι →₀ A)` an additive equivalence that is linear
along `φ`, that is `L (φ a * b) = a • L b`. Then `L` is the coordinate map of a basis of `B` over
`A` for the module structure `φ.toAlgebra`; this only needs commutative semirings. For commutative
rings, `φ` is then flat, even faithfully flat if `ι` is nonempty, and `RingHom.finrank φ` is the
constant function `Nat.card ι`. Since `Nat.card ι = 0` for infinite `ι`, this is the rank of `φ`
only when `ι` is finite.

The statements are about a ring map `φ` rather than an `A`-algebra `B`. Applied to an
endomorphism `φ : A →+* A`, this keeps the module structure of `φ.toAlgebra` apart from the
multiplication of `A` on itself, which instance search would otherwise prefer; the two structures
are not defeq.

A finite family `v` in `B` for which every element is uniquely `∑ i, v i * φ (a i)` is likewise a
basis of `B` over `A` along `φ`.

## Main results

* `RingHom.basisOfAddEquiv`: the basis of `B` over `A` along `φ` with coordinates `L`, with its
  coordinates and basis vectors computed by `RingHom.basisOfAddEquiv_repr_apply` and
  `RingHom.basisOfAddEquiv_apply`.
* `RingHom.basisOfBijectiveSumMul`: the basis of `B` over `A` along `φ` given by a finite family `v`
  for which `a ↦ ∑ i, v i * φ (a i)` is bijective.
* `RingHom.flat_of_addEquiv`: `φ` is flat.
* `RingHom.faithfullyFlat_of_addEquiv`: `φ` is faithfully flat if `ι` is nonempty.
* `RingHom.finrank_of_addEquiv`: `RingHom.finrank φ` is constantly `Nat.card ι`; for finite `ι`
  this says that `φ` has rank `Nat.card ι` at every prime.
-/

public section

namespace RingHom

section Semiring

variable {A B ι : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (L : B ≃+ (ι →₀ A))
  (hL : ∀ a b, L (φ a * b) = a • L b)

include hL

/-- The basis of `B` over `A` along `φ` whose coordinates are given by `L`. -/
noncomputable def basisOfAddEquiv : letI := φ.toAlgebra; Module.Basis ι A B :=
  letI := φ.toAlgebra
  .ofRepr { L with
    map_smul' a b := by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hL a b }

/-- The coordinates of `RingHom.basisOfAddEquiv` are given by `L`. -/
@[simp]
theorem basisOfAddEquiv_repr_apply (b : B) :
    letI := φ.toAlgebra; (basisOfAddEquiv φ L hL).repr b = L b := by
  simp [basisOfAddEquiv]

/-- The basis vectors of `RingHom.basisOfAddEquiv` are the preimages under `L` of the
standard basis vectors. -/
@[simp]
theorem basisOfAddEquiv_apply (i : ι) :
    letI := φ.toAlgebra; basisOfAddEquiv φ L hL i = L.symm (Finsupp.single i 1) := by
  simp [basisOfAddEquiv]

omit hL in
/-- A finite family `v` in `B` such that every element of `B` is uniquely `∑ i, v i * φ (a i)`, as
a basis of `B` over `A` along `φ`. -/
noncomputable def basisOfBijectiveSumMul [Fintype ι] (v : ι → B)
    (hv : Function.Bijective fun a : ι → A ↦ ∑ i, v i * φ (a i)) :
    letI := φ.toAlgebra; Module.Basis ι A B :=
  letI := φ.toAlgebra
  .ofEquivFun (LinearEquiv.ofBijective (Fintype.linearCombination A v) (by
    simpa only [funext (Fintype.linearCombination_apply A v), RingHom.smul_toAlgebra,
      mul_comm] using hv)).symm

omit hL in
/-- The basis vectors of `RingHom.basisOfBijectiveSumMul` are the given family. -/
@[simp]
theorem basisOfBijectiveSumMul_apply [Fintype ι] (v : ι → B)
    (hv : Function.Bijective fun a : ι → A ↦ ∑ i, v i * φ (a i)) (i : ι) :
    letI := φ.toAlgebra; basisOfBijectiveSumMul φ v hv i = v i := by
  classical
  simp [basisOfBijectiveSumMul, Fintype.linearCombination_apply_single]

end Semiring

section Ring

variable {A B ι : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (L : B ≃+ (ι →₀ A))
  (hL : ∀ a b, L (φ a * b) = a • L b)

include hL

/-- `φ` is flat when `L` gives coordinates of `B` over `A` along `φ`. -/
theorem flat_of_addEquiv : φ.Flat :=
  letI := φ.toAlgebra
  have := Module.Free.of_basis (basisOfAddEquiv φ L hL)
  Module.Flat.of_free

/-- `φ` is faithfully flat when `L` gives coordinates of `B` over `A` along `φ` for a nonempty
index type `ι`. -/
theorem faithfullyFlat_of_addEquiv [Nonempty ι] : φ.FaithfullyFlat := by
  let := φ.toAlgebra
  rw [← algebraMap_toAlgebra φ, faithfullyFlat_algebraMap_iff]
  exact .of_linearEquiv _ _ (basisOfAddEquiv φ L hL).repr

/-- `RingHom.finrank φ` is constantly `Nat.card ι` when `L` gives coordinates of `B` over `A`
along `φ`. For finite `ι` this is the rank of `φ` at every prime; for infinite `ι` both sides are
`0` by the convention of `Nat.card` and `Module.finrank`, although `B` then has infinite rank. -/
theorem finrank_of_addEquiv : φ.finrank = fun _ ↦ Nat.card ι := by
  ext x
  let := φ.toAlgebra
  have := Module.Free.of_basis (basisOfAddEquiv φ L hL)
  have : Nontrivial A := x.nontrivial
  rw [RingHom.finrank, Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_nat_card_basis (basisOfAddEquiv φ L hL), Pi.natCast_apply, Nat.cast_id]

end Ring

end RingHom
