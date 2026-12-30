/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.Localization

/-!
# Congruence lattices of an ideal

Let `R` be a commutative ring, `I` an ideal of `R` and `a : ι → R ⧸ I` a family of residues.
The **congruence lattice** `I.congruenceLattice a` is the `R`-submodule of `Option ι → R`
consisting of the tuples `x` with

```text
x (some j) ≡ a j * x none   (mod I)   for every j : ι.
```

The coordinate `none` is the common denominator: for `ι = Fin (s - 1)` this is the module of
tuples `(x₁, …, x_s)` with `x_j ≡ a_j x_s` modulo `I`. Such lattices, for a prime `I` of the
integers of a number field and nonzero residues, are where the geometry of numbers finds small
fractions `x_j / x_s` with prescribed residues `a_j`: Minkowski's theorem gives a short nonzero
lattice tuple, and a nonzero element of `I` of norm below `N(I)` cannot exist, so every
coordinate of such a tuple is nonzero.

## Main definitions

* `Ideal.congruenceResidue I a`: the `R`-linear map `x ↦ (x (some j) - a j * x none mod I)ⱼ`
  to `ι → R ⧸ I`.
* `Ideal.congruenceLattice I a`: its kernel.
* `Ideal.congruenceLatticeQuotEquiv I a`: the quotient of `Option ι → R` by the congruence
  lattice is `ι → R ⧸ I`.

## Main results

* `Ideal.mem_congruenceLattice`: membership is the family of congruences above.
* `Ideal.cardQuot_congruenceLattice`: for finite `ι` the index of the congruence lattice is
  `#(R ⧸ I) ^ #ι`.
* `Ideal.apply_mem_of_mem_congruenceLattice_of_apply_none_mem`,
  `Ideal.apply_none_mem_of_mem_congruenceLattice_of_apply_mem`: one coordinate in `I` forces every
  coordinate into `I`, through the denominator, when the residues are units.
* `Ideal.apply_ne_zero_of_mem_congruenceLattice`: over a Dedekind domain that is finite free over
  `ℤ`, a nonzero tuple of the congruence lattice with unit residues whose coordinates all have
  norm below `N(I)` has no zero coordinate.
* `Ideal.isUnit_algebraMap_of_mem_congruenceLattice`: in the same situation every coordinate is a
  unit in the ring of `S`-integers, for every set `S` containing the primes of norm below `N(I)`.

## References

* R. P. Groenewegen, *Bounds for computing the tame kernel*, Math. Comp. **73** (2004),
  1443–1458, Lemmas 6, 9 and 12 (the congruence lattices of tuples of small fractions).
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) {ι : Type*} (a : ι → R ⧸ I)

/-- The **residue defect** of a tuple `x : Option ι → R` with respect to the residues
`a : ι → R ⧸ I`: the family `x (some j) - a j * x none` modulo `I`. Its kernel is the congruence
lattice `Ideal.congruenceLattice I a`. -/
noncomputable def congruenceResidue : (Option ι → R) →ₗ[R] ι → R ⧸ I :=
  LinearMap.pi fun j ↦
    (Quotient.mkₐ R I).toLinearMap ∘ₗ LinearMap.proj (some j) -
      a j • (Quotient.mkₐ R I).toLinearMap ∘ₗ LinearMap.proj none

@[simp]
theorem congruenceResidue_apply (x : Option ι → R) (j : ι) :
    I.congruenceResidue a x j = Quotient.mk I (x (some j)) - a j * Quotient.mk I (x none) := by
  simp [congruenceResidue]

theorem congruenceResidue_surjective : Function.Surjective (I.congruenceResidue a) := by
  intro y
  choose z hz using fun j ↦ Quotient.mk_surjective (y j)
  exact ⟨fun o ↦ o.elim 0 z, funext fun j ↦ by simp [hz]⟩

/-- The **congruence lattice** of the ideal `I` and the residues `a : ι → R ⧸ I`: the tuples
`x : Option ι → R` with `x (some j) ≡ a j * x none` modulo `I` for every `j`. -/
noncomputable def congruenceLattice : Submodule R (Option ι → R) :=
  LinearMap.ker (I.congruenceResidue a)

theorem congruenceLattice_eq_ker :
    I.congruenceLattice a = LinearMap.ker (I.congruenceResidue a) :=
  (rfl)

variable {I a}

@[simp]
theorem mem_congruenceLattice {x : Option ι → R} :
    x ∈ I.congruenceLattice a ↔
      ∀ j, Quotient.mk I (x (some j)) = a j * Quotient.mk I (x none) := by
  simp [congruenceLattice_eq_ker, funext_iff, sub_eq_zero]

/-- Membership in the congruence lattice through lifts `b j` of the residues `a j`. -/
theorem mem_congruenceLattice_iff_of_mk_eq {b : ι → R} (hb : ∀ j, Quotient.mk I (b j) = a j)
    {x : Option ι → R} :
    x ∈ I.congruenceLattice a ↔ ∀ j, x (some j) - b j * x none ∈ I := by
  simp [mem_congruenceLattice, ← hb, ← Quotient.eq]

/-- A tuple all of whose coordinates lie in `I` lies in every congruence lattice of `I`. -/
theorem mem_congruenceLattice_of_forall_mem {x : Option ι → R} (h : ∀ i, x i ∈ I) :
    x ∈ I.congruenceLattice a :=
  mem_congruenceLattice.mpr fun j ↦ by
    rw [Quotient.eq_zero_iff_mem.mpr (h _), Quotient.eq_zero_iff_mem.mpr (h _), mul_zero]

variable (I a)

/-- The quotient of `Option ι → R` by the congruence lattice is `ι → R ⧸ I`, through the residue
defect `Ideal.congruenceResidue`. -/
noncomputable def congruenceLatticeQuotEquiv :
    ((Option ι → R) ⧸ I.congruenceLattice a) ≃ₗ[R] ι → R ⧸ I :=
  (I.congruenceResidue a).quotKerEquivOfSurjective (I.congruenceResidue_surjective a)

@[simp]
theorem congruenceLatticeQuotEquiv_mk (x : Option ι → R) :
    I.congruenceLatticeQuotEquiv a (Submodule.Quotient.mk x) = I.congruenceResidue a x :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

/-- **The index of a congruence lattice.** Each of the `#ι` congruences multiplies the index by
`#(R ⧸ I)`. -/
theorem cardQuot_congruenceLattice [Finite ι] :
    Submodule.cardQuot (I.congruenceLattice a) = Submodule.cardQuot I ^ Nat.card ι := by
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply,
    Nat.card_congr (I.congruenceLatticeQuotEquiv a).toEquiv, Nat.card_fun]

variable {I a}

/-- If the denominator coordinate of a tuple of the congruence lattice lies in `I`, then so does
every coordinate. -/
theorem apply_mem_of_mem_congruenceLattice_of_apply_none_mem {x : Option ι → R}
    (hx : x ∈ I.congruenceLattice a) (h : x none ∈ I) (i : Option ι) : x i ∈ I := by
  cases i with
  | none => exact h
  | some j =>
    rw [← Quotient.eq_zero_iff_mem, mem_congruenceLattice.mp hx j,
      Quotient.eq_zero_iff_mem.mpr h, mul_zero]

/-- If the coordinate `j` of a tuple of the congruence lattice lies in `I` and the residue `a j` is
a unit, then the denominator coordinate lies in `I`. -/
theorem apply_none_mem_of_mem_congruenceLattice_of_apply_mem {x : Option ι → R}
    (hx : x ∈ I.congruenceLattice a) {j : ι} (ha : IsUnit (a j)) (h : x (some j) ∈ I) :
    x none ∈ I := by
  rw [← Quotient.eq_zero_iff_mem] at h ⊢
  rwa [mem_congruenceLattice.mp hx j, ha.mul_right_eq_zero] at h

/-- **Coordinates of short tuples of a congruence lattice are nonzero.** Let `S` be a Dedekind
domain that is finite and free over `ℤ`, such as the integers of a number field. If all the
residues are units, a nonzero tuple of the congruence lattice of `I` whose coordinates all have
norm smaller than `N(I)` in absolute value has no zero coordinate: a zero coordinate would put
every coordinate into `I`, and a nonzero element of `I` has norm divisible by `N(I)`. -/
theorem apply_ne_zero_of_mem_congruenceLattice {S : Type*} [CommRing S] [IsDedekindDomain S]
    [Module.Free ℤ S] [Module.Finite ℤ S] {I : Ideal S} {a : ι → S ⧸ I} {x : Option ι → S}
    (hx : x ∈ I.congruenceLattice a) (hx0 : x ≠ 0) (ha : ∀ j, IsUnit (a j))
    (hN : ∀ i, (Algebra.norm ℤ (x i)).natAbs < absNorm I) (i : Option ι) : x i ≠ 0 := by
  intro hi
  have hnone : x none ∈ I := by
    cases i with
    | none => exact hi ▸ I.zero_mem
    | some j =>
      exact apply_none_mem_of_mem_congruenceLattice_of_apply_mem hx (ha j) (hi ▸ I.zero_mem)
  refine hx0 (funext fun k ↦ ?_)
  have hdvd := Int.natCast_dvd.mp (absNorm_dvd_norm_of_mem
    (apply_mem_of_mem_congruenceLattice_of_apply_none_mem hx hnone k))
  rw [Pi.zero_apply, ← Algebra.norm_eq_zero_iff (R := ℤ), ← Int.natAbs_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt hdvd (hN k)

/-- **Coordinates of short tuples of a congruence lattice are `S`-units.** Let `R` be a Dedekind
domain that is finite and free over `ℤ`, such as the integers of a number field, with fraction
field `K`. If all the residues are units, each coordinate of a nonzero tuple of the congruence
lattice of `I` whose coordinates all have norm smaller than `N(I)` in absolute value is a unit in
the ring of `S`-integers, for every set `S` of primes that contains the primes of norm smaller than
`N(I)`: the coordinate is nonzero, and every prime containing it has norm at most its norm. -/
theorem isUnit_algebraMap_of_mem_congruenceLattice [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {x : Option ι → R} (hx : x ∈ I.congruenceLattice a) (hx0 : x ≠ 0) (ha : ∀ j, IsUnit (a j))
    (hN : ∀ i, (Algebra.norm ℤ (x i)).natAbs < absNorm I)
    {S : Set (IsDedekindDomain.HeightOneSpectrum R)}
    (hS : ∀ w : IsDedekindDomain.HeightOneSpectrum R, absNorm w.asIdeal < absNorm I → w ∈ S)
    (i : Option ι) : IsUnit (algebraMap R (S.integer K) (x i)) :=
  (Localization.mem_submonoid_iff_isUnit K S).1
    (Localization.mem_submonoid_of_forall_absNorm_le
      (apply_ne_zero_of_mem_congruenceLattice hx hx0 ha hN i) fun w hw ↦ hS w (hw.trans_lt (hN i)))

end Ideal
