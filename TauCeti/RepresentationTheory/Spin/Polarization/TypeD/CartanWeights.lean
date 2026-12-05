/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.SpinWeight
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.Representation
public import TauCeti.RepresentationTheory.Spin.Polarization.TypeD.RootGenerators

/-!
# Concrete type-D Cartan weights on spinors

The split orthogonal model and the Clifford polarization use different coordinates for the same
Cartan subalgebra.  This file records their common weight calculation: a simple-coroot bivector,
and hence the numbered matrix Cartan generator, acts on an exterior-basis spinor by the
corresponding integral type-D spin weight.  The arbitrary-field calculation factors the rational
specialization in `TypeD/KostantLattice.lean` and supplies the concrete Cartan-action bridge
needed when transporting highest-weight data between the orthogonal Lie algebra and the abstract
type-D root datum.

## Main declarations

* `SpinPolarizationData.spinAction_typeDQuadraticEquiv_cartanGenerator_basis`: the concrete
  numbered Cartan generator acts on each exterior-basis vector by its type-D spin weight.
* `SpinPolarizationData.typeDSpinLieRep_apply_cartan_exteriorBasis`: every element of the
  diagonal Cartan acts through the corresponding sign-vector weight functional.
* `SpinPolarizationData.spinAction_typeDSimpleCorootBivector_basis`: the corresponding reusable
  simple-coroot calculation over any commutative ring.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Plate IV.
* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Section 20.2.
-/

public section

namespace TauCeti.SpinPolarizationData

universe u v

section CommRing

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {n : ℕ} (b : Module.Basis (Fin n) K P.W)

private theorem spinAction_ι_mul_ι_basis (i : Fin n) (s : Finset (Fin n)) :
    spinAction Q P
        (CliffordAlgebra.ι Q (b i : V) * CliffordAlgebra.ι Q (P.dualVector b i : V))
        (b.ExteriorAlgebra s) =
      if i ∈ s then b.ExteriorAlgebra s else 0 := by
  rw [map_mul, mul_apply_eq_comp, spinAction_ι_wedge, spinAction_ι_contract,
    ← P.wedge_apply, ← P.contract_apply, P.wedge_contract_dualVector_basis]

/-- A Bourbaki-numbered type-`D` simple-coroot bivector acts on an exterior-basis spinor by the
corresponding Bourbaki-numbered integral spin weight. -/
theorem spinAction_typeDBourbakiCorootBivector_basis
    (hn : 2 ≤ n) (i : Fin n) (s : Finset (Fin n)) :
    spinAction Q P (P.typeDBourbakiCorootBivector b hn i) (b.ExteriorAlgebra s) =
      algebraMap ℤ K (DynkinType.typeDBourbakiSpinWeight s i) • b.ExteriorAlgebra s := by
  rw [P.typeDBourbakiCorootBivector_def b]
  by_cases hnext : (i : ℕ) + 1 < n
  · rw [dite_eq_left hnext, map_sub, LinearMap.sub_apply,
      spinAction_ι_mul_ι_basis P b i s,
      spinAction_ι_mul_ι_basis P b ⟨(i : ℕ) + 1, hnext⟩ s]
    have hwt : algebraMap ℤ K (DynkinType.typeDBourbakiSpinWeight s i) =
        algebraMap ℤ K (if i ∈ s then 1 else 0) -
          algebraMap ℤ K (if (⟨(i : ℕ) + 1, hnext⟩ : Fin n) ∈ s then 1 else 0) := by
      rw [DynkinType.typeDBourbakiSpinWeight_apply, dite_eq_left hnext, map_sub]
    rw [hwt]
    by_cases hi : i ∈ s <;>
      by_cases hj : (⟨(i : ℕ) + 1, hnext⟩ : Fin n) ∈ s <;>
        simp [hi, hj]
  · rw [dite_eq_right hnext, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply,
      map_one, spinAction_ι_mul_ι_basis P b ⟨n - 2, by omega⟩ s,
      spinAction_ι_mul_ι_basis P b ⟨n - 1, by omega⟩ s]
    have hi : i = (⟨n - 1, by omega⟩ : Fin n) := by
      apply Fin.ext
      dsimp only
      omega
    have hprev :
        (⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ : Fin n) =
          (⟨n - 2, by omega⟩ : Fin n) := by
      apply Fin.ext
      dsimp only
      omega
    have hwt : algebraMap ℤ K (DynkinType.typeDBourbakiSpinWeight s i) =
        algebraMap ℤ K (if (⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ : Fin n) ∈ s then 1 else 0) +
          algebraMap ℤ K (if i ∈ s then 1 else 0) - 1 := by
      rw [DynkinType.typeDBourbakiSpinWeight_apply, dite_eq_right hnext, map_sub, map_add, map_one]
    rw [hwt, hprev]
    by_cases hlast : (⟨n - 1, by omega⟩ : Fin n) ∈ s <;>
      by_cases hpell : (⟨n - 2, by omega⟩ : Fin n) ∈ s <;>
        simp [hlast, hpell, hi]

/-- A type-`D` simple-coroot bivector acts on an exterior-basis spinor by the corresponding
integral spin weight in the simply connected root datum. -/
theorem spinAction_typeDSimpleCorootBivector_basis
    (hn : 2 ≤ n) (i : Fin n) (s : Finset (Fin n)) :
    spinAction Q P (P.typeDSimpleCorootBivector b hn i) (b.ExteriorAlgebra s) =
      algebraMap ℤ K (DynkinType.typeDSpinWeight s i) • b.ExteriorAlgebra s := by
  rw [typeDSimpleCorootBivector_eq, DynkinType.typeDSpinWeight_eq]
  exact P.spinAction_typeDBourbakiCorootBivector_basis b hn i.rev s

end CommRing

section Field

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {n : ℕ} (b : Module.Basis (Fin n) K P.W) [Invertible (2 : K)]

/-- The numbered type-`D` Cartan generator acts on an exterior-basis spinor by the corresponding
integral spin weight in the simply connected root datum. -/
theorem spinAction_typeDQuadraticEquiv_cartanGenerator_basis
    (hn : 4 ≤ n) (hline : P.line = ⊥) (i : Fin n) (s : Finset (Fin n)) :
    spinAction Q P
        (P.typeDQuadraticEquiv b hline (TypeDStd.cartanGenerator n hn i))
        (b.ExteriorAlgebra s) =
      algebraMap ℤ K (DynkinType.typeDSpinWeight s i) • b.ExteriorAlgebra s := by
  rw [P.typeDQuadraticEquiv_cartanGenerator b hn hline i]
  exact P.spinAction_typeDSimpleCorootBivector_basis b (by omega) i s

end Field

section LinearOrder

universe w

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)
  [Invertible (2 : K)]

/-- Every element of the diagonal Cartan acts on an exterior-basis spinor through the
corresponding sign-vector weight functional. -/
theorem typeDSpinLieRep_apply_cartan_exteriorBasis
    (hline : P.line = ⊥) (A : typeDDiagonalCartan K ι) (s : Finset ι) :
    P.typeDSpinLieRep b hline
        (A : LieAlgebra.Orthogonal.typeD ι K) (b.ExteriorAlgebra s) =
      typeDWeightEquiv (spinWeight K s) A • b.ExteriorAlgebra s := by
  let _ : Module.Finite K V := Module.Finite.of_basis (P.typeDBasis b hline)
  let lhs : typeDDiagonalCartan K ι →ₗ[K] ExteriorAlgebra K P.W :=
    { toFun := fun A => P.typeDSpinLieRep b hline
          (A : LieAlgebra.Orthogonal.typeD ι K) (b.ExteriorAlgebra s)
      map_add' := by simp
      map_smul' := by simp }
  let rhs := (typeDWeightEquiv (K := K) (spinWeight K s)).smulRight
    (b.ExteriorAlgebra s)
  have h : lhs = rhs :=
    (typeDDiagonalCartanBasis (K := K) (ι := ι)).ext fun i => by
      simp only [lhs, LinearMap.coe_mk, AddHom.coe_mk]
      rw [P.typeDSpinLieRep_apply, P.spinAction_typeDQuadraticEquiv_basis]
      simp [rhs, Pi.single_apply]
  exact LinearMap.congr_fun h A

end LinearOrder

end TauCeti.SpinPolarizationData
