/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Extension
import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
import TauCeti.Algebra.Homology.ModuleCat.Extend
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The Euler characteristic of the derived cohomology of the tame group

Let `W` be the tame group, or an extension of the tame group by a finite group `P` whose order is
invertible in the commutative ring `k`. Let `A` be a representation of `W` on a finite flat
`k`-module. Then `RΓ(W, A)` has Tor amplitude in `[0, 2]`. This file proves that its Euler
characteristic is zero at every point of `Spec k`: for each field `K` over `k`,

`dim H⁰(RΓ(W, A) ⊗^L K) + dim H²(RΓ(W, A) ⊗^L K) = dim H¹(RΓ(W, A) ⊗^L K)`.

The proof computes `RΓ(W, A)` by the tame complex `A → A × A → A`, or that of `A^P`. The alternating
sum of the ranks of its terms is zero.

## Main results

* `TauCeti.TameCohomology.finrank_H0_add_finrank_H2_baseChange_derivedCochains`: the statement for
  the tame group.
* `TauCeti.TameCohomology.finrank_H0_add_finrank_H2_baseChange_derivedCochains_of_quotient`: the
  statement for an extension of the tame group.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
-/

public section

universe u v w w'

open CategoryTheory DerivedCategory ComplexShape Module TauCeti.GraphOfGroups
  TauCeti.groupCohomology
open scoped TensorProduct

namespace TauCeti.TameCohomology

section Complex

variable {k : Type u} {Γ : Type v} [CommRing k] [Monoid Γ] {q : ℕ} {F τ : Γ}
  (h : F * τ = τ ^ q * F) (A : Rep.{u} k Γ) (K : Type u) [Field K] [Algebra k K]

/-- The Euler characteristic of the scalar extension to a field of the tame complex of a finite
module is zero. -/
theorem finrank_H0_add_finrank_H2_complexBaseChange_extend_tameComplex [Module.Finite k A] :
    finrank K (((complexBaseChange (algebraMap k K)).obj
        ((tameComplex h A).extend embeddingUpNat)).homology 0) +
      finrank K (((complexBaseChange (algebraMap k K)).obj
        ((tameComplex h A).extend embeddingUpNat)).homology 2) =
      finrank K (((complexBaseChange (algebraMap k K)).obj
        ((tameComplex h A).extend embeddingUpNat)).homology 1) := by
  set T : CochainComplex (ModuleCat.{u} k) ℤ := (tameComplex h A).extend embeddingUpNat
  have : T.IsStrictlyLE 2 :=
    CochainComplex.isStrictlyLE_extend_embeddingUpNat fun _ ↦ isZero_tameComplex_X h A
  have hX (n : ℕ) : finrank K (K ⊗[k] T.X n) = finrank K (K ⊗[k] (tameComplex h A).X n) :=
    (((tameComplex h A).extendXIso embeddingUpNat rfl).toLinearEquiv.baseChange k K _ _).finrank_eq
  -- The terms of the tame complex in degrees `0`, `1`, `2` are `A`, `A × A`, `A` by definition.
  have hX₀ : finrank K (K ⊗[k] T.X 0) = finrank K (K ⊗[k] A) := hX 0
  have hX₂ : finrank K (K ⊗[k] T.X 2) = finrank K (K ⊗[k] A) := hX 2
  have hX₁ : finrank K (K ⊗[k] T.X 1) = finrank K (K ⊗[k] A) + finrank K (K ⊗[k] A) := by
    rw [← finrank_prod, ← (TensorProduct.prodRight k K K A A).finrank_eq]
    exact hX 1
  have hsum := T.sum_finrank_homology_extendScalars_eq_sum_finrank
    (fun i ↦ HomologicalComplex.finite_extend_X _ _ i) 0 2 K
  generalize (complexBaseChange (algebraMap k K)).obj T = L at hsum ⊢
  rw [show Finset.Icc (0 : ℤ) 2 = {0, 1, 2} by ext i; simp; lia] at hsum
  simp [hX₀, hX₁, hX₂, Int.negOnePow_even 2 even_two] at hsum
  lia

end Complex

section Group

variable {k W : Type u} [CommRing k] [Group W] {q : ℕ} (A : Rep.{u} k W)
  (K : Type u) [Field K] [Algebra k K]
  [HasDerivedCategory.{w} (ModuleCat.{u} k)] [HasDerivedCategory.{w'} (ModuleCat.{u} K)]

/-- **The Euler characteristic of the derived cohomology of the tame group is zero** after derived
scalar extension to any field `K` over `k`, for a representation on a finite flat module. -/
theorem finrank_H0_add_finrank_H2_baseChange_derivedCochains
    [Module.Finite k A] [Module.Flat k A]
    (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W) :
    finrank K ((homologyFunctor (ModuleCat.{u} K) 0).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) +
      finrank K ((homologyFunctor (ModuleCat.{u} K) 2).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) =
      finrank K ((homologyFunctor (ModuleCat.{u} K) 1).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) := by
  let T : CochainComplex (ModuleCat.{u} k) ℤ :=
    (tameComplex (of_true_mul_of_false e) A).extend embeddingUpNat
  have : T.IsStrictlyLE 2 :=
    CochainComplex.isStrictlyLE_extend_embeddingUpNat fun _ ↦ isZero_tameComplex_X _ A
  have : T.IsKFlat :=
    CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat T 2 fun i ↦
      HomologicalComplex.flat_extend_X _ _ i
  let i := (derivedExtendScalars (algebraMap k K)).mapIso
      (tameComplexIsoDerivedCochains e A).symm ≪≫
    derivedExtendScalarsKFlatIso (algebraMap k K) T
  have hi (n : ℤ) :
      finrank K ((homologyFunctor (ModuleCat.{u} K) n).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) =
      finrank K (((complexBaseChange (algebraMap k K)).obj T).homology n) :=
    ((homologyFunctor (ModuleCat.{u} K) n).mapIso i ≪≫
      (homologyFunctorFactors (ModuleCat.{u} K) n).app _).toLinearEquiv.finrank_eq
  rw [hi 0, hi 1, hi 2]
  exact finrank_H0_add_finrank_H2_complexBaseChange_extend_tameComplex _ A K

/-- **The Euler characteristic of the derived cohomology of an extension of the tame group is zero**
after derived scalar extension to any field `K` over `k`, for a representation on a finite
flat module, if the order of the kernel `P` is invertible in `k`. -/
theorem finrank_H0_add_finrank_H2_baseChange_derivedCochains_of_quotient
    [Module.Finite k A] [Module.Flat k A] {P : Subgroup W} [P.Normal]
    (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* W ⧸ P)
    (hP : IsUnit (Nat.card P : k)) :
    finrank K ((homologyFunctor (ModuleCat.{u} K) 0).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) +
      finrank K ((homologyFunctor (ModuleCat.{u} K) 2).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) =
      finrank K ((homologyFunctor (ModuleCat.{u} K) 1).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) := by
  have := Representation.finite_invariants_of_isUnit hP (A.ρ.comp P.subtype)
  have := Representation.flat_invariants_of_isUnit hP (A.ρ.comp P.subtype)
  -- Inflation identifies the dimensions for `A` with those for the representation `A^P` of `W ⧸ P`.
  have hi (n : ℤ) :
      finrank K ((homologyFunctor (ModuleCat.{u} K) n).obj
        ((derivedExtendScalars (algebraMap k K)).obj
          ((derivedCochainsFunctor k (W ⧸ P)).obj (A.quotientToInvariants P)))) =
      finrank K ((homologyFunctor (ModuleCat.{u} K) n).obj
        ((derivedExtendScalars (algebraMap k K)).obj ((derivedCochainsFunctor k W).obj A))) :=
    ((homologyFunctor (ModuleCat.{u} K) n).mapIso ((derivedExtendScalars (algebraMap k K)).mapIso
      ((derivedInflationIso hP).app A))).toLinearEquiv.finrank_eq
  rw [← hi 0, ← hi 1, ← hi 2]
  exact finrank_H0_add_finrank_H2_baseChange_derivedCochains (A.quotientToInvariants P) K e

end Group

end TauCeti.TameCohomology
