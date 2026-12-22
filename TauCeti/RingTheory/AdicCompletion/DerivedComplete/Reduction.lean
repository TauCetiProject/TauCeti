/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.ReductionTriangle
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient

/-!
# Derived complete objects and their derived reduction

Let `f` be a nonzerodivisor of a commutative ring `A` and `M` a derived `(f)`-complete object of
`D(A)`. The cohomology of `M` is controlled by that of the derived reduction `M ⊗^L_A A/f`, with no
a priori bound on the cohomology of `M`:

* if `Hⁱ(M ⊗^L_A A/f) = 0` then `Hⁱ(M) = 0`, because `f` is then surjective on the derived
  `(f)`-complete module `Hⁱ(M)`;
* if `Hⁱ(M ⊗^L_A A/f) = 0` then `f` acts injectively on `Hⁱ⁺¹(M)`, which is therefore complete and
  separated for the `(f)`-adic topology.

Consequently, when the derived reduction is a module in degree `n`, so is `M`: it is the
`(f)`-adically complete module `Hⁿ(M)`, on which `f` acts injectively, and `Hⁿ(M)/f` is the
cohomology of the derived reduction.

Derived completeness is needed: `A[1/f]` has zero derived reduction. So is the use of the derived
reduction: for `A = ℤ` and `f = p` the module `𝔽_p` is `p`-adically complete and its ordinary
reduction is a module, but `p` acts on it by zero; its derived reduction has cohomology in degree
`-1`.

## Main results

* `TauCeti.isZero_homology_of_isZero_homology_derivedReduction`: vanishing of cohomology lifts from
  the derived reduction.
* `TauCeti.isGE_of_isGE_derivedReduction`: lower bounds on the cohomological degrees lift from the
  derived reduction.
* `TauCeti.isAdicComplete_homology_of_isGE_derivedReduction`: the lowest cohomology module is
  `(f)`-adically complete.
* `TauCeti.homologyReduction_surjective_of_isZero_homology_derivedReduction`: if
  `Hⁱ⁺¹(M ⊗^L_A A/f) = 0` then `Hⁱ(M)/f` is `Hⁱ(M ⊗^L_A A/f)`.
* `TauCeti.nonempty_iso_singleFunctor_homology_of_derivedReduction`: if the derived reduction is
  concentrated in degree `n`, so is `M`.

## References

* [Stacks Project, Section 15.93, Tag 091N](https://stacks.math.columbia.edu/tag/091N).
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, Theorem 2.9 and its
  proof, where such objects lift étale algebras.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory TauCeti.DerivedDeRham
open scoped nonZeroDivisors

universe w w' u

namespace TauCeti

variable {A : Type u} [CommRing A] {f : A} [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (A ⧸ Ideal.span {f}))]
  {M : DerivedCategory (ModuleCat.{u} A)} (hf : f ∈ A⁰)
include hf

/-- **Vanishing of cohomology lifts from the derived reduction.** For a nonzerodivisor `f` and a
derived `(f)`-complete object `M`, if `Hⁱ(M ⊗^L_A A/f) = 0` then `Hⁱ(M) = 0`. -/
theorem isZero_homology_of_isZero_homology_derivedReduction
    (hM : derivedComplete (Ideal.span {f}) M) {i : ℤ}
    (h : IsZero ((homologyFunctor (ModuleCat.{u} (A ⧸ Ideal.span {f})) i).obj
      ((derivedReduction.{w, w'} (Ideal.span {f})).obj M))) :
    IsZero ((homologyFunctor (ModuleCat.{u} A) i).obj M) := by
  have hzero : homologyReduction.{w, w'} (Ideal.span {f}) M i = 0 :=
    ((ModuleCat.restrictScalars.{u} _).map_isZero h).eq_of_tgt _ _
  have : Subsingleton ((homologyFunctor (ModuleCat.{u} A) i).obj M) :=
    Submodule.subsingleton_iff A |>.1 <| subsingleton_of_top_le_bot <|
      ((derivedComplete_iff_isDerivedComplete_homology.1 hM i).eq_bot_of_le_pointwise_smul
        (Ideal.mem_span_singleton_self f) fun x _ ↦ by
          obtain ⟨y, rfl⟩ := (homologyReduction_eq_zero_iff.{w, w'} hf x).1 (by simp [hzero])
          exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top).le
  exact ModuleCat.isZero_of_subsingleton _

/-- If the derived reduction of a derived `(f)`-complete object `M` has no cohomology in degrees
`< n`, neither has `M`. -/
theorem isGE_of_isGE_derivedReduction (hM : derivedComplete (Ideal.span {f}) M) (n : ℤ)
    [((derivedReduction.{w, w'} (Ideal.span {f})).obj M).IsGE n] : M.IsGE n :=
  (isGE_iff _ _).2 fun i hi ↦ isZero_homology_of_isZero_homology_derivedReduction.{w, w'} hf hM
    (isZero_of_isGE _ n i hi)

/-- If the derived reduction of `M` has no cohomology in degrees `< n`, then `f` acts injectively on
`Hⁿ(M)`. Here `M` need not be derived complete. -/
theorem isSMulRegular_homology_of_isGE_derivedReduction (n : ℤ)
    [((derivedReduction.{w, w'} (Ideal.span {f})).obj M).IsGE n] :
    IsSMulRegular ((homologyFunctor (ModuleCat.{u} A) n).obj M) f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  exact isSMulRegular_homology.{w, w'} hf (isZero_of_isGE _ (m + 1) m (by lia))

/-- If the derived reduction of a derived `(f)`-complete object `M` has no cohomology in degrees
`< n`, then `Hⁿ(M)` is complete and separated for the `(f)`-adic topology. -/
theorem isAdicComplete_homology_of_isGE_derivedReduction
    (hM : derivedComplete (Ideal.span {f}) M) (n : ℤ)
    [((derivedReduction.{w, w'} (Ideal.span {f})).obj M).IsGE n] :
    IsAdicComplete (Ideal.span {f}) ((homologyFunctor (ModuleCat.{u} A) n).obj M) := by
  have h := derivedComplete_iff_isDerivedComplete_homology.1 hM n
  exact (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (Submodule.fg_span_singleton f)).2
    ⟨h, h.isHausdorff_span_singleton_of_isSMulRegular
      (isSMulRegular_homology_of_isGE_derivedReduction.{w, w'} hf n)⟩

/-- For a derived `(f)`-complete object `M`, if `Hⁱ⁺¹(M ⊗^L_A A/f) = 0` then
`Hⁱ(M) ⟶ Hⁱ(M ⊗^L_A A/f)` is surjective. Its kernel is `f Hⁱ(M)`
(`TauCeti.DerivedDeRham.homologyReduction_eq_zero_iff`), so it identifies `Hⁱ(M)/f` with
`Hⁱ(M ⊗^L_A A/f)`. -/
theorem homologyReduction_surjective_of_isZero_homology_derivedReduction
    (hM : derivedComplete (Ideal.span {f}) M) {i : ℤ}
    (h : IsZero ((homologyFunctor (ModuleCat.{u} (A ⧸ Ideal.span {f})) (i + 1)).obj
      ((derivedReduction.{w, w'} (Ideal.span {f})).obj M))) :
    Function.Surjective (homologyReduction.{w, w'} (Ideal.span {f}) M i).hom := by
  have := ModuleCat.subsingleton_of_isZero
    (isZero_homology_of_isZero_homology_derivedReduction.{w, w'} hf hM h)
  exact homologyReduction_surjective hf (Function.injective_of_subsingleton _)

/-- **An object with static derived reduction is static.** If the derived reduction of a derived
`(f)`-complete object `M` is concentrated in degree `n`, then `M` is the module `Hⁿ(M)` placed in
degree `n`. By `TauCeti.isSMulRegular_homology_of_isGE_derivedReduction` and
`TauCeti.isAdicComplete_homology_of_isGE_derivedReduction` this module is `f`-regular and
`(f)`-adically complete. -/
theorem nonempty_iso_singleFunctor_homology_of_derivedReduction
    (hM : derivedComplete (Ideal.span {f}) M) (n : ℤ)
    [((derivedReduction.{w, w'} (Ideal.span {f})).obj M).IsGE n]
    [((derivedReduction.{w, w'} (Ideal.span {f})).obj M).IsLE n] :
    Nonempty (M ≅ (singleFunctor _ n).obj ((homologyFunctor (ModuleCat.{u} A) n).obj M)) := by
  have : M.IsLE n := (isLE_iff _ _).2 fun i hi ↦
    isZero_homology_of_isZero_homology_derivedReduction.{w, w'} hf hM (isZero_of_isLE _ n i hi)
  have := isGE_of_isGE_derivedReduction.{w, w'} hf hM n
  exact ⟨isoSingleFunctorHomology M n⟩

end TauCeti
