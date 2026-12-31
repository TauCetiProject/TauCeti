/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Prestandard.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Recognition

/-!
# Recognizing standards from triangular projective presentations

Suppose the labelled covering projectives surject onto modules `V i` supported on labels
at most `i`, with kernels filtered by `V j` for `i < j`. Then these kernels are precisely
the trace kernels. Consequently the presentations exhibit a prestandard stratification.
For a partial order, division endomorphism rings of the candidates give quasiheredity.

This is the module-theoretic recognition step for projective Verma flags in category O.
It does not require finite length or a duality. The comparison with the trace quotient
uses lower support of the image and the kernel flag at the given label, together
with presentations at strictly higher labels.

## References

* E. Cline, B. Parshall and L. Scott, *Finite dimensional algebras and highest weight
  categories*, Example 3.3(c) and Theorem 3.6.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} {V : I → ModuleCat.{v} R}

section

variable [Preorder I] (D : LabelledCovers.{u, v} R I) (q : ∀ i, D.P i ⟶ V i)

/-- Lower support of the image and a triangular kernel flag at `i` identify the trace kernel.
Only the maps at strictly higher labels need to be epimorphisms. -/
theorem ker_eq_standardKernel_of_triangular (i : I)
    (hs : D.supportedOn (Set.Iic i) (ModuleCat.of R (LinearMap.range (q i).hom)))
    (hk : ExactStructure.filteredBy V (Set.Ioi i) (ModuleCat.of R (LinearMap.ker (q i).hom)))
    (hq : ∀ j ∈ Set.Ioi i, Epi (q j)) :
    LinearMap.ker (q i).hom = standardKernel D.P i := by
  rw [← LinearMap.ker_rangeRestrict (q i).hom] at hk ⊢
  exact ker_eq_standardKernel_of_hasFiniteFlag D.P i (ModuleCat.ofHom (q i).hom.rangeRestrict)
    ((D.supportedOn_iff _ _).mp hs) (s := Set.Ioi i)
    (fun _ hj ↦ not_le_of_gt hj) (fun _ _ ↦ inferInstance) hk (fun j hj ↦ ⟨q j, hq j hj⟩)

/-- If the target at `i` is lower-supported, a flag of the kernel by higher candidates
identifies the standard kernel. Only the higher presentations need to be epimorphisms. -/
theorem ker_eq_standardKernel_of_supportedOn_of_filteredBy (i : I)
    (hs : D.supportedOn (Set.Iic i) (V i))
    (hk : ExactStructure.filteredBy V (Set.Ioi i) (ModuleCat.of R (LinearMap.ker (q i).hom)))
    (hq : ∀ j ∈ Set.Ioi i, Epi (q j)) :
    LinearMap.ker (q i).hom = standardKernel D.P i :=
  ker_eq_standardKernel_of_triangular D q i
    ((D.supportedOn _).prop_of_mono (ModuleCat.ofHom (LinearMap.range (q i).hom).subtype) hs)
    hk hq

variable [∀ i, Epi (q i)]

/-- Triangular presentations of lower-supported candidates give a prestandard
stratification, hence a standard stratification when the order is partial. -/
theorem isPrestandardlyStratified_of_hasFiniteFlag_ker
    (hs : ∀ i, D.supportedOn (Set.Iic i) (V i))
    (hk : ∀ i, (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObjOn V (Set.Ioi i))
      (ModuleCat.of R (LinearMap.ker (q i).hom))) :
    IsPrestandardlyStratified D := by
  have he (i : I) := ker_eq_standardKernel_of_supportedOn_of_filteredBy D q i
    (hs i) (hk i) (fun _ _ ↦ inferInstance)
  rw [isPrestandardlyStratified_def]
  intro i
  have hV : standardObjects D.P (Set.Ioi i) = ObjectProperty.ofObjOn V (Set.Ioi i) :=
    ObjectProperty.ofObjOn_congr fun j _ ↦ ⟨standardQuotientIsoOfKerEq D.P j (q j) (he j)⟩
  rw [hV, ← he i]
  exact hk i

end

/-- With a partial order and division endomorphism rings, triangular presentations
recognize a quasihereditary structure. Nonvanishing follows from the simple heads. -/
theorem isQuasihereditary_of_hasFiniteFlag_ker [PartialOrder I]
    (D : LabelledCovers.{u, v} R I) (q : ∀ i, D.P i ⟶ V i) [∀ i, Epi (q i)]
    (hs : ∀ i, D.supportedOn (Set.Iic i) (V i))
    (hk : ∀ i, (ExactStructure.abelian _).hasFiniteFlag (ObjectProperty.ofObjOn V (Set.Ioi i))
      (ModuleCat.of R (LinearMap.ker (q i).hom)))
    (hEnd : ∀ i, ∀ f : V i ⟶ V i, f ≠ 0 → IsIso f) :
    IsQuasihereditary D := by
  rw [isQuasihereditary_def, hasDivisionStandardEnds_def]
  refine ⟨isPrestandardlyStratified_of_hasFiniteFlag_ker D q hs hk, fun i ↦
    ⟨fun hz ↦ (isZero_standardQuotient_iff D i).mp hz le_rfl, ?_⟩⟩
  intro f hf
  let e := standardQuotientIsoOfKerEq D.P i (q i)
    (ker_eq_standardKernel_of_supportedOn_of_filteredBy D q i (hs i) (hk i)
      (fun _ _ ↦ inferInstance))
  have h := hEnd i (e.inv ≫ f ≫ e.hom)
    (fun hz ↦ hf ((comp_eq_zero_iff_of_mono e.hom).mp ((comp_eq_zero_iff_of_epi e.inv).mp hz)))
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h)

end TauCeti.StratifiedAlgebras
