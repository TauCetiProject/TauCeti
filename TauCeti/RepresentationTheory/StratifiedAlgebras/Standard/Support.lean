/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.Algebra.Module.Trace.Orthogonal
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Basic

/-!
# Standard quotients and simple support

The standard quotient is the largest quotient of the covering projective supported on the
lower set of its label. For a general map out of this projective the support test applies
to the image.

## References

* V. Dlab and C. M. Ringel,
  [The module theoretical approach to quasi-hereditary algebras](https://www.math.uni-bielefeld.de/~ringel/opus/good-d-r.pdf),
  §1 and Lemmas 1.1 and 1.2(a). We work over any ring with labelled covers and any relation.
  The Hom test below also gives the converse of Lemma 1.2(a) on the lower support category.
-/

public section

open CategoryTheory

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  [LE I] (i : I)

/-- The standard quotient is supported on the lower set of its label. -/
@[simp↓]
theorem supportedOn_standardQuotient :
    D.supportedOn {j | j ≤ i} (standardQuotient D.P i) :=
  Module.rightOrthogonal_traceQuotient (fun j : {j // ¬j ≤ i} ↦ D.P j) (D.P i)

/-- Every simple composition factor of a finite-length standard has label at most the
label of the standard. In particular a nonzero diagonal multiplicity forces `i ≤ i`. -/
theorem le_of_jordanHolderMultiplicity_standardQuotient_ne_zero
    [IsNoetherian R (standardQuotient D.P i)] [IsArtinian R (standardQuotient D.P i)]
    {j : I} (h : jordanHolderMultiplicity R (standardQuotient D.P i) (D.L j) ≠ 0) :
    j ≤ i :=
  (D.supportedOn_iff_jordanHolderMultiplicity _ _).1 (supportedOn_standardQuotient D i) j h

/-- An epimorphism presents a quotient supported at labels at most `i` if and only if
it kills the standard kernel. Here `j ≰ i` also excludes labels incomparable with `i`. -/
theorem standardKernel_le_ker_iff_supportedOn {N : ModuleCat.{v} R} (g : D.P i ⟶ N) [Epi g] :
    standardKernel D.P i ≤ LinearMap.ker g.hom ↔ D.supportedOn {j | j ≤ i} N :=
  Module.traceFamily_le_ker_iff_rightOrthogonal (fun j : {j // ¬j ≤ i} ↦ D.P j) g

/-- For an arbitrary map out of a covering projective the support condition concerns its image. -/
theorem standardKernel_le_ker_iff_supportedOn_range {N : ModuleCat.{v} R} (g : D.P i ⟶ N) :
    standardKernel D.P i ≤ LinearMap.ker g.hom ↔
      D.supportedOn {j | j ≤ i} (ModuleCat.of R (LinearMap.range g.hom)) :=
  Module.traceFamily_le_ker_iff_rightOrthogonal_range (fun j : {j // ¬j ≤ i} ↦ D.P j) g

/-- A map out of the covering projective factors uniquely through the standard quotient
exactly when its image is supported on the lower set. The codomain need not be supported. -/
theorem existsUnique_standardQuotientπ_comp_eq_iff_supportedOn_range {N : ModuleCat.{v} R}
    (g : D.P i ⟶ N) :
    (∃! f : standardQuotient D.P i ⟶ N, standardQuotientπ D.P i ≫ f = g) ↔
      D.supportedOn {j | j ≤ i} (ModuleCat.of R (LinearMap.range g.hom)) := by
  rw [← standardKernel_le_ker_iff_supportedOn_range, standardKernel_def,
    Module.traceFamily_le_ker_iff_existsUnique_traceQuotientπ_comp_eq
      (fun j : {j // ¬j ≤ i} ↦ D.P j), traceQuotientπ_eq_standardQuotientπ]

/-- **Composition-factor characterization of the largest allowed quotient.** A finite-length
quotient of the covering projective factors through the standard projection exactly when
every composition factor has label at most `i`. -/
theorem standardKernel_le_ker_iff_jordanHolderMultiplicity {N : ModuleCat.{v} R}
    [IsNoetherian R N] [IsArtinian R N] (g : D.P i ⟶ N) [Epi g] :
    standardKernel D.P i ≤ LinearMap.ker g.hom ↔
      ∀ j, jordanHolderMultiplicity R N (D.L j) ≠ 0 → j ≤ i := by
  exact (standardKernel_le_ker_iff_supportedOn D i g).trans
    (D.supportedOn_iff_jordanHolderMultiplicity _ N)

/-- On the lower support category, a finite-length module contains the simple at `i` as
a composition factor precisely when it receives a nonzero map from the standard at `i`. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_standardQuotient_hom {M : ModuleCat.{v} R}
    [IsNoetherian R M] [IsArtinian R M] (hM : D.supportedOn {j | j ≤ i} M) :
    jordanHolderMultiplicity R M (D.L i) ≠ 0 ↔ ∃ f : standardQuotient D.P i ⟶ M, f ≠ 0 := by
  rw [(D.cover i).jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
  let e := (standardQuotientHomEquiv D.P i M
    ((D.supportedOn_iff _ _).1 hM)).trans ModuleCat.homAddEquiv
  exact e.symm.toEquiv.exists_congr fun _ ↦ e.symm.map_ne_zero_iff.symm

end TauCeti.StratifiedAlgebras
