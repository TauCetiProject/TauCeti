/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Fine
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Comparison
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.EdgeComparison
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients

/-!
# Fine sheaves have no higher Čech cohomology

Let `F` be a fine sheaf on a topological space `X`, valued in a category with products and homology,
such as an abelian category with products, and let `U` be any open cover of `X`. The augmented Čech
complex `0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F) ⟶ ⋯` is exact
(`TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine`). No separation or compactness assumption on `X`
and no finiteness assumption on `U` is made, and products need not be exact in the coefficient
category. This is the counterpart for a single cover of the vanishing of sheaf cohomology
(`TopCat.Sheaf.IsFine.subsingleton_H_of_pos`).

A sheaf partition of unity `η i : F ⟶ F` subordinate to `U` makes `F` a retract of the product of
its restrictions to the members of `U` (`TopCat.Sheaf.IsPartitionOfUnity.retractPiRestrict`), and
such retracts are acyclic for `U`
(`TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_retract_pi`). In terms of cochains this is the
contraction `(h c)_{i₀ ⋯ iₙ} = ∑ₖ η k (c_{k i₀ ⋯ iₙ})`. The sheaf of smooth functions is an example
(`TauCeti.smoothSheafModule.quasiIso_cechAugmentation`).

The space, the index type of the cover and the sections may live in different universes, as long as
the products of sections over the cover exist.

If the coefficient category is abelian and its products indexed by `Fin (n + 1) → ι` are exact,
where `ι` indexes `U`, for instance for modules over a ring, then a resolution by fine sheaves which
is exact over the finite intersections of the members of `U` computes the Čech cohomology of the
resolved sheaf for `U` (`TauCeti.CategoryTheory.homologyIsoHomologyCechComplex`). The edge of this
comparison which uses fineness is the map from the global sections to the `p = 0` column of the Čech
bicomplex (`TopCat.Sheaf.quasiIso_totalCoaugmentation_cechAugmentation₀_of_isFine`).

## Main results

* `TopCat.Sheaf.IsPartitionOfUnity.quasiIso_cechAugmentation`,
  `TopCat.Sheaf.IsPartitionOfUnity.quasiIso_cechAugmentation_moduleCat`: a sheaf with a partition
  of unity subordinate to a family of opens is acyclic for it; for a sheaf of modules, a partition
  of unity of the underlying sheaf of abelian groups suffices.
* `TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine`: a fine sheaf is acyclic for every open cover.
* `TopCat.Sheaf.quasiIso_cechAugmentation_of_isFine_moduleCat`: the same for a sheaf of modules
  whose underlying sheaf of abelian groups is fine.
* `TopCat.Sheaf.quasiIso_totalCoaugmentation_cechAugmentation₀_of_isFine`: for a complex of fine
  sheaves, the edge map from its global sections to the total complex of its Čech bicomplex is a
  quasi-isomorphism.

## References

* R. Godement, *Topologie algébrique et théorie des faisceaux*, Hermann, 1958, §3.7.
* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer, 1982, Proposition 8.5 (the contraction for the sheaves of differential forms).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

universe w x v u

namespace TopCat.Sheaf

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [CategoryWithHomology C]
  [HasProducts.{w} C] {X : TopCat.{x}} {ι : Type w}

/-- **A partition of unity subordinate to `U` makes a sheaf acyclic for `U`.** Let `F` be a sheaf on
any topological space, valued for instance in an abelian category with products, with a partition of
unity subordinate to a family `U` of opens. Then the augmented Čech complex
`0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F) ⟶ ⋯` is exact. -/
theorem IsPartitionOfUnity.quasiIso_cechAugmentation {F : X.Sheaf C}
    {U : ι → Opens X} {η : ι → (F ⟶ F)} (hη : F.IsPartitionOfUnity U η) :
    QuasiIso (cechAugmentation U isTerminalTop F.presheaf) :=
  quasiIso_cechAugmentation_of_retract_pi U isTerminalTop _ hη.retractPiRestrict

/-- **Fine sheaves are acyclic for every open cover.** For a fine sheaf `F` on any topological
space, valued for instance in an abelian category with products, and any open cover `U`, the
augmented Čech complex `0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F) ⟶ ⋯` is exact. -/
theorem quasiIso_cechAugmentation_of_isFine (F : X.Sheaf C) [F.IsFine]
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    QuasiIso (cechAugmentation U isTerminalTop F.presheaf) :=
  let ⟨_, hη⟩ := exists_isPartitionOfUnity_of_isFine F U hU
  hη.quasiIso_cechAugmentation

end Preadditive

/-- **The global sections of a complex of fine sheaves compute the cohomology of its Čech
bicomplex.** Let `K` be a presheaf of cochain complexes on any topological space whose terms `Kᵠ`
are fine sheaves, valued in an abelian category with products. For every open cover `U`, restriction
to the members of `U` is a quasi-isomorphism from `K(X)` to the total complex of the Čech
bicomplex. -/
theorem quasiIso_totalCoaugmentation_cechAugmentation₀_of_isFine {C : Type u} [Category.{v} C]
    [Abelian C] [HasProducts.{w} C] {X : TopCat.{x}} {ι : Type w}
    (K : (Opens X)ᵒᵖ ⥤ CochainComplex C ℕ)
    (hK : ∀ q, TopCat.Presheaf.IsSheaf (K ⋙ HomologicalComplex.eval C (ComplexShape.up ℕ) q))
    [∀ q, IsFine (⟨_, hK q⟩ : X.Sheaf C)] (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    QuasiIso (HomologicalComplex₂.totalCoaugmentation ((cechComplexFunctor U).obj K)
      (cechAugmentation₀ U isTerminalTop K) (cechAugmentation₀_comp_d U isTerminalTop K)) :=
  quasiIso_totalCoaugmentation_cechAugmentation₀ U K isTerminalTop fun q ↦
    quasiIso_cechAugmentation_of_isFine ⟨_, hK q⟩ U hU

section ModuleCat

variable {X : TopCat.{x}} {ι : Type w} [UnivLE.{w, v}] {R : Type*} [Ring R]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

-- Mathlib states this as a lemma: products of modules over a type in `Type u` exist in `Type v`
attribute [local instance] ModuleCat.hasLimitsOfSize

/-- **A partition of unity subordinate to `U` makes a sheaf of modules acyclic for `U`.** The
partition of unity is one of the underlying sheaf of abelian groups, so it need not be linear. -/
theorem IsPartitionOfUnity.quasiIso_cechAugmentation_moduleCat {F : X.Sheaf (ModuleCat.{v} R)}
    {U : ι → Opens X}
    {η : ι → ((CategoryTheory.sheafCompose _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F ⟶
      (CategoryTheory.sheafCompose _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F)}
    (hη : IsPartitionOfUnity _ U η) :
    QuasiIso (cechAugmentation U isTerminalTop F.presheaf) :=
  (quasiIso_cechAugmentation_comp_iff U (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
    isTerminalTop F.presheaf).1 hη.quasiIso_cechAugmentation

/-- **Fine sheaves of modules are acyclic for every open cover.** Only the underlying sheaf of
abelian groups has to be fine, so the partitions of unity need not be linear. -/
theorem quasiIso_cechAugmentation_of_isFine_moduleCat (F : X.Sheaf (ModuleCat.{v} R))
    [IsFine ((sheafCompose _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F)]
    (U : ι → Opens X) (hU : ⨆ i, U i = ⊤) :
    QuasiIso (cechAugmentation U isTerminalTop F.presheaf) :=
  let ⟨_, hη⟩ := exists_isPartitionOfUnity_of_isFine
    ((sheafCompose _ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F) U hU
  hη.quasiIso_cechAugmentation_moduleCat

end ModuleCat

end TopCat.Sheaf
