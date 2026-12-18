/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.ProjectiveIdeal.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.ProjectiveIdeal.Induction

import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.ProjectiveIdeal.Artin

/-!
# Projective projection formulas

For a field `k`, a finite group `G`, and a subgroup `H ≤ G`, this module proves the
semilinearity of subgroup restriction on `K₀(proj k[G])` and the two Frobenius projection
formulas for subgroup induction on `K₀(proj k[G])`:
`projIndK0 k H (resK0 k H.subtype x • w) = x • projIndK0 k H w` and
`projIndK0 k H (y • projResK0 k H u) = indK0 k H y • u`. Each identity is proved by applying
the injectivity of the Cartan homomorphism (`TauCeti.cartanMap_groupAlgebra_injective`) and
reducing to the corresponding identity on `G₀`.

This file is ported from PaperLib, file
`PaperLib/RepresentationTheory/GrothendieckGroup/FrobeniusReciprocity.lean` of
`google-deepmind/formal-papers` at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`,
released under the Apache 2.0 license (its projection-formula section only).

## Main declarations

- `Subgroup.projResK0_smul`, `Subgroup.projIndK0_resK0_smul`, `Subgroup.projIndK0_smul_resK0`
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

section ProjectiveProjectionFormulas

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Subgroup restriction on `K₀(proj k[G])` is semilinear over `resK0 k H.subtype`. -/
@[simp, grind =]
theorem _root_.Subgroup.projResK0_smul (H : Subgroup G)
    (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projResK0 k H (x • u) = resK0 k H.subtype x • projResK0 k H u := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := H)
  rw [cartanMap_projResK0, cartanMap_smul, resK0_mul, cartanMap_smul, cartanMap_projResK0]

/-- **First projective projection formula**: `Ind_H^G (Res_H^G(x) • w) = x • Ind_H^G(w)`. -/
@[simp, grind =]
theorem _root_.Subgroup.projIndK0_resK0_smul (H : Subgroup G)
    (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (w : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H])) :
    projIndK0 k H (resK0 k H.subtype x • w) = x • projIndK0 k H w := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projIndK0, cartanMap_smul, mul_comm (resK0 k H.subtype x), indK0_mul_resK0,
    mul_comm, cartanMap_smul, cartanMap_projIndK0]

/-- **Second projective projection formula**: `Ind_H^G (y • Res_H^G(u)) = Ind_H^G(y) • u`. -/
@[simp, grind =]
theorem _root_.Subgroup.projIndK0_smul_resK0 (H : Subgroup G)
    (y : ExactK0.{u} (finiteModulesExactStructure k[H]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projIndK0 k H (y • projResK0 k H u) = indK0 k H y • u := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projIndK0, cartanMap_smul, cartanMap_projResK0, indK0_mul_resK0, cartanMap_smul]

end ProjectiveProjectionFormulas

end TauCeti
