/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Essential
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential

/-!
# The essential order for singleton strata

Division endomorphism rings identify proper and ordinary costandards. On individual
labels the two support constructions then generate the same relation.
-/

public section

open CategoryTheory Relation

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {I : Type w} [PartialOrder I]
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

variable [∀ i, Injective (E i)]

/-- Division endomorphisms of standards identify the relation on singleton
strata with the one defined using ordinary costandards. -/
theorem HasDivisionStandardEnds.stratumEssentialLE_id (hd : HasDivisionStandardEnds D)
    (hι : ∀ i, IsEssentialMono (ι i)) : stratumEssentialLE D ι id = essentialLE D E := by
  funext a b
  rw [stratumEssentialLE_def, essentialLE_def, map_id_id]
  apply congrArg (fun r ↦ ReflTransGen r a b)
  funext i j
  apply propext
  refine or_congr Iff.rfl ?_
  rw [← nontrivial_iff_exists_ne, ← nontrivial_iff_exists_ne]
  exact ((Iso.refl (D.P i)).homCongr (hd.properCostandardIsoCostandard hι j)).nontrivial_congr

end TauCeti.StratifiedAlgebras
