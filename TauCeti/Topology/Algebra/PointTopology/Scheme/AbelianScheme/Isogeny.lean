/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme.AbelianVariety

/-!
# Kernels of étale isogenies on geometric points

Let `f : A ⟶ B` be an étale isogeny of abelian schemes over `Spec K` for a field `K`, and let `Ω` be
a separably closed extension of `K`. The kernel of `A(Ω) → B(Ω)`, on the points
`TauCeti.SchemePointTopology.Points` that carry the point topology, has `deg f` elements. This is
`AbelianVariety.IsIsogeny.natCard_ker_eq_deg` transported along `AbelianScheme.pointsEquiv`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.IsIsogeny.natCard_ker_mapMonoidHom_eq_deg`: the kernel of
  an étale isogeny on geometric points has `deg f` elements.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

universe u

variable {K : Type u} [Field K] {A B : AbelianScheme (Spec (.of K))}

/-- **The kernel of an étale isogeny on geometric points** has as many elements as the degree. In
characteristic zero every isogeny is étale (`AbelianVariety.IsIsogeny.etale_of_charZero`). -/
theorem IsIsogeny.natCard_ker_mapMonoidHom_eq_deg (Ω : Type u) [Field Ω] [Algebra K Ω]
    [IsSepClosed Ω] {f : A ⟶ B} (hf : IsIsogeny f)
    [Etale (AbelianVariety.Hom.toSchemeHom (toAbelianVarietyHom f))] :
    Nat.card (mapMonoidHom (R := Ω) (toOverHom f)).ker =
      AbelianVariety.deg (toAbelianVarietyHom f) := by
  rw [← ((isIsogeny_toAbelianVarietyHom_iff f).2 hf).natCard_ker_eq_deg Ω]
  refine (Nat.card_congr (Equiv.subtypeEquiv
    (Additive.ofMul.trans ((A.pointsEquiv Ω).toEquiv.trans Additive.toMul)) fun P ↦ ?_)).symm
  -- The identification of the points is natural in `f`, so it matches the two kernels.
  have key : AbelianVariety.Points.mapHom Ω (toAbelianVarietyHom f) (.ofMul P) = 0 ↔
      (mapMonoidHom (R := Ω) (toOverHom f)).toAdditive (A.pointsEquiv Ω (.ofMul P)) = 0 := by
    rw [← pointsEquiv_mapHom, EmbeddingLike.map_eq_zero_iff (f := B.pointsEquiv Ω)]
  rw [← toMul_eq_one, AbelianVariety.Points.toMul_mapHom, toMul_ofMul,
    MonoidHom.toAdditive_apply_apply, ofMul_eq_zero] at key
  simpa only [MonoidHom.mem_ker, IsMonHom.monoidHom_apply, Equiv.trans_apply,
    AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv] using key

end TauCeti.AlgebraicGeometry.AbelianScheme
