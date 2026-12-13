/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.OpenMapping
public import TauCeti.GroupTheory.GroupAction.Transitive
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Topological orbit-stabilizer for transitive actions

For a transitive action on a Hausdorff space `X`, if the orbit map at `b` is continuous and the
quotient by the stabilizer is compact, then the orbit-stabilizer equivalence is a homeomorphism

`G ⧸ MulAction.stabilizer G b ≃ₜ X`.

Continuity descends from the orbit map `g ↦ g • b` through the quotient topology. The quotient
is compact, so its continuous bijection with the Hausdorff space `X` has continuous inverse.

The same equivalence is a homeomorphism without compactness when a σ-compact topological group acts
continuously on a Hausdorff Baire space, for instance a locally compact one: by the open mapping
theorem for group actions (`isOpenMap_smul_of_sigmaCompact`) the orbit map is open, and so is the
map it induces on the quotient. Then the orbit map `g ↦ g • b` is an open quotient map.

## Main results

* `TauCeti.continuous_quotientStabilizerEquiv` proves continuity of the algebraic
  orbit-stabilizer equivalence.
* `TauCeti.quotientStabilizerHomeomorph` is its canonical topological upgrade for compact quotient
  and Hausdorff `X`.
* `TauCeti.quotientStabilizerHomeomorph_toEquiv` identifies its underlying equivalence with the
  algebraic orbit-stabilizer equivalence.
* `TauCeti.quotientStabilizerHomeomorph_mk` and
  `TauCeti.quotientStabilizerHomeomorph_smul` record its representative and equivariance laws.
* `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is the topological upgrade for a σ-compact
  group acting continuously on a Hausdorff Baire space, with the same laws.
* `TauCeti.isOpenQuotientMap_smul_of_sigmaCompact`: the orbit map of such an action is an open
  quotient map.

## References

* Sigurdur Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press,
  1978, Chapter II, §3 (the homogeneous-space form of the open mapping theorem).
-/

public section

open MulAction

namespace TauCeti

variable (G : Type*) {X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

variable [IsPretransitive G X]

/-- The canonical orbit-stabilizer equivalence is continuous when its orbit map is continuous. -/
@[fun_prop]
theorem continuous_quotientStabilizerEquiv (b : X) (hb : Continuous fun g : G => g • b) :
    Continuous (quotientStabilizerEquiv G b) := by
  refine (continuous_ofQuotientStabilizer G b hb).congr fun q => ?_
  induction q using QuotientGroup.induction_on with
  | _ g => rw [ofQuotientStabilizer_mk, quotientStabilizerEquiv_mk]

/-- For a transitive action on a Hausdorff space, if the orbit map at a point is continuous and its
stabilizer quotient is compact, then that quotient is canonically homeomorphic to the space. -/
noncomputable def quotientStabilizerHomeomorph (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X] :
    G ⧸ (stabilizer G b) ≃ₜ X :=
  (continuous_quotientStabilizerEquiv G b hb).homeoOfEquivCompactToT2

/-- The underlying equivalence of the quotient-stabilizer homeomorphism is the algebraic
orbit-stabilizer equivalence. -/
@[simp]
theorem quotientStabilizerHomeomorph_toEquiv (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X] :
    (quotientStabilizerHomeomorph G b hb).toEquiv = quotientStabilizerEquiv G b :=
  Continuous.toEquiv_homeoOfEquivCompactToT2 (continuous_quotientStabilizerEquiv G b hb)

/-- The quotient-stabilizer homeomorphism sends the coset of `g` to `g • b`. -/
@[simp]
theorem quotientStabilizerHomeomorph_mk (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X] (g : G) :
    quotientStabilizerHomeomorph G b hb (QuotientGroup.mk g) = g • b := by
  simpa only [← Homeomorph.coe_toEquiv, quotientStabilizerHomeomorph_toEquiv] using
    quotientStabilizerEquiv_mk G b g

/-- The quotient-stabilizer homeomorphism is equivariant for the canonical left actions. -/
@[simp]
theorem quotientStabilizerHomeomorph_smul (b : X)
    (hb : Continuous fun g : G => g • b)
    [CompactSpace (G ⧸ (stabilizer G b))] [T2Space X]
    (g : G) (q : G ⧸ (stabilizer G b)) :
    quotientStabilizerHomeomorph G b hb (g • q) =
      g • quotientStabilizerHomeomorph G b hb q := by
  simpa only [← Homeomorph.coe_toEquiv, quotientStabilizerHomeomorph_toEquiv] using
    quotientStabilizerEquiv_smul G b g q

section SigmaCompact

variable [IsTopologicalGroup G] [SigmaCompactSpace G] [BaireSpace X] [T2Space X]
  [ContinuousSMul G X]

/-- **Open mapping theorem for homogeneous spaces.** For a σ-compact topological group acting
continuously and transitively on a Hausdorff Baire space `X`, for instance a locally compact one,
the quotient by the stabilizer of a point is canonically homeomorphic to `X`. -/
noncomputable def quotientStabilizerHomeomorphOfSigmaCompact (b : X) :
    G ⧸ stabilizer G b ≃ₜ X :=
  (quotientStabilizerEquiv G b).toHomeomorphOfContinuousOpen
    (continuous_quotientStabilizerEquiv G b (continuous_id.smul continuous_const))
    (QuotientGroup.isOpenQuotientMap_mk.isOpenMap_iff.2 <| by
      simpa only [Function.comp_def, quotientStabilizerEquiv_mk] using
        isOpenMap_smul_of_sigmaCompact (G := G) b)

/-- The underlying equivalence of `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is the
algebraic orbit-stabilizer equivalence. -/
@[simp]
theorem quotientStabilizerHomeomorphOfSigmaCompact_toEquiv (b : X) :
    (quotientStabilizerHomeomorphOfSigmaCompact G b).toEquiv = quotientStabilizerEquiv G b :=
  (rfl)

/-- The homeomorphism `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` sends the coset of `g`
to `g • b`. -/
@[simp]
theorem quotientStabilizerHomeomorphOfSigmaCompact_mk (b : X) (g : G) :
    quotientStabilizerHomeomorphOfSigmaCompact G b (QuotientGroup.mk g) = g • b :=
  quotientStabilizerEquiv_mk G b g

/-- The homeomorphism `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` is equivariant for the
canonical left actions. -/
@[simp]
theorem quotientStabilizerHomeomorphOfSigmaCompact_smul (b : X) (g : G)
    (q : G ⧸ stabilizer G b) :
    quotientStabilizerHomeomorphOfSigmaCompact G b (g • q) =
      g • quotientStabilizerHomeomorphOfSigmaCompact G b q :=
  quotientStabilizerEquiv_smul G b g q

/-- For a σ-compact topological group acting continuously and transitively on a Hausdorff Baire
space, the orbit map `g ↦ g • b` is an open quotient map. -/
theorem isOpenQuotientMap_smul_of_sigmaCompact (b : X) :
    IsOpenQuotientMap fun g : G => g • b :=
  ⟨fun x => exists_smul_eq G b x, continuous_id.smul continuous_const,
    isOpenMap_smul_of_sigmaCompact b⟩

end SigmaCompact

end TauCeti
