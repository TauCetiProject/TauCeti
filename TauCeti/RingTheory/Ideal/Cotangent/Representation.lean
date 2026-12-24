/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RingTheory.Ideal.Cotangent.LocalRing
public import TauCeti.RingTheory.LocalRing.Pointwise
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Dimension.FixedSubmodule
import TauCeti.RingTheory.Ideal.Cotangent.Span

/-!
# The cotangent representation of a group acting on a local ring

Let a group `G` act by ring automorphisms on a local ring `A` with maximal ideal `𝔪` and residue
field `k`. Every element of `G` induces a map of the cotangent space `𝔪 / 𝔪 ^ 2` that is semilinear
over the induced automorphism of `k` (`IsLocalRing.cotangentSpaceMap`). If `G` acts trivially on
`k`, these maps are linear and form a representation of `G` over `k`.

## Main definitions

* `IsLocalRing.cotangentRepresentation`: the representation of `G` on `𝔪 / 𝔪 ^ 2`, for an action
  that is trivial on the residue field.

## Main results

* `IsLocalRing.cotangentRepresentation_toCotangent`: `g` sends the class of `x` to that of `g • x`.
* `IsLocalRing.cotangentRepresentation_comp_subtype`: the cotangent representation of a subgroup is
  the restriction of that of the group.
* `IsLocalRing.finrank_quotient_fixedSubmodule_cotangentRepresentation`: the codimension of the
  fixed space of an element that multiplies each member of a minimal family of generators of `𝔪` by
  a scalar.
-/

public section

namespace IsLocalRing

variable {A G : Type*} [CommRing A] [IsLocalRing A] [Group G] [MulSemiringAction G A]

/-- The representation of a group `G` on the cotangent space of a local ring `A` on which `G` acts
by ring automorphisms inducing the identity on the residue field. -/
noncomputable def cotangentRepresentation
    (h : ∀ (g : G) (a : A), residue A (g • a) = residue A a) :
    Representation (ResidueField A) G (CotangentSpace A) where
  toFun g :=
    { cotangentSpaceMap (MulSemiringAction.toRingEquiv G A g : A →+* A) with
      map_smul' := fun r v ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective r
        simp [h] }
  map_one' := by
    ext v
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
    simp
  map_mul' g g' := by
    ext v
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
    simp

/-- The cotangent representation is given by the maps that the elements of the group induce on the
cotangent space. -/
theorem cotangentRepresentation_apply
    (h : ∀ (g : G) (a : A), residue A (g • a) = residue A a) (g : G) (v : CotangentSpace A) :
    cotangentRepresentation h g v =
      cotangentSpaceMap (MulSemiringAction.toRingEquiv G A g : A →+* A) v :=
  (rfl)

/-- In the cotangent representation, `g` sends the class of `x` to the class of `g • x`. -/
@[simp]
theorem cotangentRepresentation_toCotangent
    (h : ∀ (g : G) (a : A), residue A (g • a) = residue A a) (g : G) (x : maximalIdeal A) :
    cotangentRepresentation h g ((maximalIdeal A).toCotangent x) =
      (maximalIdeal A).toCotangent
        ⟨g • (x : A), (TauCeti.IsLocalRing.smul_mem_maximalIdeal_iff g).2 x.property⟩ :=
  cotangentSpaceMap_toCotangent _ x

/-- The cotangent representation of a subgroup is the restriction of the cotangent representation
of the group. -/
theorem cotangentRepresentation_comp_subtype
    (h : ∀ (g : G) (a : A), residue A (g • a) = residue A a) (H : Subgroup G) :
    (cotangentRepresentation h).comp H.subtype =
      cotangentRepresentation (G := H) fun g a ↦ h g a := by
  ext g v
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp [Subgroup.smul_def]

/-- **Diagonal actions on parameters.** Let `x` be a minimal finite family of generators of the
maximal ideal. If `g` multiplies each `x i` by some `c i`, then the fixed space of `g` in the
cotangent space has codimension the number of indices `i` for which `c i` has residue different from
`1`. -/
theorem finrank_quotient_fixedSubmodule_cotangentRepresentation
    (h : ∀ (g : G) (a : A), residue A (g • a) = residue A a) {ι : Type*} [Finite ι] {x : ι → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hcard : Nat.card ι = (maximalIdeal A).spanFinrank) {g : G} {c : ι → A}
    (hc : ∀ i, g • x i = c i * x i) :
    Module.finrank (ResidueField A)
        (CotangentSpace A ⧸ (cotangentRepresentation h g).fixedSubmodule) =
      Nat.card {i // residue A (c i) ≠ 1} := by
  have := Fintype.ofFinite ι
  have hmem (i : ι) : x i ∈ maximalIdeal A := hx ▸ Ideal.subset_span ⟨i, rfl⟩
  have hfg : (maximalIdeal A).FG := hx ▸ Submodule.fg_span (Set.finite_range x)
  let v (i : ι) : CotangentSpace A := (maximalIdeal A).toCotangent ⟨x i, hmem i⟩
  have hspan : Submodule.span (ResidueField A) (Set.range v) = ⊤ := by
    rw [← (Submodule.restrictScalars_injective A _ _).eq_iff,
      Submodule.restrictScalars_span A _ residue_surjective, Submodule.restrictScalars_top]
    exact (Ideal.span_range_toCotangent_eq_top_iff _ _ hmem).2 (hx ▸ le_sup_left)
  refine LinearMap.finrank_quotient_fixedSubmodule_of_basis
    (basisOfTopLeSpanOfCardEqFinrank v hspan.ge (by
      rw [← Nat.card_eq_fintype_card, hcard,
        spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg hfg])) fun i ↦ ?_
  have hsmul : (⟨g • x i, (TauCeti.IsLocalRing.smul_mem_maximalIdeal_iff g).2 (hmem i)⟩ :
      maximalIdeal A) = c i • ⟨x i, hmem i⟩ := Subtype.ext (hc i)
  rw [coe_basisOfTopLeSpanOfCardEqFinrank, cotangentRepresentation_toCotangent, hsmul, map_smul,
    ← ResidueField.algebraMap_eq, algebraMap_smul]

end IsLocalRing
