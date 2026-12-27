/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Smooth biduality

For a smooth representation, the fixed-space comparison supplied by `Smooth.Dual.Invariants`
identifies the `U`-fixed
smooth functionals with the algebraic dual of `Vᵁ`, for a compact open subgroup `U` of
invertible pro-order. Applying that comparison twice turns smooth bidual evaluation on
`U`-fixed vectors into ordinary bidual evaluation on `Vᵁ`.

When such subgroups form a neighbourhood basis, the smooth dual separates points of a
representation on a projective module. Over a field, evaluation into the smooth bidual is
bijective exactly for admissible representations.

Over a noetherian ring, and again when such subgroups form a neighbourhood basis of `1`, the smooth
dual of an admissible representation is admissible (`Representation.IsAdmissible.smoothDual`), and a
smooth representation on a projective module is admissible exactly when its smooth dual is
(`Representation.isAdmissible_smoothDual_iff`).

Over any commutative ring, when these subgroups form a neighbourhood basis, evaluation into the
smooth bidual is bijective exactly when the fixed module `Vᵁ` is reflexive for each compact open
subgroup `U` of invertible pro-order
(`Representation.smoothDualEval_bijective_iff_forall_isReflexive`). On the fixed vectors of one such
`U`, bijectivity is the reflexivity of `Vᵁ`
(`Representation.smoothDualEval_invariantsMap_bijective_iff`).

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2, Propositions 6–7.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.8–2.9.
* Mathlib's `Module.instFiniteDimensionalOfIsReflexive` supplies the converse in the algebraic
  bidual criterion used here and in `Representation.smoothDualEval_surjective_iff`.
-/

public section

open Module

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]

section Invariants

variable (U : OpenSubgroup G) [CompactSpace U] (hU : TauCeti.HasUnitProOrder A U)

/-- For a smooth representation and a compact open subgroup `U` of pro-order invertible in the
coefficient ring, the `U`-fixed smooth bidual vectors identify with the algebraic bidual of the
`U`-fixed vectors. Under this equivalence the two evaluation maps agree. -/
noncomputable def smoothBidualInvariantsEquiv :
    invariants (V := ρ.smoothDual.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.smoothDual.comp U.toSubgroup.subtype) ≃ₗ[A]
      Dual A (Dual A (invariants (ρ.comp U.toSubgroup.subtype))) :=
  smoothDualInvariantsEquiv (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual U hU ≪≫ₗ
    (ρ.smoothDualInvariantsEquiv U hU).symm.dualMap

/-- The fixed-space bidual equivalence evaluates a fixed smooth bidual vector on the smooth
extension of a fixed-space functional. -/
@[simp]
theorem smoothBidualInvariantsEquiv_apply
    (b : invariants (V := ρ.smoothDual.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.smoothDual.comp U.toSubgroup.subtype))
    (l : Dual A (invariants (ρ.comp U.toSubgroup.subtype))) :
    ρ.smoothBidualInvariantsEquiv U hU b l =
      b.val.val ((ρ.smoothDualInvariantsEquiv U hU).symm l) := by
  simp only [smoothBidualInvariantsEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    smoothDualInvariantsEquiv_apply]

/-- The inverse bidual comparison evaluates a smooth functional after averaging it over `U`
and restricting it to the fixed vectors. -/
@[simp]
theorem smoothBidualInvariantsEquiv_symm_apply
    (b : Dual A (Dual A (invariants (ρ.comp U.toSubgroup.subtype))))
    (f : ρ.dual.smoothVectors.toSubmodule) :
    letI := IsSmooth.comp (ρ := ρ.smoothDual) (φ := U.toSubgroup.subtype) continuous_subtypeVal
    ((ρ.smoothBidualInvariantsEquiv U hU).symm b).val.val f =
      b (ρ.smoothDualInvariantsEquiv U hU
        ((isProj_smoothAverage (ρ.smoothDual.comp U.toSubgroup.subtype) hU).codRestrict f)) := by
  simp only [smoothBidualInvariantsEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.dualMap_symm,
    LinearEquiv.symm_symm, smoothDualInvariantsEquiv_symm_apply, LinearEquiv.dualMap_apply]

/-- For a smooth representation and a compact open subgroup `U` of pro-order invertible in the
coefficient ring, smooth bidual evaluation on `U`-fixed vectors agrees with algebraic bidual
evaluation under the fixed-space bidual equivalence. -/
@[simp]
theorem smoothBidualInvariantsEquiv_eval (v : invariants (ρ.comp U.toSubgroup.subtype)) :
    ρ.smoothBidualInvariantsEquiv U hU
      ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap v) = Dual.eval A _ v := by
  ext l
  simp

include hU in
/-- For a smooth representation and a compact open subgroup `U` of pro-order invertible in the
coefficient ring, smooth bidual evaluation is bijective on the `U`-fixed vectors exactly when the
fixed module is reflexive. -/
theorem smoothDualEval_invariantsMap_bijective_iff :
    Function.Bijective ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
      (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)) ↔
      Module.IsReflexive A (invariants (ρ.comp U.toSubgroup.subtype)) := by
  have he : ⇑(ρ.smoothBidualInvariantsEquiv U hU) ∘
      ⇑(ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap = Dual.eval A _ :=
    funext (ρ.smoothBidualInvariantsEquiv_eval U hU)
  rw [← EquivLike.comp_bijective _ (ρ.smoothBidualInvariantsEquiv U hU), he]
  exact ⟨fun h ↦ ⟨h⟩, fun _ ↦ bijective_dual_eval A _⟩

end Invariants

/-- Smooth bidual evaluation is injective if it is injective on the fixed vectors of every compact
open subgroup of invertible pro-order, and these subgroups form a neighbourhood basis of `1`. -/
private theorem smoothDualEval_injective_of_forall (hG : TauCeti.HasCofinalUnitProOrder A G)
    (h : ∀ U : OpenSubgroup G, IsCompact (U : Set G) → TauCeti.HasUnitProOrder A U →
      Function.Injective ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
        (W := ρ.smoothDual.dual.smoothVectors.toSubmodule))) :
    Function.Injective ρ.smoothDualEval := by
  refine (injective_iff_map_eq_zero ρ.smoothDualEval.toLinearMap).2 fun v hv ↦ ?_
  obtain ⟨U, hUc, hU, hfix⟩ := hG.exists_openSubgroup_subset
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (ρ.stabilizer v).one_mem)
  let w : invariants (ρ.comp U.toSubgroup.subtype) := ⟨v, mem_invariants_comp_subtype_iff.mpr hfix⟩
  have hz : (ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
      (W := ρ.smoothDual.dual.smoothVectors.toSubmodule) w = 0 := by
    apply Subtype.ext
    simpa [w] using hv
  exact congrArg Subtype.val (h U hUc hU (hz.trans (map_zero _).symm))

/-- The smooth dual of a smooth representation on a projective module separates points if
compact open subgroups of invertible pro-order form a neighbourhood basis of the identity. -/
theorem smoothDualEval_injective [Module.Projective A V] (hG : TauCeti.HasCofinalUnitProOrder A G) :
    Function.Injective ρ.smoothDualEval := by
  refine ρ.smoothDualEval_injective_of_forall hG fun U hUc hU v w hvw ↦ ?_
  let _ : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let σ : Representation A U V := ρ.comp U.toSubgroup.subtype
  have : IsSmooth σ := IsSmooth.comp (ρ := ρ) continuous_subtypeVal
  have hp := σ.isProj_smoothAverage hU
  have : Module.Projective A σ.invariants :=
    Module.Projective.of_split σ.invariants.subtype hp.codRestrict
      (LinearMap.ext hp.codRestrict_apply_cod)
  apply eval_apply_injective A
  simp only [← ρ.smoothBidualInvariantsEquiv_eval U hU, hvw]

/-- A smooth representation over a commutative ring is isomorphic to its smooth bidual by
evaluation exactly when its fixed module under each compact open subgroup of invertible pro-order
is reflexive, provided these subgroups form a neighbourhood basis of `1`. -/
theorem smoothDualEval_bijective_iff_forall_isReflexive
    (hG : TauCeti.HasCofinalUnitProOrder A G) :
    Function.Bijective ρ.smoothDualEval ↔
      ∀ U : OpenSubgroup G, IsCompact (U : Set G) → TauCeti.HasUnitProOrder A U →
        Module.IsReflexive A (invariants (ρ.comp U.toSubgroup.subtype)) := by
  constructor
  · intro h U hUc hU
    let _ : CompactSpace U := isCompact_iff_compactSpace.mp hUc
    have : IsSmooth (ρ.comp U.toSubgroup.subtype) := IsSmooth.comp (ρ := ρ) continuous_subtypeVal
    refine (ρ.smoothDualEval_invariantsMap_bijective_iff U hU).1
      ⟨fun v w hvw ↦ Subtype.ext (h.1 ?_), IntertwiningMap.invariantsMap_surjective hU _ ?_⟩
    · simpa using congrArg Subtype.val hvw
    · simpa using h.2
  · intro h
    have hb : ∀ U : OpenSubgroup G, IsCompact (U : Set G) → TauCeti.HasUnitProOrder A U →
        Function.Bijective ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
          (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)) := fun U hUc hU ↦
      let _ : CompactSpace U := isCompact_iff_compactSpace.mp hUc
      (ρ.smoothDualEval_invariantsMap_bijective_iff U hU).2 (h U hUc hU)
    refine ⟨ρ.smoothDualEval_injective_of_forall hG fun U hUc hU ↦ (hb U hUc hU).1, fun l ↦ ?_⟩
    obtain ⟨U, hUc, hU, hfix⟩ := hG.exists_openSubgroup_subset
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual.smoothDual) l).mem_nhds (Subgroup.one_mem _))
    obtain ⟨v, hv⟩ := (hb U hUc hU).2 ⟨l, mem_invariants_comp_subtype_iff.mpr hfix⟩
    exact ⟨v.val, by simpa using congrArg Subtype.val hv⟩

section Field

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  [IsSmooth ρ]

/-- For a smooth representation over a field, smooth bidual evaluation is surjective on the fixed
vectors of a compact open subgroup of invertible pro-order exactly when that fixed space is
finite-dimensional. See also `Representation.smoothDualEval_surjective_iff` for the
common-open-kernel case. -/
theorem smoothDualEval_invariantsMap_surjective_iff (U : OpenSubgroup G) [CompactSpace U]
    (hU : TauCeti.HasUnitProOrder k U) :
    Function.Surjective ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
      (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)) ↔
      FiniteDimensional k (invariants (ρ.comp U.toSubgroup.subtype)) := by
  let W := invariants (ρ.comp U.toSubgroup.subtype)
  have he : ⇑(ρ.smoothBidualInvariantsEquiv U hU) ∘
      ⇑(ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap = Dual.eval k W :=
    funext (ρ.smoothBidualInvariantsEquiv_eval U hU)
  rw [← EquivLike.comp_surjective _ (ρ.smoothBidualInvariantsEquiv U hU), he,
    TauCeti.Module.Dual.surjective_eval_iff_finiteDimensional]

/-- A smooth representation over a field is isomorphic to its smooth bidual by evaluation
exactly when it is admissible, provided the compact open subgroups of invertible pro-order
form a neighbourhood basis. -/
theorem smoothDualEval_bijective_iff_isAdmissible (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Function.Bijective ρ.smoothDualEval ↔ IsAdmissible ρ := by
  rw [ρ.smoothDualEval_bijective_iff_forall_isReflexive hG]
  constructor
  · intro h
    apply IsAdmissible.of_hasBasis (U := fun U : OpenSubgroup G ↦ U.toSubgroup) hG.hasBasis_nhds_one
    rintro U ⟨hUc, hU⟩
    have := h U hUc hU
    infer_instance
  · intro h U hUc _
    have := h.finite_invariants U hUc
    infer_instance

end Field

section Admissible

variable [IsNoetherianRing A] {ρ}

omit [IsSmooth ρ] in
/-- **The smooth dual of an admissible representation is admissible**, over a noetherian ring and if
the compact open subgroups of invertible pro-order form a neighbourhood basis of `1`: for such a
subgroup `U`, `(V^∨)^U` is the dual of the finitely generated module `V^U`. -/
theorem IsAdmissible.smoothDual [IsAdmissible ρ] (hG : TauCeti.HasCofinalUnitProOrder A G) :
    IsAdmissible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual := by
  apply IsAdmissible.of_hasBasis (U := fun U : OpenSubgroup G ↦ U.toSubgroup) hG.hasBasis_nhds_one
  rintro U ⟨hUc, hU⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  have := IsAdmissible.finite_invariants (ρ := ρ) U hUc
  exact Module.Finite.equiv (ρ.smoothDualInvariantsEquiv U hU).symm

/-- A smooth representation on a projective module over a noetherian ring is admissible exactly when
its smooth dual is, if the compact open subgroups of invertible pro-order form a neighbourhood
basis of `1`. -/
theorem isAdmissible_smoothDual_iff [Module.Projective A V]
    (hG : TauCeti.HasCofinalUnitProOrder A G) :
    IsAdmissible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔ IsAdmissible ρ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ .smoothDual hG⟩
  have := IsAdmissible.smoothDual (V := ρ.dual.smoothVectors.toSubmodule) (ρ := ρ.smoothDual) hG
  exact .of_injective (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
    (σ := ρ.smoothDual.smoothDual) ρ.smoothDualEval (ρ.smoothDualEval_injective hG)

end Admissible

end Representation
