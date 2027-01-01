/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Functor
public import TauCeti.RepresentationTheory.Smooth.Dual.Invariants
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Smooth biduality

For a smooth representation, the fixed-space comparison supplied by `Smooth.Dual.Invariants`
identifies the `U`-fixed
smooth functionals with the algebraic dual of `Vᵁ`, for a compact open subgroup `U` of
invertible pro-order. Applying that comparison twice turns smooth bidual evaluation on
`U`-fixed vectors into ordinary bidual evaluation on `Vᵁ`.

When one such subgroup exists, the smooth dual separates points of a smooth representation on a
module whose points are separated by linear forms
(`Representation.smoothDualEval_injective_of_injective_eval`), for instance on a projective module
(`Representation.exists_smoothDual_apply_ne_zero`). Over a field, if such subgroups form a
neighbourhood basis, evaluation into the smooth bidual is bijective exactly for admissible
representations (`Representation.smoothDualEval_bijective_iff_isAdmissible`). In the category of
smooth representations, this says that the unit of the smooth duality adjunction is an isomorphism
exactly at the admissible representations
(`TauCeti.SmoothRep.isIso_smoothDualAdjunction_unit_app_iff`).
The equivalence of representations is `Representation.smoothBidualEquiv`. For the surjectivity one
compact open subgroup of invertible pro-order suffices (`Representation.smoothDualEval_surjective`).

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

/-- `Representation.smoothBidualInvariantsEquiv_eval` as an identity of maps: on `U`-fixed vectors,
smooth bidual evaluation followed by the fixed-space bidual equivalence is algebraic bidual
evaluation. -/
theorem smoothBidualInvariantsEquiv_comp_eval :
    ⇑(ρ.smoothBidualInvariantsEquiv U hU) ∘
      ⇑(ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap =
        ⇑(Dual.eval A (invariants (ρ.comp U.toSubgroup.subtype))) :=
  funext (ρ.smoothBidualInvariantsEquiv_eval U hU)

include hU in
/-- For a smooth representation and a compact open subgroup `U` of pro-order invertible in the
coefficient ring, smooth bidual evaluation is bijective on the `U`-fixed vectors exactly when the
fixed module is reflexive. -/
theorem smoothDualEval_invariantsMap_bijective_iff :
    Function.Bijective ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
      (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)) ↔
      Module.IsReflexive A (invariants (ρ.comp U.toSubgroup.subtype)) := by
  rw [← EquivLike.comp_bijective _ (ρ.smoothBidualInvariantsEquiv U hU),
    smoothBidualInvariantsEquiv_comp_eval]
  exact ⟨fun h ↦ ⟨h⟩, fun _ ↦ bijective_dual_eval A _⟩

end Invariants

/-- If linear forms separate the points of a smooth representation, so do smooth linear forms,
provided the group has a compact open subgroup of invertible pro-order. -/
theorem smoothDualEval_injective_of_injective_eval (hV : Function.Injective (Dual.eval A V))
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀) :
    Function.Injective ρ.smoothDualEval := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  obtain ⟨U, hUc, hU, hUv⟩ := exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors ρ hU₀ hA
    (IsSmooth.mem_smoothVectors (ρ := ρ) v)
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  -- On the vectors fixed by `U`, smooth bidual evaluation is evaluation into the algebraic bidual.
  let x : invariants (ρ.comp U.toSubgroup.subtype) := ⟨v, fun u ↦ hUv u u.property⟩
  have hx : (ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
      (W := ρ.smoothDual.dual.smoothVectors.toSubmodule) x = 0 := Subtype.ext (by
    rw [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res, ZeroMemClass.coe_zero]
    exact hv)
  have h := ρ.smoothBidualInvariantsEquiv_eval U hU x
  rw [hx, map_zero] at h
  refine hV ((LinearMap.ext fun f ↦ ?_).trans (map_zero _).symm)
  simpa only [Dual.eval_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply] using
    (LinearMap.congr_fun h (f.domRestrict _)).symm

/-- The smooth dual of a smooth representation on a projective module separates points if there is a
compact open subgroup of invertible pro-order. -/
theorem smoothDualEval_injective [Module.Projective A V] {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder A U₀) :
    Function.Injective ρ.smoothDualEval :=
  ρ.smoothDualEval_injective_of_injective_eval (eval_apply_injective A) hU₀ hA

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
    exact (ρ.smoothDualEval_invariantsMap_bijective_iff U hU).1
      ⟨IntertwiningMap.invariantsMap_injective _
        (by simpa only [IntertwiningMap.coe_res] using h.1),
        IntertwiningMap.invariantsMap_surjective hU _ (by simpa using h.2)⟩
  · intro h
    have hb (U : OpenSubgroup G) (hU : IsCompact (U : Set G) ∧ TauCeti.HasUnitProOrder A U) :
        Function.Bijective ((ρ.smoothDualEval.res U.toSubgroup.subtype).invariantsMap
          (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)) :=
      have : CompactSpace U := isCompact_iff_compactSpace.mp hU.1
      (ρ.smoothDualEval_invariantsMap_bijective_iff U hU.2).2 (h U hU.1 hU.2)
    exact ⟨IntertwiningMap.injective_of_forall_invariantsMap
        (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
        (U := fun U : OpenSubgroup G ↦ U.toSubgroup) hG.hasBasis_nhds_one ρ.smoothDualEval
        fun U hU ↦ (hb U hU).1,
      IntertwiningMap.surjective_of_forall_invariantsMap
        (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
        (U := fun U : OpenSubgroup G ↦ U.toSubgroup) hG.hasBasis_nhds_one ρ.smoothDualEval
        fun U hU ↦ (hb U hU).2⟩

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
  rw [← EquivLike.comp_surjective _ (ρ.smoothBidualInvariantsEquiv U hU),
    smoothBidualInvariantsEquiv_comp_eval,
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

section Bidual

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  [IsAdmissible ρ]

/-- For an admissible representation over a field, evaluation into the smooth bidual is surjective
as soon as some compact open subgroup has invertible pro-order. -/
theorem smoothDualEval_surjective {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder k U₀) :
    Function.Surjective ρ.smoothDualEval := by
  intro φ
  -- `φ` is fixed by a compact open subgroup `K` of invertible pro-order, and evaluation maps `V^K`
  -- onto the vectors of the smooth bidual fixed by `K`.
  obtain ⟨K, hKc, hK, hφ⟩ := exists_openSubgroup_forall_apply_eq_self_of_mem_smoothVectors
    ρ.smoothDual.smoothDual hU₀ hA (IsSmooth.mem_smoothVectors φ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  obtain ⟨v, hv⟩ := (ρ.smoothDualEval_invariantsMap_surjective_iff K hK).2
    (IsAdmissible.finite_invariants (ρ := ρ) K hKc) ⟨φ, fun k ↦ hφ k k.property⟩
  exact ⟨v, by simpa using congrArg Subtype.val hv⟩

/-- **An admissible representation over a field is equivalent to its smooth bidual** by evaluation,
if the compact open subgroups of invertible pro-order form a neighbourhood basis of `1`. -/
noncomputable def smoothBidualEquiv (hG : TauCeti.HasCofinalUnitProOrder k G) :
    ρ.Equiv ρ.smoothDual.smoothDual :=
  ρ.smoothDualEval.ofBijective ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 ‹_›)

@[simp]
theorem smoothBidualEquiv_apply (hG : TauCeti.HasCofinalUnitProOrder k G) (v : V) :
    ρ.smoothBidualEquiv hG v = ρ.smoothDualEval v := by
  rw [smoothBidualEquiv, IntertwiningMap.coe_ofBijective]

end Bidual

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
  obtain ⟨U₀, hU₀, hA, -⟩ := hG.exists_le ⊤
  exact .of_injective (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
    (σ := ρ.smoothDual.smoothDual) ρ.smoothDualEval (ρ.smoothDualEval_injective hU₀ hA)

end Admissible

end Representation

namespace TauCeti.SmoothRep

open CategoryTheory Representation

universe w u v

/-- The evaluation map `V → V^∨∨` of a smooth representation over a field, as the unit of the smooth
duality adjunction, is an isomorphism exactly when `V` is admissible, provided the compact open
subgroups of invertible pro-order form a neighbourhood basis of `1`. -/
theorem isIso_smoothDualAdjunction_unit_app_iff {k : Type u} [Field k] {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] (hG : HasCofinalUnitProOrder k G)
    (V : SmoothRep.{max u w} k G) :
    IsIso ((smoothDualAdjunction.{w} k G).unit.app V) ↔ IsAdmissible V.obj.ρ := by
  refine (isIso_iff_mono_and_epi _).trans
    (((mono_iff_injective _).and (epi_iff_surjective _)).trans ?_)
  rw [smoothDualAdjunction_unit_app_hom_hom]
  exact V.obj.ρ.smoothDualEval_bijective_iff_isAdmissible hG

variable {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Over a field, an admissible representation is isomorphic to its smooth bidual by evaluation when
compact open subgroups of invertible pro-order are cofinal. -/
noncomputable def smoothBidualIso (hG : HasCofinalUnitProOrder k G) (W : SmoothRep.{max u w} k G)
    [W.obj.ρ.IsAdmissible] : W ≅ smoothDualObj.{w} (smoothDualObj.{w} W) :=
  ObjectProperty.isoMk _ (Rep.mkIso (W.obj.ρ.smoothBidualEquiv hG))

/-- The isomorphism with the smooth bidual is the unit of the smooth duality adjunction. -/
theorem smoothBidualIso_hom (hG : HasCofinalUnitProOrder k G) (W : SmoothRep.{max u w} k G)
    [W.obj.ρ.IsAdmissible] :
    (smoothBidualIso.{w} hG W).hom = (smoothDualAdjunction.{w} k G).unit.app W := by
  ext v : 4
  simp [smoothBidualIso]

@[simp]
theorem smoothBidualIso_hom_hom_hom_apply (hG : HasCofinalUnitProOrder k G)
    (W : SmoothRep.{max u w} k G) [W.obj.ρ.IsAdmissible] (v : W.obj.V) :
    (smoothBidualIso.{w} hG W).hom.hom.hom v = W.obj.ρ.smoothDualEval v := by
  rw [smoothBidualIso_hom, smoothDualAdjunction_unit_app_hom_hom]

end TauCeti.SmoothRep
