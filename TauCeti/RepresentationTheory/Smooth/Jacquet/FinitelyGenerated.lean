/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated

/-!
# Jacquet modules of finitely generated representations

Let `N` be a normal subgroup of a topological group `P` and `φ : M → P` a continuous homomorphism
with `P = φ(M) N`, for instance the inclusion of a Levi factor of a parabolic subgroup `P = M ⋉ N`.
If a smooth representation `V` of `P` is finitely generated, so is its Jacquet module `V_N` as a
representation of `M`, since `N` acts trivially on it.

If `P` is a subgroup of `G` with `G = P C` for a compact set `C`, a finitely generated smooth
representation of `G` is finitely generated over `P`
(`Representation.finite_asModule_comp_subtype_of_isCompact`), so its Jacquet module is finitely
generated over `M`. For a parabolic subgroup of a `p`-adic reductive group the Iwasawa
decomposition gives such a `C`. The coefficients are an arbitrary commutative ring.

## Main results

* `TauCeti.SmoothRep.finite_asModule_jacquetFunctor`: for `V` finitely generated over `P`.
* `TauCeti.SmoothRep.finite_asModule_jacquetFunctor_resFunctor`: for `V` finitely generated over
  `G = P C`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2, pp. 33–34, and Theorem 3.3.1, p. 35.
-/

public section

open CategoryTheory Representation
open scoped MonoidAlgebra Pointwise
open TauCeti.ContinuousMonoidHom (subgroupSubtype)

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {M : Type v'} [Group M] [TopologicalSpace M]

/-- **The Jacquet module of a finitely generated representation is finitely generated.** If
`P = φ(M) N` and the smooth representation `V` is finitely generated over `A[P]`, then `V_N` is
finitely generated over `A[M]`, by the classes of generators of `V`. -/
theorem finite_asModule_jacquetFunctor {P : Type v} [Group P] [TopologicalSpace P]
    [SeparatelyContinuousMul P] {N : Subgroup P} [N.Normal] {φ : M →ₜ* P}
    (hφ : (φ : M →* P).range ⊔ N = ⊤) (V : SmoothRep.{w} A P)
    [Module.Finite A[P] V.obj.ρ.asModule] :
    Module.Finite A[M] ((jacquetFunctor A N φ).obj V).obj.ρ.asModule := by
  rw [jacquetFunctor_obj_obj_ρ]
  exact finite_asModule_toCoinvariants_comp V.obj.ρ hφ

/-- **Jacquet modules preserve finite generation.** Let `P` be a subgroup of `G` with `G = P C` for
a compact set `C`, and let `P = φ(M) N`. If the smooth representation `V` of `G` is finitely
generated over `A[G]`, then the Jacquet module `V_N` is finitely generated over `A[M]`. -/
theorem finite_asModule_jacquetFunctor_resFunctor {G : Type v} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {P : Subgroup G} {C : Set G} (hC : IsCompact C)
    (hPC : (P : Set G) * C = Set.univ) {N : Subgroup P} [N.Normal] {φ : M →ₜ* P}
    (hφ : (φ : M →* P).range ⊔ N = ⊤) (V : SmoothRep.{w} A G)
    [Module.Finite A[G] V.obj.ρ.asModule] :
    Module.Finite A[M]
      ((resFunctor A (subgroupSubtype P) ⋙ jacquetFunctor A N φ).obj V).obj.ρ.asModule :=
  have : Module.Finite A[P] ((resFunctor A (subgroupSubtype P)).obj V).obj.ρ.asModule :=
    -- The restriction to `P` is by definition the same module, on which `P` acts by
    -- `V.obj.ρ.comp P.subtype`.
    V.obj.ρ.finite_asModule_comp_subtype_of_isCompact hC hPC
  finite_asModule_jacquetFunctor hφ ((resFunctor A (subgroupSubtype P)).obj V)

end TauCeti.SmoothRep
