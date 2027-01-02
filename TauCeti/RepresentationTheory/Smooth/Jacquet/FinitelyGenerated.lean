/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.RepresentationTheory.Jacquet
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
* `Representation.finite_asModule_jacquetRep`: the unnormalised Jacquet module of a finitely
  generated smooth representation of `GL_m(K)` is finitely generated over the diagonal torus, if the
  quotient of `GL_m(K)` by the upper triangular matrices is compact.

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
  have : Module.Finite A[P] (V.obj.ρ.toCoinvariants N).asModule :=
    finite_asModule_of_surjective (V.obj.ρ.toCoinvariantsMkQ N) (Coinvariants.mk_surjective _)
  rw [jacquetFunctor_obj_obj_ρ]
  -- `N` acts trivially on `V_N`, so each vector has a single translate by `N`.
  refine (V.obj.ρ.toCoinvariants N).finite_asModule_comp_of_finite_image (φ : M →* P)
    (C := (N : Set P)) (fun p ↦ ?_) fun x ↦ (Set.finite_singleton x).subset ?_
  · obtain ⟨_, ⟨m, rfl⟩, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.1 (hφ ▸ Subgroup.mem_top p)
    exact ⟨m, n, hn, h⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact isTrivial_apply ((V.obj.ρ.toCoinvariants N).comp N.subtype) ⟨n, hn⟩ x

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

namespace Representation

open Matrix TauCeti

/-- **The unnormalised Jacquet module of `GL_m(K)` is finitely generated over the torus.** Let `K`
be a topological ring such that the quotient of `GL_m(K)` by the upper triangular matrices is
compact, for instance a nonarchimedean local field. If a smooth representation of `GL_m(K)` is
finitely generated, so is its Jacquet module as a representation of the diagonal torus. -/
theorem finite_asModule_jacquetRep {A K m V : Type*} [CommRing A] [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module A V]
    (ρ : Representation A (GL m K) V) [IsSmooth ρ]
    [CompactSpace (GL m K ⧸ upperTriangularGroup m K)] [Module.Finite A[GL m K] ρ.asModule] :
    Module.Finite A[m → Kˣ] ρ.jacquetRep.asModule := by
  have := ρ.finite_asModule_comp_subtype_of_compactSpace_quotient (upperTriangularGroup m K)
  have := finite_asModule_of_surjective ρ.jacquetRepMkUpperTriangular fun y ↦
    (ρ.jacquetRepMk_surjective y).imp fun v hv ↦ by simpa using hv
  exact ρ.jacquetRep.finite_asModule_of_finite_asModule_comp UpperTriangularGroup.diag

end Representation
