/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Level
public import TauCeti.RepresentationTheory.Smooth.Center.Level
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Splitting

/-!
# The central idempotents of an irreducible compact representation

Let `𝕜` be a star-ordered field, for instance `ℚ`, `ℝ` or `ℂ`, let `G` be a topological group whose
compact open subgroups form a neighbourhood basis of `1`, and let `σ` be an irreducible compact
representation of `G`. Every smooth representation is the direct sum of its `σ`-isotypic component
and the reject of `σ`, and the projections onto the first summand commute with all intertwining maps
(`Representation.IntertwiningMap.map_isotypicProjection`). They therefore form an idempotent of the
smooth centre, `TauCeti.SmoothCenter.isotypicIdempotent σ`.

Let `K` be a compact open subgroup. The component of this idempotent at `K` is an idempotent
`E_{σ,K}` of the centre of the Hecke algebra `H(G, K; 𝕜)`,
`TauCeti.HeckeAlgebraLevel.isotypicIdempotent σ hG K`. For every smooth representation `ρ` on a
space `V`, it acts on the space `V^K` of `K`-fixed vectors as the projection onto the `σ`-isotypic
component. So it acts as the identity on `W^K`, where `W` is the space of `σ`, and as zero on `V^K`
for every irreducible smooth `ρ` that is not equivalent to `σ`. It is nonzero exactly when
`W^K ≠ 0`.

The construction uses the splitting of smooth representations. It needs neither a Haar measure nor
the formal degree of `σ`.

## Main definitions

* `TauCeti.SmoothCenter.isotypicIdempotent`: the idempotent of the smooth centre given by `σ`.
* `TauCeti.HeckeAlgebraLevel.isotypicIdempotent`: the central idempotent of `H(G, K; 𝕜)` given by
  `σ`.

## Main results

* `TauCeti.HeckeAlgebraLevel.isIdempotentElem_isotypicIdempotent`,
  `TauCeti.HeckeAlgebraLevel.isotypicIdempotent_mem_center`: it is idempotent and central.
* `TauCeti.HeckeAlgebraLevel.coe_rightAction_isotypicIdempotent`: its action on `K`-fixed vectors.
* `TauCeti.HeckeAlgebraLevel.isotypicIdempotent_eq_zero_iff`: it is zero exactly when `σ` has no
  nonzero `K`-fixed vector.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5, pp. 22–26.
-/

public section
noncomputable section

open CategoryTheory Representation Representation.HasCompactMatrixCoefficients

universe w u v

namespace TauCeti

variable {𝕜 : Type u} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {W : Type*} [AddCommGroup W] [Module 𝕜 W] (σ : Representation 𝕜 G W)
  [HasCompactMatrixCoefficients σ] [σ.IsIrreducible] (hG : HasCofinalUnitProOrder 𝕜 G)

namespace SmoothCenter

/-- **The idempotent of the smooth centre of an irreducible compact representation** `σ`: it acts on
every smooth representation as the projection onto the `σ`-isotypic component along the reject of
`σ`. -/
def isotypicIdempotent : SmoothCenter.{w} 𝕜 G :=
  .of
    { app V := ObjectProperty.homMk (Rep.ofHom (isotypicProjection V.obj.ρ σ hG))
      naturality V V' f := by
        ext v
        exact (f.hom.hom.map_isotypicProjection hG v).symm }

/-- `isotypicIdempotent σ` acts as the projection onto the `σ`-isotypic component. -/
@[simp]
theorem isotypicIdempotent_app_hom_hom (V : SmoothRep.{w} 𝕜 G) :
    ((isotypicIdempotent σ hG).app V).hom.hom = isotypicProjection V.obj.ρ σ hG :=
  (rfl)

/-- `isotypicIdempotent σ` is idempotent. -/
theorem isIdempotentElem_isotypicIdempotent :
    IsIdempotentElem (isotypicIdempotent.{w} σ hG) := by
  ext V v
  rw [CatCenter.mul_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
    isotypicIdempotent_app_hom_hom]
  exact (isotypicProjection_apply_eq_self_iff hG).2 (isotypicProjection_apply_mem hG v)

end SmoothCenter

namespace HeckeAlgebraLevel

variable (K : OpenSubgroup G) [FiniteStabilizerOrbits G (G ⧸ (K : Subgroup G))]

/-- **The central idempotent of `H(G, K; 𝕜)` of an irreducible compact representation** `σ`: the
element acting on `𝕜[G ⧸ K]` as the projection onto the `σ`-isotypic component. -/
def isotypicIdempotent : HeckeAlgebraLevel G (K : Subgroup G) 𝕜 :=
  (PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ (K : Subgroup G)) 𝕜).symm
    (isotypicProjection (ofMulAction 𝕜 G (G ⧸ (K : Subgroup G))) σ hG)

/-- `isotypicIdempotent σ` acts on `𝕜[G ⧸ K]` as the projection onto the `σ`-isotypic component. -/
@[simp]
theorem toIntertwiningMap_isotypicIdempotent :
    PermutationHecke.toIntertwiningMap G (G ⧸ (K : Subgroup G)) 𝕜 (isotypicIdempotent σ hG K) =
      isotypicProjection (ofMulAction 𝕜 G (G ⧸ (K : Subgroup G))) σ hG := by
  rw [← PermutationHecke.toIntertwiningMapAlgEquiv_apply, isotypicIdempotent,
    AlgEquiv.apply_symm_apply]

/-- `isotypicIdempotent σ` is the component at `K` of the idempotent of the smooth centre given by
`σ`. -/
theorem toIntertwiningMap_isotypicIdempotent_eq_levelCenter :
    PermutationHecke.toIntertwiningMap G (G ⧸ (K : Subgroup G)) 𝕜 (isotypicIdempotent σ hG K) =
      SmoothCenter.levelCenter K (SmoothCenter.isotypicIdempotent.{max u v} σ hG) := by
  rw [toIntertwiningMap_isotypicIdempotent, SmoothCenter.coe_levelCenter,
    SmoothCenter.isotypicIdempotent_app_hom_hom]

/-- `isotypicIdempotent σ` is idempotent. -/
theorem isIdempotentElem_isotypicIdempotent : IsIdempotentElem (isotypicIdempotent σ hG K) :=
  (isIdempotentElem_isotypicProjection hG).map
    (PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ (K : Subgroup G)) 𝕜).symm

/-- **`isotypicIdempotent σ` is central** in the Hecke algebra of level `K`. -/
theorem isotypicIdempotent_mem_center :
    isotypicIdempotent σ hG K ∈ Subalgebra.center 𝕜 (HeckeAlgebraLevel G (K : Subgroup G) 𝕜) := by
  refine Subalgebra.mem_center_iff.2 fun h ↦
    (PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ (K : Subgroup G)) 𝕜).injective ?_
  rw [map_mul, map_mul]
  refine IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  simpa using IntertwiningMap.map_isotypicProjection (σ := σ) hG
    (PermutationHecke.toIntertwiningMap G (G ⧸ (K : Subgroup G)) 𝕜 h) x

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V} [IsSmooth ρ]

/-- **The action of the central idempotent on `K`-fixed vectors**: `isotypicIdempotent σ` acts on
the vectors fixed by `K` of a smooth representation as the projection onto the `σ`-isotypic
component. -/
@[simp]
theorem coe_rightAction_isotypicIdempotent
    (v : invariants (ρ.comp (K : Subgroup G).subtype)) :
    (rightAction ρ (.op (isotypicIdempotent σ hG K)) v : V) = isotypicProjection ρ σ hG v := by
  rw [coe_rightAction_apply_eq, toIntertwiningMap_isotypicIdempotent,
    IntertwiningMap.map_isotypicProjection, ofMulActionQuotientMapEquiv_symm_apply_single]
  simp

variable {σ} in
/-- The central idempotent of `σ` acts as the identity on the vectors fixed by `K` of every
representation equivalent to `σ`, in particular of `σ`. -/
theorem rightAction_isotypicIdempotent_of_equiv (e : ρ.Equiv σ) :
    rightAction ρ (.op (isotypicIdempotent σ hG K)) = 1 :=
  LinearMap.ext fun v ↦ Subtype.ext <| by simp [isotypicProjection_eq_one_of_equiv hG e]

/-- The central idempotent of `σ` acts as zero on the vectors fixed by `K` of every irreducible
smooth representation that is not equivalent to `σ`. -/
theorem rightAction_isotypicIdempotent_of_isEmpty_equiv [ρ.IsIrreducible] [IsEmpty (ρ.Equiv σ)] :
    rightAction ρ (.op (isotypicIdempotent σ hG K)) = 0 :=
  LinearMap.ext fun v ↦ Subtype.ext <| by simp [isotypicProjection_eq_zero_of_isEmpty_equiv hG]

/-- The central idempotent of `σ` is zero exactly when `σ` has no nonzero vector fixed by `K`. -/
theorem isotypicIdempotent_eq_zero_iff :
    isotypicIdempotent σ hG K = 0 ↔ invariants (σ.comp (K : Subgroup G).subtype) = ⊥ := by
  rw [isotypicIdempotent, EmbeddingLike.map_eq_zero_iff, isotypicProjection_eq_zero_iff,
    ← Submodule.subsingleton_iff_eq_bot,
    ← (σ.ofMulActionQuotientMapEquiv (K : Subgroup G)).toEquiv.subsingleton_congr]
  exact ⟨fun h ↦ ⟨fun f g ↦ (h f).trans (h g).symm⟩, fun h f ↦ Subsingleton.elim f 0⟩

end HeckeAlgebraLevel

end TauCeti
