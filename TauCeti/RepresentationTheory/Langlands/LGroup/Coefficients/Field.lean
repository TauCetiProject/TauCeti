/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Basic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.IntermediateField
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Basic
public import TauCeti.Topology.Algebra.Group.CompactlyGenerated
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints.IntermediateField
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.CrossedCocycle.Lift
import TauCeti.GroupTheory.CrossedCocycle.Splitting

/-!
# Coefficient fields of continuous parameters with values in an L-group

Let a group `W` act on an affine group `G` of finite type over a commutative ring `k`, let `L / K`
be an algebraic extension of fields over `k`, and suppose that the intermediate fields `E` that are
finite over `K` are countably many and closed in `L`. The main example is `L = PadicAlgCl ℓ`,
the algebraic closure of `ℚ_[ℓ]`, with `K` any intermediate field, such as `ℚ_[ℓ]`; there `G` may be
the dual group of a reductive group, which is defined over `ℤ`.

Let `Γ` be a compactly generated topological group that is a Baire space. This file proves that
every continuous homomorphism from `Γ` to the L-group `G(L) ⋊ W` has values in `G(E) ⋊ W` for one
field `E` that is finite over `K`, and that every continuous crossed cocycle `Γ → G(L)` comes from a
continuous crossed cocycle `Γ → G(E)`. The group `Γ` may be compact, for example an absolute Galois
group, or the Weil group of a nonarchimedean local field, or any locally compact group with a
homomorphism to `ℤ` that has compact kernel (`TauCeti.IsCompactlyGeneratedGroup.of_isCompact_ker`),
such as the Weil group of a global function field. In particular an `ℓ`-adic Langlands parameter is
defined over a finite extension of `ℚ_[ℓ]`.

The point is that the elements of `Γ` with values in `G(E) ⋊ W` form a closed subgroup for each `E`.
By the Baire category theorem one of these subgroups is open, and since `Γ` is compactly generated,
one of them is `Γ`. The action of `W` is not assumed to be continuous or to have finite image. The
hypothesis that `Γ` is compactly generated cannot be dropped if `L / K` is infinite: a homomorphism
from a free abelian group of infinite rank, with the discrete topology, to `GL₁(L)` can take any
values on a basis.

## Main results

* `MonoidHom.exists_finiteDimensional_range_le_range_mapValue`: the values of a homomorphism
  `Γ → G(L) ⋊ W` with continuous first coordinate lie in `G(E) ⋊ W`.
* `ContinuousMonoidHom.exists_finiteDimensional_mapValue_eq`: a continuous homomorphism
  `Γ → G(L) ⋊ W` comes from a continuous homomorphism `Γ → G(E) ⋊ W`.
* `TauCeti.CrossedCocycle.exists_finiteDimensional_map_eq`: a continuous crossed cocycle
  `Γ → G(L)` comes from a continuous crossed cocycle `Γ → G(E)`.
* `ContinuousMonoidHom.exists_finiteDimensional_mapValue_eq_padicAlgCl` and
  `TauCeti.CrossedCocycle.exists_finiteDimensional_map_eq_padicAlgCl`: the case
  `L = PadicAlgCl ℓ`.

The case of a compact group and the trivial action on `GLₙ` is
`TauCeti.ContinuousRep.finiteDimensional_entryField_padicAlgCl`.

## Attribution

The argument generalizes the Baire descent for `GLₙ` in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Descend.Topology`, which is ported from
TauCetiProject/TauCeti#43004 by chrisflav.

## References

* A. Borel, *Automorphic L-functions*, §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory WithConv SemidirectProduct
open TauCeti TauCeti.CommHopfAlgCat TauCeti.Langlands TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [BaireSpace Γ]

section General

variable {K L : Type*} [Field K] [Field L] [TopologicalSpace L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]

/-- **Coefficient fields of parameters.** Let `L / K` be an algebraic extension whose intermediate
fields finite over `K` are countably many and closed in `L`, and let `Γ` be a compactly generated
Baire group. If the first coordinate of a homomorphism `φ : Γ → G(L) ⋊ W` is continuous, then `φ`
has values in `G(E) ⋊ W` for some `E` finite over `K`. -/
theorem MonoidHom.exists_finiteDimensional_range_le_range_mapValue {W : Type*} [Group W]
    {σ : W →* Aut H} (φ : Γ →* LGroup σ L) (hφ : Continuous fun γ ↦ (φ γ).left)
    (hΓ : IsCompactlyGeneratedGroup Γ)
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      φ.range ≤ (LGroup.mapValue σ (IsScalarTower.toAlgHom k E L)).range := by
  have : Countable {E : IntermediateField K L // FiniteDimensional K E} := hcount.to_subtype
  let S (E : {E : IntermediateField K L // FiniteDimensional K E}) : Subgroup Γ :=
    (LGroup.mapValue σ (IsScalarTower.toAlgHom k E.val L)).range.comap φ
  have hS {E} {γ : Γ} : γ ∈ S E ↔
      (φ γ).left ∈ (AlgHom.mapValue (H := H) (IsScalarTower.toAlgHom k E.val L)).range :=
    Subgroup.mem_comap.trans mem_range_mapValue_iff
  obtain ⟨E, hE⟩ := hΓ.exists_eq_top_of_directed_of_isClosed (H := S)
    (fun E ↦ by
      have hr : Set.range (IsScalarTower.toAlgHom k E.val L) = E.val := Set.ext fun x ↦ by simp
      have h : IsClosed (Set.range (IsScalarTower.toAlgHom k E.val L)) :=
        hr ▸ hclosed E.val E.property
      convert (AlgHom.isClosed_range_mapValue (H := H) (algebraMap E.val L).injective h).preimage hφ
      exact Set.ext fun γ ↦ hS)
    (fun E F ↦ by
      obtain ⟨M, hE, hF⟩ := AlgHom.directed_range_mapValue_intermediateField k H K L E F
      exact ⟨M, fun γ hγ ↦ hS.2 (hE (hS.1 hγ)), fun γ hγ ↦ hS.2 (hF (hS.1 hγ))⟩)
    (Set.eq_univ_iff_forall.2 fun γ ↦ by
      obtain ⟨E, hE, h⟩ :=
        AlgHom.exists_finiteDimensional_mem_range_mapValue (K := K) (φ γ).left
      exact Set.mem_iUnion.2 ⟨⟨E, hE⟩, hS.2 h⟩)
  refine ⟨E.val, E.property, ?_⟩
  rintro _ ⟨γ, rfl⟩
  exact Subgroup.mem_comap.1 (hE ▸ Subgroup.mem_top γ : γ ∈ S E)

/-- **Coefficient fields of continuous parameters.** Let `L / K` be an algebraic extension whose
intermediate fields finite over `K` are countably many and closed in `L`, and let `Γ` be a compactly
generated Baire group. Every continuous homomorphism `Γ → G(L) ⋊ W` comes from a continuous
homomorphism `Γ → G(E) ⋊ W` for some `E` finite over `K`. -/
theorem ContinuousMonoidHom.exists_finiteDimensional_mapValue_eq {W : Type*} [Group W]
    [TopologicalSpace W] {σ : W →* Aut H} (φ : Γ →ₜ* LGroup σ L)
    (hΓ : IsCompactlyGeneratedGroup Γ)
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∃ ψ : Γ →ₜ* LGroup σ E,
      ∀ γ, LGroup.mapValue σ (IsScalarTower.toAlgHom k E L) (ψ γ) = φ γ := by
  obtain ⟨E, hE, h⟩ := MonoidHom.exists_finiteDimensional_range_le_range_mapValue
    (φ : Γ →* LGroup σ L) (continuous_left.comp φ.continuous) hΓ hcount hclosed
  have hinj := mapValue_injective σ (f := IsScalarTower.toAlgHom k E L) (algebraMap E L).injective
  let ψ : Γ →* LGroup σ E := (φ : Γ →* LGroup σ L).codLift _ hinj fun γ ↦ h ⟨γ, rfl⟩
  have hψ (γ : Γ) : LGroup.mapValue σ (IsScalarTower.toAlgHom k E L) (ψ γ) = φ γ :=
    MonoidHom.comp_codLift_apply ..
  refine ⟨E, hE, ⟨ψ, ?_⟩, hψ⟩
  exact (isEmbedding_mapValue σ (f := IsScalarTower.toAlgHom k E L) .subtypeVal).continuous_iff.2
    (φ.continuous.congr fun γ ↦ (hψ γ).symm)

/-- **Coefficient fields of continuous crossed cocycles.** Let `L / K` be an algebraic extension
whose intermediate fields finite over `K` are countably many and closed in `L`, and let `Γ` be a
compactly generated Baire group acting on an affine group `G` of finite type. Every continuous
crossed cocycle `Γ → G(L)` comes from a continuous crossed cocycle `Γ → G(E)` for some `E` finite
over `K`. -/
theorem TauCeti.CrossedCocycle.exists_finiteDimensional_map_eq {σ : Γ →* Aut H}
    {c : CrossedCocycle (pointsAction σ L)} (hc : Continuous c)
    (hΓ : IsCompactlyGeneratedGroup Γ)
    (hcount : {E : IntermediateField K L | FiniteDimensional K E}.Countable)
    (hclosed : ∀ E : IntermediateField K L, FiniteDimensional K E → IsClosed (E : Set L)) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      ∃ c' : CrossedCocycle (pointsAction σ E), Continuous c' ∧
        c'.map _ (mapValue_pointsAction σ (IsScalarTower.toAlgHom k E L)) = c := by
  obtain ⟨E, hE, h⟩ := MonoidHom.exists_finiteDimensional_range_le_range_mapValue
    (c.toSemidirectHom (η := .id Γ))
    (hc.congr fun γ ↦ (left_toSemidirectHom (η := .id Γ) c γ).symm) hΓ hcount hclosed
  obtain ⟨c', rfl⟩ := (exists_map_eq_iff_forall_mem_range
    (mapValue_pointsAction σ (IsScalarTower.toAlgHom k E L))
    (AlgHom.mapValue_injective (algebraMap E L).injective)).2 fun γ ↦ by
      simpa using mem_range_mapValue_iff.1 (h ⟨γ, rfl⟩)
  refine ⟨E, hE, c', ?_, rfl⟩
  exact (AlgHom.isEmbedding_mapValue (ψ := IsScalarTower.toAlgHom k E L)
    .subtypeVal).continuous_iff.2 (hc.congr fun γ ↦ CrossedCocycle.map_apply ..)

end General

section PadicAlgCl

variable {ℓ : ℕ} [Fact ℓ.Prime] (K : Type*) [Field K] [Algebra ℚ_[ℓ] K]
  [Algebra K (PadicAlgCl ℓ)] [IsScalarTower ℚ_[ℓ] K (PadicAlgCl ℓ)]
  [Algebra k K] [Algebra k (PadicAlgCl ℓ)] [IsScalarTower k K (PadicAlgCl ℓ)]

/-- **Coefficient fields of `ℓ`-adic parameters.** Let `K` be an extension of `ℚ_[ℓ]` in
`PadicAlgCl ℓ`, for example `ℚ_[ℓ]` itself, and let `Γ` be a compactly generated Baire group, for
example a compact group or the Weil group of a nonarchimedean local field. Every continuous
homomorphism from `Γ` to the L-group with coefficients in `PadicAlgCl ℓ` comes from a continuous
homomorphism to the L-group with coefficients in a finite extension of `K`. -/
theorem ContinuousMonoidHom.exists_finiteDimensional_mapValue_eq_padicAlgCl {W : Type*} [Group W]
    [TopologicalSpace W] {σ : W →* Aut H} (φ : Γ →ₜ* LGroup σ (PadicAlgCl ℓ))
    (hΓ : IsCompactlyGeneratedGroup Γ) :
    ∃ E : IntermediateField K (PadicAlgCl ℓ), FiniteDimensional K E ∧ ∃ ψ : Γ →ₜ* LGroup σ E,
      ∀ γ, LGroup.mapValue σ (IsScalarTower.toAlgHom k E (PadicAlgCl ℓ)) (ψ γ) = φ γ :=
  have : Algebra.IsAlgebraic K (PadicAlgCl ℓ) := .tower_top (K := ℚ_[ℓ]) K
  φ.exists_finiteDimensional_mapValue_eq hΓ
    (PadicAlgCl.countable_setOf_finiteDimensional_of_isScalarTower ℓ K)
    fun E _ ↦ E.isClosed_padicAlgCl

/-- **Coefficient fields of `ℓ`-adic crossed cocycles.** Let `K` be an extension of `ℚ_[ℓ]` in
`PadicAlgCl ℓ`, for example `ℚ_[ℓ]` itself, and let `Γ` be a compactly generated Baire group, for
example a compact group or the Weil group of a nonarchimedean local field, acting on an affine group
`G` of finite type. Every continuous crossed cocycle of `Γ` with values in `G(PadicAlgCl ℓ)` comes
from a continuous crossed cocycle with values in `G(E)` for a finite extension `E` of `K`. -/
theorem TauCeti.CrossedCocycle.exists_finiteDimensional_map_eq_padicAlgCl {σ : Γ →* Aut H}
    {c : CrossedCocycle (pointsAction σ (PadicAlgCl ℓ))} (hc : Continuous c)
    (hΓ : IsCompactlyGeneratedGroup Γ) :
    ∃ E : IntermediateField K (PadicAlgCl ℓ), FiniteDimensional K E ∧
      ∃ c' : CrossedCocycle (pointsAction σ E), Continuous c' ∧
        c'.map _ (mapValue_pointsAction σ (IsScalarTower.toAlgHom k E (PadicAlgCl ℓ))) = c :=
  have : Algebra.IsAlgebraic K (PadicAlgCl ℓ) := .tower_top (K := ℚ_[ℓ]) K
  exists_finiteDimensional_map_eq hc hΓ
    (PadicAlgCl.countable_setOf_finiteDimensional_of_isScalarTower ℓ K)
    fun E _ ↦ E.isClosed_padicAlgCl

end PadicAlgCl
