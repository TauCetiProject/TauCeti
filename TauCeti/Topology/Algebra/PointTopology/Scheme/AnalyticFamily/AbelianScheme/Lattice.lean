/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints

/-!
# The period lattice of a complex abelian scheme

An abelian scheme `A` over `Spec ℂ` of relative dimension `g` is uniformised by `ℂᵍ`
(`TauCeti.AlgebraicGeometry.AbelianScheme.exists_isUniformization`). This file fixes one
uniformisation `exp : ℂᵍ → A(ℂ)` and studies its kernel, the *period lattice* `Λ` of `A`: it is a
full lattice in `ℂᵍ`, free of rank `2g`, and `A(ℂ) ≃ ℂᵍ / Λ` as topological groups. In particular
the period lattice of an abelian scheme of relative dimension one has rank two, and the period
lattice vanishes exactly in relative dimension zero.

A homomorphism `f : A ⟶ B` lifts to a `ℂ`-linear map `ℂᵍ → ℂʰ`, which restricts to a map of period
lattices. This makes the period lattice a functor from abelian schemes over `Spec ℂ` to abelian
groups. The functor is faithful, because the complex points of `A` are dense in `A`, and
multiplication by `n` on `A` induces multiplication by `n` on the lattice.

The uniformisation is chosen. Any other one differs from it by a unique `ℂ`-linear isomorphism
that matches the kernels (`TauCeti.SchemePointTopology.IsUniformization.linearLift` and
`latticeMap`, for the identity of `A`), so the choice does not matter up to a canonical
isomorphism. The identifications of `ℂᵍ` with the tangent space of `A(ℂ)` at zero and of `Λ` with
the first homology group of `A(ℂ)` are `TauCeti.AlgebraicGeometry.AbelianScheme.tangentEquiv` and
`TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyEquivPeriodLattice`, in the files
`AnalyticFamily/AbelianScheme/Tangent/Basic.lean` and
`AnalyticFamily/AbelianScheme/Homology.lean`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.uniformization`: the chosen uniformisation of `A`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice`: its kernel.
* `TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeQuotientEquiv`: the isomorphism of
  topological groups `ℂᵍ / Λ ≃ A(ℂ)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeMap`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeFunctor`: functoriality.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_periodLattice`: the rank is `2g`;
  `TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice_eq_bot_iff`: the lattice vanishes exactly
  for `g = 0`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeMap_injective`: a homomorphism is
  determined by its map of period lattices.
* `TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeMap_mulBy`: multiplication by `n`
  on `A` acts on the period lattice as multiplication by `n`;
  `TauCeti.AlgebraicGeometry.AbelianScheme.periodLatticeMap_eq_zsmul_iff`: no other endomorphism
  does.

## References

* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

open CategoryTheory AlgebraicGeometry Module MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable (A : AbelianScheme (Spec (.of ℂ)))

/-- **The uniformisation of a complex abelian scheme**: a chosen uniformisation of `A` by `ℂᵍ`,
for `g` the relative dimension of `A`. -/
noncomputable def uniformization :
    (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) →+
      Additive (Points (R := ℂ) A.toOver.hom) :=
  A.exists_isUniformization.choose

/-- The chosen homomorphism `ℂᵍ → A(ℂ)` is a uniformisation. -/
theorem isUniformization_uniformization : IsUniformization A.uniformization :=
  A.exists_isUniformization.choose_spec

/-- **The period lattice of a complex abelian scheme** `A`: the kernel of the uniformisation
`ℂᵍ → A(ℂ)`. -/
noncomputable abbrev periodLattice :
    Submodule ℤ (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :=
  A.uniformization.ker.toIntSubmodule

/-- The periods of `A` are the vectors that the uniformisation sends to zero. -/
theorem mem_periodLattice_iff {v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ} :
    v ∈ A.periodLattice ↔ A.uniformization v = 0 :=
  AddMonoidHom.mem_ker

/-- The kernel of the uniformisation is discrete. -/
instance discreteTopology_ker_uniformization : DiscreteTopology A.uniformization.ker :=
  A.isUniformization_uniformization.discreteTopology_ker

/-- The period lattice is discrete. -/
instance discreteTopology_periodLattice : DiscreteTopology A.periodLattice :=
  inferInstance

/-- The period lattice is a full lattice in `ℂᵍ`. -/
instance isZLattice_periodLattice : IsZLattice ℝ A.periodLattice :=
  A.isUniformization_uniformization.isZLattice_toIntSubmodule_ker

/-- The period lattice is a free abelian group. -/
instance free_periodLattice : Module.Free ℤ A.periodLattice :=
  A.isUniformization_uniformization.free_toIntSubmodule_ker

/-- The period lattice is finitely generated. -/
instance finite_periodLattice : Module.Finite ℤ A.periodLattice :=
  A.isUniformization_uniformization.finite_toIntSubmodule_ker

/-- **The period lattice has rank `2g`**, for `g` the relative dimension. -/
@[simp]
theorem finrank_periodLattice :
    finrank ℤ A.periodLattice = 2 * A.relativeDimension (IsLocalRing.closedPoint ℂ) := by
  rw [ZLattice.finrank_eq_two_mul_finrank_complex, finrank_fin_fun]

/-- The period lattice vanishes exactly in relative dimension zero. -/
theorem periodLattice_eq_bot_iff :
    A.periodLattice = ⊥ ↔ A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0 := by
  rw [← Submodule.finrank_eq_zero (R := ℤ), finrank_periodLattice]
  omega

/-- **The complex points of an abelian scheme form a complex torus**: the uniformisation induces an
isomorphism of topological groups `ℂᵍ / Λ ≃ A(ℂ)`, for `Λ` the period lattice. -/
noncomputable def periodLatticeQuotientEquiv :
    (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ⧸ A.uniformization.ker ≃ₜ+
      Additive (Points (R := ℂ) A.toOver.hom) :=
  A.isUniformization_uniformization.quotientKerEquiv

/-- The isomorphism `ℂᵍ / Λ ≃ A(ℂ)` is induced by the uniformisation. -/
@[simp]
theorem periodLatticeQuotientEquiv_mk
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    A.periodLatticeQuotientEquiv (QuotientAddGroup.mk v) = A.uniformization v :=
  A.isUniformization_uniformization.quotientKerEquiv_mk v

variable {A} {B C : AbelianScheme (Spec (.of ℂ))}

/-- **The map of period lattices** of a homomorphism of complex abelian schemes: the restriction of
its `ℂ`-linear lift to the uniformising spaces. -/
noncomputable def periodLatticeMap (f : A ⟶ B) : A.periodLattice →ₗ[ℤ] B.periodLattice :=
  A.isUniformization_uniformization.latticeMap B.isUniformization_uniformization (toOverHom f)

/-- The map of period lattices is the map of kernels of the chosen uniformisations. -/
theorem periodLatticeMap_def (f : A ⟶ B) :
    periodLatticeMap f =
      A.isUniformization_uniformization.latticeMap B.isUniformization_uniformization
        (toOverHom f) :=
  (rfl)

/-- On period lattices, a homomorphism acts by its `ℂ`-linear lift. -/
@[simp]
theorem coe_periodLatticeMap_apply (f : A ⟶ B) (x : A.periodLattice) :
    (periodLatticeMap f x : Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) =
      A.isUniformization_uniformization.linearLift B.isUniformization_uniformization
        (toOverHom f) x := by
  rw [periodLatticeMap_def, IsUniformization.coe_latticeMap_apply]

/-- The identity induces the identity of the period lattice. -/
@[simp]
theorem periodLatticeMap_id : periodLatticeMap (𝟙 A) = LinearMap.id := by
  simp only [periodLatticeMap_def, toOverHom_id, IsUniformization.latticeMap_id]

/-- A composite induces the composite of the maps of period lattices. -/
theorem periodLatticeMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    periodLatticeMap (f ≫ g) = periodLatticeMap g ∘ₗ periodLatticeMap f := by
  simp only [periodLatticeMap_def, toOverHom_comp]
  exact A.isUniformization_uniformization.latticeMap_comp B.isUniformization_uniformization
    C.isUniformization_uniformization (toOverHom f) (toOverHom g)

/-- **A homomorphism of complex abelian schemes is determined by its map of period lattices.** -/
theorem periodLatticeMap_injective :
    Function.Injective (periodLatticeMap : (A ⟶ B) → A.periodLattice →ₗ[ℤ] B.periodLattice) := by
  intro f g hfg
  have h := (A.isUniformization_uniformization.latticeMap_eq_iff
    B.isUniformization_uniformization (toOverHom f) (toOverHom g)).1 <| by
      simpa only [periodLatticeMap_def] using hfg
  exact hom_ext <| A.toOver.hom.ext_of_points (K := ℂ) B.toOver.hom
    ((Over.w (toOverHom f)).trans (Over.w (toOverHom g)).symm) fun x ↦ by
      simpa only [map_val] using congrArg Subtype.val (h x)

variable (A) in
/-- **Multiplication by `n` on an abelian scheme is multiplication by `n` on its period
lattice.** -/
@[simp]
theorem periodLatticeMap_mulBy (n : ℤ) :
    haveI : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
    periodLatticeMap ((homEquivIsMonHom A A).symm ⟨A.mulBy n, inferInstance⟩) =
      n • LinearMap.id := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  have : IsMonHom (𝟙 A.toOver ^ n) := A.mulBy_eq_zpow n ▸ A.isMonHom_mulBy n
  simp only [periodLatticeMap_def, toOverHom_homEquivIsMonHom_symm_apply, mulBy_eq_zpow,
    IsUniformization.latticeMap_zpow, IsUniformization.latticeMap_id]

/-- An endomorphism of a complex abelian scheme acts on the period lattice as multiplication by `n`
exactly when it is multiplication by `n`. -/
theorem periodLatticeMap_eq_zsmul_iff {f : A ⟶ A} {n : ℤ} :
    periodLatticeMap f = n • LinearMap.id ↔ toOverHom f = A.mulBy n := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  rw [← A.periodLatticeMap_mulBy n, periodLatticeMap_injective.eq_iff, Equiv.eq_symm_apply,
    Subtype.ext_iff, homEquivIsMonHom_apply_coe]

/-- **The period lattice functor**, from abelian schemes over `Spec ℂ` to abelian groups. -/
@[expose, simps]
noncomputable def periodLatticeFunctor : AbelianScheme (Spec (.of ℂ)) ⥤ ModuleCat.{0} ℤ where
  obj A := .of ℤ A.periodLattice
  map f := ModuleCat.ofHom (periodLatticeMap f)
  map_id A := by rw [periodLatticeMap_id, ModuleCat.ofHom_id]
  map_comp f g := by rw [periodLatticeMap_comp, ModuleCat.ofHom_comp]

/-- The period lattice functor is faithful. -/
instance faithful_periodLatticeFunctor : periodLatticeFunctor.Faithful where
  map_injective h := periodLatticeMap_injective (congrArg ModuleCat.Hom.hom h)

end TauCeti.AlgebraicGeometry.AbelianScheme
