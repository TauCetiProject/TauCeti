/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.Homology
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.Tangent

/-!
# The first homology of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ`, with its uniformisation `exp : ℂᵍ → A(ℂ)` and period
lattice `Λ = ker exp` (`TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice`). This file
identifies `Λ` with the first integral homology of `A(ℂ)`: the class of a loop is the displacement
of its lifts, and the class of `x ∈ Λ` is that of the loop `t ↦ exp (t x)`. Dually `H¹(A(ℂ); ℤ)`
is the dual lattice `Hom(Λ, ℤ)`. Both are natural in `A`; in particular multiplication by `n` on
`A` acts on `H₁(A(ℂ); ℤ)` as multiplication by `n`.

The uniformising space `ℂᵍ` is the tangent space of the complex Lie group `A(ℂ)` at zero, and
`exp` is its exponential map
(`TauCeti.AlgebraicGeometry.AbelianScheme.uniformization_eq_mulInvariantExp`), so `Λ` is the kernel
of the exponential of `A(ℂ)`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.complexPointsFunctor`: the functor `A ↦ A(ℂ)` from
  abelian schemes over `Spec ℂ` to topological spaces.
* `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyEquivPeriodLattice`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyIsoPeriodLattice`: the isomorphism
  `H₁(A(ℂ); ℤ) ≃ Λ`, and the same as an isomorphism of functors.
* `TauCeti.AlgebraicGeometry.AbelianScheme.firstCohomologyEquivDual`: the isomorphism
  `H¹(A(ℂ); ℤ) ≃ Hom(Λ, ℤ)`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.tangentEquiv`: the isomorphism of `ℂᵍ` with the tangent
  space of `A(ℂ)` at zero.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyEquivPeriodLattice_singularHomologyMap`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.firstCohomologyEquivDual_singularCohomologyMap`:
  naturality.
* `TauCeti.AlgebraicGeometry.AbelianScheme.singularHomologyMap_mulBy`: multiplication by `n` acts on
  first homology as multiplication by `n`.
* `TauCeti.AlgebraicGeometry.AbelianScheme.finrank_firstHomology`: the first homology has rank `2g`.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Module MonObj MonoidalCategory AlgebraicTopology
  TauCeti.HurewiczOne

open scoped TauCeti.PointTopology

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

/-! ### The space of complex points -/

/-- **The functor of complex points**, from abelian schemes over `Spec ℂ` to topological spaces,
for the topology on `A(ℂ)` given by the topology of `ℂ`. -/
@[expose, simps]
def complexPointsFunctor : AbelianScheme (Spec (.of ℂ)) ⥤ TopCat.{0} where
  obj A := .of (Points (R := ℂ) A.toOver.hom)
  map f := TopCat.ofHom
    ⟨map (R := ℂ) (toOverHom f).left (Over.w (toOverHom f)), continuous_map _ _⟩
  map_id A := by
    have h : (toOverHom (𝟙 A)).left = 𝟙 _ := by rw [toOverHom_id, Over.id_left]
    exact TopCat.hom_ext <| ContinuousMap.ext fun x ↦ Subtype.ext <|
      (map_val _ _ x).trans <| by rw [h]; exact Category.comp_id _
  map_comp f g := by
    have h : (toOverHom (f ≫ g)).left = (toOverHom f).left ≫ (toOverHom g).left := by
      rw [toOverHom_comp, Over.comp_left]
    exact TopCat.hom_ext <| ContinuousMap.ext fun x ↦ Subtype.ext <|
      (map_val _ _ x).trans <| by
        rw [h]
        -- The composite map of points is `x ↦ map g (map f x)`.
        exact ((map_val (toOverHom g).left (Over.w (toOverHom g))
          (map (toOverHom f).left (Over.w (toOverHom f)) x)).trans
            (by rw [map_val, Category.assoc])).symm

variable (A : AbelianScheme (Spec (.of ℂ)))

/-! ### First homology -/

/-- **The first homology of a complex abelian scheme is its period lattice**: the isomorphism
`H₁(A(ℂ); ℤ) ≃ Λ` that sends the class of a loop to the displacement of its lifts through the
uniformisation `ℂᵍ → A(ℂ)`. -/
def firstHomologyEquivPeriodLattice :
    ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1 ≃ₗ[ℤ]
      A.periodLattice :=
  A.isUniformization_uniformization.firstHomologyEquiv

/-- The identification of first homology with the period lattice is the one given by the chosen
uniformisation. -/
theorem firstHomologyEquivPeriodLattice_def :
    A.firstHomologyEquivPeriodLattice = A.isUniformization_uniformization.firstHomologyEquiv :=
  (rfl)

/-- **Period displacement.** The homology class of a loop `p` in `A(ℂ)` corresponds to the period
`Γ 1 - Γ 0`, for any continuous lift `Γ` of `p` through the uniformisation. -/
theorem firstHomologyEquivPeriodLattice_loopClass {x : Points (R := ℂ) A.toOver.hom}
    (p : Path x x) (Γ : C(unitInterval, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ))
    (hΓ : ∀ t, (A.uniformization (Γ t)).toMul = p t) :
    (A.firstHomologyEquivPeriodLattice
      (H₁AddEquivHomology ℤ (TopCat.of (Points (R := ℂ) A.toOver.hom))
        (loopClass ℤ (X := TopCat.of (Points (R := ℂ) A.toOver.hom)) p)) :
          Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) = Γ 1 - Γ 0 :=
  A.isUniformization_uniformization.firstHomologyEquiv_loopClass p Γ hΓ

/-- **The homology class of a period** `x` is the class of the loop `t ↦ exp (t x)` in `A(ℂ)`. -/
theorem firstHomologyEquivPeriodLattice_symm_apply (x : A.periodLattice) :
    A.firstHomologyEquivPeriodLattice.symm x =
      H₁AddEquivHomology ℤ (TopCat.of (Points (R := ℂ) A.toOver.hom))
        (loopClass ℤ (X := TopCat.of (Points (R := ℂ) A.toOver.hom))
          (A.isUniformization_uniformization.loop x)) :=
  A.isUniformization_uniformization.firstHomologyEquiv_symm_apply x

/-- **The first homology of a complex abelian scheme has rank `2g`.** -/
theorem finrank_firstHomology :
    finrank ℤ (((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) =
      2 * A.relativeDimension (IsLocalRing.closedPoint ℂ) := by
  rw [A.firstHomologyEquivPeriodLattice.finrank_eq, finrank_periodLattice]

/-- In relative dimension zero, the first homology of `A(ℂ)` vanishes. -/
theorem subsingleton_firstHomology
    (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) = 0) :
    Subsingleton
      (((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :=
  have : Subsingleton A.periodLattice := by
    rw [A.periodLattice_eq_bot_iff.2 hA]
    infer_instance
  A.firstHomologyEquivPeriodLattice.toEquiv.subsingleton

variable {A} {B : AbelianScheme (Spec (.of ℂ))}

/-- **Naturality in homology.** On first homology, a homomorphism of complex abelian schemes acts as
its map of period lattices. -/
theorem firstHomologyEquivPeriodLattice_singularHomologyMap (f : A ⟶ B)
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :
    B.firstHomologyEquivPeriodLattice
        (ContinuousMap.singularHomologyMap ℤ 1
          ⟨map (R := ℂ) (toOverHom f).left (Over.w (toOverHom f)), continuous_map _ _⟩ c) =
      periodLatticeMap f (A.firstHomologyEquivPeriodLattice c) := by
  rw [periodLatticeMap_def]
  exact A.isUniformization_uniformization.firstHomologyEquiv_singularHomologyMap
    B.isUniformization_uniformization (toOverHom f) c

variable (A) in
/-- **Multiplication by `n` on a complex abelian scheme acts on first homology as multiplication by
`n`.** -/
theorem singularHomologyMap_mulBy (n : ℤ)
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :
    ContinuousMap.singularHomologyMap ℤ 1
      ⟨map (R := ℂ) (A.mulBy n).left (Over.w (A.mulBy n)), continuous_map _ _⟩ c = n • c := by
  have : IsCommMonObj A.toOver := A.toAbelianVariety.isCommMonObj
  let h := A.isUniformization_uniformization
  have hn : h.latticeMap h (A.mulBy n) = n • LinearMap.id := by
    simpa only [periodLatticeMap_def, toOverHom_homEquivIsMonHom_symm_apply] using
      A.periodLatticeMap_mulBy n
  apply h.firstHomologyEquiv.injective
  rw [h.firstHomologyEquiv_singularHomologyMap h (A.mulBy n) c, hn, map_zsmul,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- **The first homology of `A(ℂ)` is the period lattice, as functors of the abelian scheme `A`**
over `Spec ℂ`. -/
def firstHomologyIsoPeriodLattice :
    complexPointsFunctor ⋙ (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (.of ℤ ℤ) ≅
      periodLatticeFunctor :=
  NatIso.ofComponents (fun A ↦ A.firstHomologyEquivPeriodLattice.toModuleIso) fun f ↦ by
    ext c
    -- The homology functor acts by `ContinuousMap.singularHomologyMap`.
    exact (congrArg _ (LinearMap.congr_fun
      (ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map ℤ 1
        ⟨map (R := ℂ) (toOverHom f).left (Over.w (toOverHom f)), continuous_map _ _⟩).symm
          c)).trans (firstHomologyEquivPeriodLattice_singularHomologyMap f c)

/-- The components of `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyIsoPeriodLattice` are
the identifications of first homology with the period lattice. -/
theorem firstHomologyIsoPeriodLattice_hom_app_apply (A : AbelianScheme (Spec (.of ℂ)))
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :
    (firstHomologyIsoPeriodLattice.hom.app A).hom c = A.firstHomologyEquivPeriodLattice c :=
  (rfl)

/-! ### First cohomology -/

variable (A) in
/-- **The first cohomology of a complex abelian scheme is the dual of its period lattice**: the
isomorphism `H¹(A(ℂ); ℤ) ≃ Hom(Λ, ℤ)` that sends a class to its Kronecker pairing with
`H₁(A(ℂ); ℤ) = Λ`. -/
def firstCohomologyEquivDual :
    (TopCat.of (Points (R := ℂ) A.toOver.hom)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (.of ℤ ℤ) 1 ≃+ Dual ℤ A.periodLattice :=
  A.isUniformization_uniformization.firstCohomologyEquiv (.of ℤ ℤ)

variable (A) in
/-- The value of the homomorphism of a class `α ∈ H¹(A(ℂ); ℤ)` at a period `x` is the Kronecker
pairing of `α` with the homology class of `x`. -/
theorem firstCohomologyEquivDual_apply
    (α : (TopCat.of (Points (R := ℂ) A.toOver.hom)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (.of ℤ ℤ) 1) (x : A.periodLattice) :
    A.firstCohomologyEquivDual α x =
      (TopCat.of (Points (R := ℂ) A.toOver.hom)).singularKronecker ℤ 1 α
        (A.firstHomologyEquivPeriodLattice.symm x) :=
  A.isUniformization_uniformization.firstCohomologyEquiv_apply (.of ℤ ℤ) α x

variable (A) in
/-- The Kronecker pairing of the class of a homomorphism `χ : Λ → ℤ` with a homology class `c` is
`χ` evaluated at the period of `c`. -/
@[simp]
theorem singularKronecker_firstCohomologyEquivDual_symm (χ : Dual ℤ A.periodLattice)
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :
    (TopCat.of (Points (R := ℂ) A.toOver.hom)).singularKronecker ℤ 1
        (A.firstCohomologyEquivDual.symm χ) c =
      χ (A.firstHomologyEquivPeriodLattice c) :=
  A.isUniformization_uniformization.singularKronecker_firstCohomologyEquiv_symm (.of ℤ ℤ) χ c

/-- **Naturality in cohomology.** Pullback of first cohomology classes along a homomorphism of
complex abelian schemes is the transpose of its map of period lattices. -/
theorem firstCohomologyEquivDual_singularCohomologyMap (f : A ⟶ B)
    (α : (TopCat.of (Points (R := ℂ) B.toOver.hom)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (.of ℤ ℤ) 1) :
    A.firstCohomologyEquivDual
        (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨map (R := ℂ) (toOverHom f).left (Over.w (toOverHom f)), continuous_map _ _⟩) 1 α) =
      (periodLatticeMap f).dualMap (B.firstCohomologyEquivDual α) := by
  rw [periodLatticeMap_def]
  exact A.isUniformization_uniformization.firstCohomologyEquiv_singularCohomologyMap (.of ℤ ℤ)
    B.isUniformization_uniformization (toOverHom f) α

/-! ### The tangent space at zero -/

section Tangent

open scoped ContDiff Manifold

attribute [local instance] lieGroup_real_points LieGroup.minSmoothness_of_isRCLikeNormedField

variable (A)

/-- **The uniformising space of a complex abelian scheme is its tangent space at zero**: the
derivative at `0` of the uniformisation `ℂᵍ → A(ℂ)` is an isomorphism with the tangent space at the
zero point of the complex Lie group `A(ℂ)`. -/
def tangentEquiv :
    (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (1 : Points (R := ℂ) A.toOver.hom) :=
  A.isUniformization_uniformization.tangentEquiv _

/-- The identification with the tangent space at zero is the one given by the chosen
uniformisation. -/
theorem tangentEquiv_def :
    A.tangentEquiv = A.isUniformization_uniformization.tangentEquiv _ :=
  (rfl)

/-- **The uniformisation of a complex abelian scheme is the exponential map** of the complex Lie
group `A(ℂ)`, on its tangent space at zero. -/
theorem uniformization_eq_mulInvariantExp
    (v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) :
    (A.uniformization v).toMul =
      mulInvariantExp (I := 𝓘(ℝ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ))
        (A.tangentEquiv v) :=
  A.isUniformization_uniformization.toMul_eq_mulInvariantExp v

/-- **The period lattice of a complex abelian scheme is the kernel of the exponential map** of
`A(ℂ)`. -/
theorem mem_periodLattice_iff_mulInvariantExp_eq_one
    {v : Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ} :
    v ∈ A.periodLattice ↔
      mulInvariantExp (I := 𝓘(ℝ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ))
        (G := Points (R := ℂ) A.toOver.hom) (A.tangentEquiv v) = 1 :=
  A.isUniformization_uniformization.mem_ker_iff_mulInvariantExp_eq_one

variable {A}

/-- **The map of period lattices is the derivative at zero**: for a homomorphism `f : A ⟶ B` of
complex abelian schemes and a period `x` of `A`, the tangent vector of the period
`periodLatticeMap f x` of `B` is the image of that of `x` under the derivative of `f` at zero. -/
theorem tangentEquiv_periodLatticeMap (f : A ⟶ B) (x : A.periodLattice) :
    B.tangentEquiv (periodLatticeMap f x) =
      mfderiv 𝓘(ℂ, Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        𝓘(ℂ, Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
        (map (R := ℂ) (toOverHom f).left (Over.w (toOverHom f))) 1 (A.tangentEquiv x) := by
  rw [coe_periodLatticeMap_apply]
  exact A.isUniformization_uniformization.tangentEquiv_linearLift B.isUniformization_uniformization
    (toOverHom f) x

end Tangent

end TauCeti.AlgebraicGeometry.AbelianScheme
