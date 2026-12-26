/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Lattice
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.Homology
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functor

/-!
# The first homology of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ`, with its uniformisation `exp : ℂᵍ → A(ℂ)` and period
lattice `Λ = ker exp` (`TauCeti.AlgebraicGeometry.AbelianScheme.periodLattice`). This file
identifies `Λ` with the first integral homology of `A(ℂ)`: the class of a loop is the displacement
of its lifts, and the class of `x ∈ Λ` is that of the loop `t ↦ exp (t x)`. Dually `H¹(A(ℂ); ℤ)`
is the dual lattice `Hom(Λ, ℤ)`. Both are natural in `A`; in particular multiplication by `n` on
`A` acts on `H₁(A(ℂ); ℤ)` as multiplication by `n`.

## Main definitions

* `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyEquivPeriodLattice`,
  `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyIsoPeriodLattice`: the isomorphism
  `H₁(A(ℂ); ℤ) ≃ Λ`, and the same as an isomorphism of functors.
* `TauCeti.AlgebraicGeometry.AbelianScheme.firstCohomologyEquivDual`: the isomorphism
  `H¹(A(ℂ); ℤ) ≃ Hom(Λ, ℤ)`.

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
theorem subsingleton_firstHomology_of_relativeDimension_eq_zero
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
    toOverFunctor ⋙ complexPointsFunctor ⋙
        (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (.of ℤ ℤ) ≅
      periodLatticeFunctor :=
  NatIso.ofComponents (fun A ↦ A.firstHomologyEquivPeriodLattice.toModuleIso) fun f ↦ by
    ext c
    have hf := firstHomologyEquivPeriodLattice_singularHomologyMap f c
    rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hf
    simp only [Functor.comp_map, pointsFunctor_map, periodLatticeFunctor_map,
      LinearEquiv.toModuleIso_hom]
    -- Both sides are now composites in `ModuleCat ℤ` applied to `c`, and `hf` is the same equation
    -- with the linear maps applied in turn. The homology of `singularChains ℤ`, where `c` lies in
    -- `hf`, is by definition the object of the singular homology functor
    -- (`TauCeti.singularHomologyFunctor_obj_obj`), so `rw` cannot apply `ModuleCat.hom_comp` and
    -- `LinearMap.comp_apply` across the two types; they close the goal by definition.
    exact hf

/-- The components of `TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyIsoPeriodLattice` are
the identifications of first homology with the period lattice. This is not tagged `@[simp]`: `simp`
first rewrites the composite functor in the type of the component by `Functor.comp_obj`, after which
the left-hand side no longer matches. -/
theorem firstHomologyIsoPeriodLattice_hom_app_apply (A : AbelianScheme (Spec (.of ℂ)))
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :
    (firstHomologyIsoPeriodLattice.hom.app A).hom c = A.firstHomologyEquivPeriodLattice c :=
  (rfl)

/-- The components of the inverse of
`TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyIsoPeriodLattice` send a period to its
homology class. Like
`TauCeti.AlgebraicGeometry.AbelianScheme.firstHomologyIsoPeriodLattice_hom_app_apply` it is not
tagged `@[simp]`. -/
theorem firstHomologyIsoPeriodLattice_inv_app_apply (A : AbelianScheme (Spec (.of ℂ)))
    (x : A.periodLattice) :
    (firstHomologyIsoPeriodLattice.inv.app A).hom x = A.firstHomologyEquivPeriodLattice.symm x :=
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

end TauCeti.AlgebraicGeometry.AbelianScheme
