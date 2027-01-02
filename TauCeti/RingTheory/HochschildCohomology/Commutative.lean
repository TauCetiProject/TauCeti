/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.Multilinear.ScalarTower
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
public import TauCeti.RingTheory.HochschildCohomology.Functoriality
import TauCeti.Algebra.Homology.HomologicalComplex.MapHomologyFunctorIso
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Hochschild cochains of a commutative algebra as a complex of modules over the algebra

Let `R` be a commutative `k`-algebra and `M` an `R`-bimodule. The ring `R` acts on the Hochschild
cochains `Cⁿ(R, M)`, the `k`-multilinear maps `Rⁿ → M`, through the left action on their values,
`(r • ψ)(a₁, …, aₙ) = r ψ(a₁, …, aₙ)`. This is the map of cochains induced by `r • ·` on `M`, so
every coface, and hence the Hochschild coboundary `δ`, commutes with it: the zeroth coface uses
`a₁ (r m) = r (a₁ m)`, which holds because `R` is commutative, and the last coface uses
`(r m) aₙ = r (m aₙ)`, which holds because the two actions on `M` commute. So the Hochschild
cochain complex of `R` is a complex of `R`-modules, and Hochschild cohomology `HHⁿ(R, M)` is an
`R`-module. Restricting scalars along `k → R` recovers the Hochschild cochain complex and Hochschild
cohomology over `k`.

The `R`-module structure is the one through which the Hochschild cochains of `R` with
coefficients in a symmetric bimodule `M` are the `R`-linear duals of the Hochschild chains of `R`,
and in which the Hochschild–Kostant–Rosenberg theorem identifies `HHⁿ(R, M)` with
`Hom_R(Ωⁿ_{R/k}, M)` for smooth `R` and a symmetric bimodule `M`.

## Main definitions

* `TauCeti.hochschildCommBimoduleCoboundary`: the Hochschild coboundary of a commutative algebra,
  as an `R`-linear map.
* `TauCeti.hochschildCommBimoduleCocycles`, `TauCeti.hochschildCommBimoduleCoboundaries`: the
  Hochschild cocycles and coboundaries of a commutative algebra, as `R`-modules.
* `TauCeti.hochschildCommBimoduleCochainComplex`: the Hochschild cochain complex of a commutative
  algebra, as a complex of `R`-modules.
* `TauCeti.hochschildCommBimoduleCochainComplexXIso`: its term of degree `n` is the module of
  `n`-cochains.
* `TauCeti.hochschildCommBimoduleCohomology`: Hochschild cohomology of a commutative algebra, as an
  `R`-module.
* `TauCeti.hochschildCommBimoduleCohomology.mk`: the class of a Hochschild cocycle, as an
  `R`-linear map.
* `TauCeti.hochschildCommBimoduleCohomology.desc`: the `R`-linear map out of Hochschild cohomology
  induced by an `R`-linear map on cocycles that vanishes on coboundaries.
* `TauCeti.hochschildCommBimoduleCochainComplexRestrictScalarsIso`: restricting scalars along
  `k → R` recovers the Hochschild cochain complex over `k`.
* `TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso`: restricting scalars along `k → R`
  recovers Hochschild cohomology over `k`.
* `TauCeti.hochschildCommBimoduleCohomologyAddEquiv`: the same identification of cohomology, as an
  isomorphism of additive groups from the `R`-module `HHⁿ(R, M)`.
* `Derivation.hochschildCommCocycle`: the Hochschild `1`-cocycle of a derivation `R → M` into an
  `R`-module, viewed as a symmetric bimodule.
* `LinearMap.hochschildCommBimoduleCochainComplexMap`: the `R`-linear cochain map induced by a
  bimodule homomorphism.

## Main results

* `TauCeti.hochschildBimoduleCoboundary_smul`: the Hochschild coboundary commutes with the action
  of `R` on values.
* `TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_homologyπ`: the identification
  of cohomology sends the class of a cycle to the Hochschild cohomology class of the same cocycle.
* `TauCeti.hochschildCommBimoduleCohomology.mk_surjective`,
  `TauCeti.hochschildCommBimoduleCohomology.mk_eq_mk_iff`: every class is the class of a cocycle,
  and two cocycles have the same class exactly when they differ by a coboundary.
* `LinearMap.homologyMap_hochschildCommBimoduleCochainComplexMap_mk`: the map on cohomology induced
  by a bimodule homomorphism `f` sends the class of `ψ` to the class of `f ∘ ψ`.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
* V. Ginzburg, *Lectures on noncommutative geometry*, §9.2.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe u v w

section Coboundary

variable (k : Type u) (R : Type v) (M : Type w) [CommSemiring k] [CommSemiring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [IsScalarTower k R M]
  [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

variable {k R M} in
/-- The Hochschild coboundary of a commutative algebra commutes with the action of the algebra on
values. -/
theorem hochschildBimoduleCoboundary_smul (n : ℕ) (r : R) (ψ : (Fin n → R) →ₘₗ[k] M) :
    hochschildBimoduleCoboundary k R M n (r • ψ) = r • hochschildBimoduleCoboundary k R M n ψ :=
  hochschildBimoduleCoboundary_smul_of_mem_center
    (Subalgebra.mem_center_iff.2 fun b ↦ mul_comm b r) ψ

/-- The Hochschild coboundary `δ : Cⁿ(R, M) → Cⁿ⁺¹(R, M)` of a commutative `k`-algebra `R`, as an
`R`-linear map for the action of `R` on values. -/
def hochschildCommBimoduleCoboundary (n : ℕ) :
    ((Fin n → R) →ₘₗ[k] M) →ₗ[R] ((Fin (n + 1) → R) →ₘₗ[k] M) where
  toFun := hochschildBimoduleCoboundary k R M n
  map_add' := map_add _
  map_smul' := hochschildBimoduleCoboundary_smul n

variable {k R M} in
/-- The `R`-linear Hochschild coboundary is the Hochschild coboundary. -/
@[simp]
theorem hochschildCommBimoduleCoboundary_apply (n : ℕ) (ψ : (Fin n → R) →ₘₗ[k] M) :
    hochschildCommBimoduleCoboundary k R M n ψ = hochschildBimoduleCoboundary k R M n ψ :=
  (rfl)

/-- Restricting the scalars of the `R`-linear Hochschild coboundary to `k` gives the Hochschild
coboundary. -/
@[simp]
theorem restrictScalars_hochschildCommBimoduleCoboundary (n : ℕ) :
    (hochschildCommBimoduleCoboundary k R M n).restrictScalars k =
      hochschildBimoduleCoboundary k R M n :=
  (rfl)

/-- The Hochschild `n`-cocycles of a commutative algebra, as an `R`-submodule of the cochains. They
are the elements of `TauCeti.hochschildBimoduleCocycles`
(`TauCeti.mem_hochschildCommBimoduleCocycles_iff`). -/
def hochschildCommBimoduleCocycles (n : ℕ) : Submodule R ((Fin n → R) →ₘₗ[k] M) :=
  LinearMap.ker (hochschildCommBimoduleCoboundary k R M n)

/-- The Hochschild `n`-coboundaries of a commutative algebra, as an `R`-submodule of the cochains.
They are the elements of `TauCeti.hochschildBimoduleCoboundaries`
(`TauCeti.mem_hochschildCommBimoduleCoboundaries_iff`). -/
def hochschildCommBimoduleCoboundaries : (n : ℕ) → Submodule R ((Fin n → R) →ₘₗ[k] M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hochschildCommBimoduleCoboundary k R M n)

variable {k R M}

/-- The cocycles of a commutative algebra over `R` and over `k` are the same cochains. -/
@[simp]
theorem mem_hochschildCommBimoduleCocycles_iff {n : ℕ} {ψ : (Fin n → R) →ₘₗ[k] M} :
    ψ ∈ hochschildCommBimoduleCocycles k R M n ↔ ψ ∈ hochschildBimoduleCocycles k R M n := by
  rw [hochschildCommBimoduleCocycles, LinearMap.mem_ker, hochschildCommBimoduleCoboundary_apply,
    mem_hochschildBimoduleCocycles_iff]

/-- The coboundaries of a commutative algebra over `R` and over `k` are the same cochains. -/
@[simp]
theorem mem_hochschildCommBimoduleCoboundaries_iff {n : ℕ} {ψ : (Fin n → R) →ₘₗ[k] M} :
    ψ ∈ hochschildCommBimoduleCoboundaries k R M n ↔
      ψ ∈ hochschildBimoduleCoboundaries k R M n := by
  cases n with
  | zero =>
    rw [hochschildCommBimoduleCoboundaries, hochschildBimoduleCoboundaries_zero,
      Submodule.mem_bot, Submodule.mem_bot]
  | succ n =>
    simp only [hochschildCommBimoduleCoboundaries, LinearMap.mem_range,
      hochschildCommBimoduleCoboundary_apply, mem_hochschildBimoduleCoboundaries_succ_iff]

/-- Postcomposition with a homomorphism of bimodules preserves the Hochschild cocycles of a
commutative algebra. -/
theorem _root_.LinearMap.compMultilinearMap_mem_hochschildCommBimoduleCocycles {N : Type*}
    [AddCommGroup N] [Module k N] [Module R N] [Module Rᵐᵒᵖ N] [IsScalarTower k R N]
    [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R Rᵐᵒᵖ N] (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) {n : ℕ} {ψ : (Fin n → R) →ₘₗ[k] M}
    (hψ : ψ ∈ hochschildCommBimoduleCocycles k R M n) :
    (f.restrictScalars k).compMultilinearMap ψ ∈ hochschildCommBimoduleCocycles k R N n := by
  rw [mem_hochschildCommBimoduleCocycles_iff] at hψ ⊢
  have h := (NonUnitalAlgHom.id k R).mapLinearMap_mem_hochschildBimoduleCocycles
    (f.restrictScalars k) (fun a m ↦ f.map_smul a m) hr hψ
  rwa [NonUnitalAlgHom.toLinearMap_id, MultilinearMap.mapLinearMap_id_eq_compMultilinearMapₗ,
    LinearMap.compMultilinearMapₗ_apply] at h

end Coboundary

variable (k : Type u) (R : Type v) (M : Type w) [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [IsScalarTower k R M]
  [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- The Hochschild cochain complex `C^•(R, M)` of a commutative `k`-algebra `R` with coefficients
in an `R`-bimodule `M`, as a complex of `R`-modules: its term of degree `n` is the module of
`k`-multilinear maps `Rⁿ → M` (`hochschildCommBimoduleCochainComplexXIso`), on which `R` acts
through `M`, and its differential is the Hochschild coboundary
(`hochschildCommBimoduleCochainComplex_d`). -/
noncomputable def hochschildCommBimoduleCochainComplex :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R ((Fin n → R) →ₘₗ[k] M))
    (fun n ↦ ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n))
    (fun n ↦ by ext ψ : 2; simp)

/-- The term of degree `n` of the Hochschild cochain complex of a commutative algebra is the
module of `k`-multilinear maps `Rⁿ → M`, as an `R`-module. -/
noncomputable def hochschildCommBimoduleCochainComplexXIso (n : ℕ) :
    (hochschildCommBimoduleCochainComplex k R M).X n ≅ ModuleCat.of R ((Fin n → R) →ₘₗ[k] M) :=
  Iso.refl _

variable {k R M} in
/-- Two elements of the Hochschild cochain complex of a commutative algebra are equal exactly when
their underlying cochains are. -/
theorem hochschildCommBimoduleCochainComplex_X_ext_iff {n : ℕ}
    {x y : (hochschildCommBimoduleCochainComplex k R M).X n} :
    x = y ↔ (hochschildCommBimoduleCochainComplexXIso k R M n).hom x =
      (hochschildCommBimoduleCochainComplexXIso k R M n).hom y :=
  (hochschildCommBimoduleCochainComplexXIso k R M n).toLinearEquiv.injective.eq_iff.symm

/-- Under the identifications `hochschildCommBimoduleCochainComplexXIso`, the differential of the
Hochschild cochain complex of a commutative algebra is the `R`-linear Hochschild coboundary. -/
@[reassoc, elementwise]
theorem hochschildCommBimoduleCochainComplex_d (n : ℕ) :
    (hochschildCommBimoduleCochainComplex k R M).d n (n + 1) ≫
        (hochschildCommBimoduleCochainComplexXIso k R M (n + 1)).hom =
      (hochschildCommBimoduleCochainComplexXIso k R M n).hom ≫
        ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n) := by
  have h : (hochschildCommBimoduleCochainComplex k R M).d n (n + 1) =
      ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of R ((Fin n → R) →ₘₗ[k] M))
      (fun n ↦ ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n)) n
  -- The identifications `hochschildCommBimoduleCochainComplexXIso` are identities.
  rw [h]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Restricting scalars along `k → R` turns the Hochschild cochain complex of a commutative
algebra, a complex of `R`-modules, back into the Hochschild cochain complex over `k`. Each
component is the identity of the module of `k`-multilinear maps `Rⁿ → M`. -/
noncomputable def hochschildCommBimoduleCochainComplexRestrictScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).obj
        (hochschildCommBimoduleCochainComplex k R M) ≅
      hochschildBimoduleCochainComplex k R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (ModuleCat.restrictScalars (algebraMap k R)).mapIso
        (hochschildCommBimoduleCochainComplexXIso k R M n) ≪≫
      ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R) ((Fin n → R) →ₘₗ[k] M) ≪≫
      (hochschildBimoduleCochainComplexXIso k R M n).symm) <| by
      rintro n _ rfl
      ext ψ
      refine (hochschildBimoduleCochainComplex_X_ext_iff (R := k) (A := R) (M := M)).2 ?_
      -- Each component, read through the identifications of the terms with the modules of
      -- cochains, is the identity function. Its evaluation lemma
      -- `ModuleCat.restrictScalarsAlgebraMapIso_hom_apply` is stated on the unrestricted carrier,
      -- so it does not rewrite here and is applied by `exact`.
      have e (m : ℕ) (φ : (Fin m → R) →ₘₗ[k] M) :
          (hochschildBimoduleCochainComplexXIso k R M m).hom
            ((hochschildBimoduleCochainComplexXIso k R M m).inv
              ((ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
                ((Fin m → R) →ₘₗ[k] M)).hom φ)) = φ :=
        (Iso.inv_hom_id_apply _ _).trans
          (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ φ)
      -- Both composites send `ψ` to its Hochschild coboundary.
      exact ((hochschildBimoduleCochainComplex_d_apply k R M n _).trans
        (congrArg (hochschildBimoduleCoboundary k R M n) (e n _))).trans
          ((e (n + 1) _).trans (hochschildCommBimoduleCochainComplex_d_apply k R M n ψ)).symm

variable {k R M} in
/-- In each degree, the identification of the restricted Hochschild cochain complex is the identity
of the module of cochains, read through the identifications of the terms of the two complexes with
it. -/
theorem hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_f_apply
    (n : ℕ) (ψ : (Fin n → R) →ₘₗ[k] M) :
    (hochschildBimoduleCochainComplexXIso k R M n).hom
        ((hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).hom.f n
          ((hochschildCommBimoduleCochainComplexXIso k R M n).inv ψ)) = ψ :=
  (congrArg (hochschildBimoduleCochainComplexXIso k R M n).hom
    (congrArg (hochschildBimoduleCochainComplexXIso k R M n).inv
      (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R)
        ((Fin n → R) →ₘₗ[k] M) ψ))).trans
    ((hochschildBimoduleCochainComplexXIso k R M n).inv_hom_id_apply ψ)

variable {k R M} in
/-- In each degree, the inverse identification of the restricted Hochschild cochain complex is the
identity of the module of cochains, read through the identifications of the terms of the two
complexes with it. -/
theorem hochschildCommBimoduleCochainComplexRestrictScalarsIso_inv_f_apply (n : ℕ)
    (ψ : (Fin n → R) →ₘₗ[k] M) :
    (hochschildCommBimoduleCochainComplexXIso k R M n).hom
        ((hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).inv.f n
          ((hochschildBimoduleCochainComplexXIso k R M n).inv ψ)) = ψ :=
  (congrArg (ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
      ((Fin n → R) →ₘₗ[k] M)).inv
    ((hochschildBimoduleCochainComplexXIso k R M n).inv_hom_id_apply ψ)).trans
    (ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := k) (S := R) _ ψ)

/-- Hochschild cohomology `HHⁿ(R, M)` of a commutative `k`-algebra `R` with coefficients in an
`R`-bimodule `M`, as an `R`-module: the cohomology of the Hochschild cochain complex of
`R`-modules. Its restriction of scalars to `k` is `HHⁿ(R, M)`
(`TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso`). -/
noncomputable abbrev hochschildCommBimoduleCohomology (n : ℕ) : ModuleCat.{max v w} R :=
  (hochschildCommBimoduleCochainComplex k R M).homology n

private theorem mem_hochschildCommBimoduleCocycles_iff_complex (n : ℕ)
    (ψ : (Fin n → R) →ₘₗ[k] M) :
    ψ ∈ hochschildCommBimoduleCocycles k R M n ↔
      (hochschildCommBimoduleCochainComplex k R M).d n (n + 1)
        ((hochschildCommBimoduleCochainComplexXIso k R M n).inv ψ) = 0 :=
  ((hochschildCommBimoduleCochainComplex k R M).moduleCat_d_inv_eq_zero_iff
    (hochschildCommBimoduleCoboundary k R M) (hochschildCommBimoduleCochainComplex_d k R M) ψ).symm

private theorem mem_hochschildCommBimoduleCoboundaries_iff_complex (n : ℕ)
    (ψ : (Fin n → R) →ₘₗ[k] M) :
    ψ ∈ hochschildCommBimoduleCoboundaries k R M n ↔
      ∃ y : (hochschildCommBimoduleCochainComplex k R M).X ((ComplexShape.up ℕ).prev n),
        (hochschildCommBimoduleCochainComplex k R M).d ((ComplexShape.up ℕ).prev n) n y =
          (hochschildCommBimoduleCochainComplexXIso k R M n).inv ψ :=
  (hochschildCommBimoduleCochainComplex k R M).moduleCat_mem_iff_exists_d_eq_inv
    (hochschildCommBimoduleCoboundaries k R M) (hochschildCommBimoduleCoboundary k R M)
    (hochschildCommBimoduleCochainComplex_d k R M) rfl (fun _ ↦ rfl) n ψ

variable {k R M} in
/-- Every Hochschild cocycle is the underlying cochain of a cycle of the Hochschild cochain complex
of `R`-modules. -/
theorem exists_iCycles_hochschildCommBimoduleCochainComplex_eq {n : ℕ}
    (ψ : hochschildCommBimoduleCocycles k R M n) :
    ∃ z : (hochschildCommBimoduleCochainComplex k R M).cycles n,
      (hochschildCommBimoduleCochainComplexXIso k R M n).hom
        ((hochschildCommBimoduleCochainComplex k R M).iCycles n z) = ψ :=
  ⟨(hochschildCommBimoduleCochainComplex k R M).moduleCatCyclesMk _ (n + 1)
      (CochainComplex.next ℕ n)
      ((mem_hochschildCommBimoduleCocycles_iff_complex k R M n ψ).1 ψ.property), by
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply]⟩

namespace hochschildCommBimoduleCohomology

/-- The class in `HHⁿ(R, M)` of a Hochschild cocycle of a commutative algebra, as an `R`-linear
map. -/
noncomputable def mk (n : ℕ) :
    hochschildCommBimoduleCocycles k R M n →ₗ[R] hochschildCommBimoduleCohomology k R M n :=
  (hochschildCommBimoduleCochainComplex k R M).moduleCatCohomologyClassOfIso
    (fun n ↦ (Fin n → R) →ₘₗ[k] M) (hochschildCommBimoduleCocycles k R M)
    (hochschildCommBimoduleCochainComplexXIso k R M)
    (mem_hochschildCommBimoduleCocycles_iff_complex k R M) n

/-- The class of a Hochschild cocycle `ψ` is the homology class of any cycle of the Hochschild
cochain complex of `R`-modules whose underlying cochain is `ψ`. -/
theorem mk_eq_homologyπ {n : ℕ} (ψ : hochschildCommBimoduleCocycles k R M n)
    (z : (hochschildCommBimoduleCochainComplex k R M).cycles n)
    (hz : (hochschildCommBimoduleCochainComplexXIso k R M n).hom
      ((hochschildCommBimoduleCochainComplex k R M).iCycles n z) = ψ) :
    mk k R M n ψ = (hochschildCommBimoduleCochainComplex k R M).homologyπ n z :=
  (hochschildCommBimoduleCochainComplex k R M).moduleCatCohomologyClassOfIso_eq_homologyπ
    (fun n ↦ (Fin n → R) →ₘₗ[k] M) (hochschildCommBimoduleCocycles k R M)
    (hochschildCommBimoduleCochainComplexXIso k R M)
    (mem_hochschildCommBimoduleCocycles_iff_complex k R M) ψ z hz

/-- Every class in `HHⁿ(R, M)` is the class of a Hochschild cocycle. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk k R M n) :=
  (hochschildCommBimoduleCochainComplex k R M).moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ (Fin n → R) →ₘₗ[k] M) (hochschildCommBimoduleCocycles k R M)
    (hochschildCommBimoduleCochainComplexXIso k R M)
    (mem_hochschildCommBimoduleCocycles_iff_complex k R M) n

/-- A Hochschild cocycle has zero class exactly when it is a Hochschild coboundary. -/
@[simp]
theorem mk_eq_zero_iff (n : ℕ) (ψ : hochschildCommBimoduleCocycles k R M n) :
    mk k R M n ψ = 0 ↔
      (ψ : (Fin n → R) →ₘₗ[k] M) ∈ hochschildBimoduleCoboundaries k R M n :=
  ((hochschildCommBimoduleCochainComplex k R M).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ (Fin n → R) →ₘₗ[k] M) (hochschildCommBimoduleCocycles k R M)
    (hochschildCommBimoduleCoboundaries k R M) (hochschildCommBimoduleCochainComplexXIso k R M)
    (mem_hochschildCommBimoduleCocycles_iff_complex k R M)
    (mem_hochschildCommBimoduleCoboundaries_iff_complex k R M) n ψ).trans
    mem_hochschildCommBimoduleCoboundaries_iff

/-- Two Hochschild cocycles have the same class exactly when they differ by a Hochschild
coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (ψ φ : hochschildCommBimoduleCocycles k R M n) :
    mk k R M n ψ = mk k R M n φ ↔
      (ψ : (Fin n → R) →ₘₗ[k] M) - φ ∈ hochschildBimoduleCoboundaries k R M n := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, Submodule.coe_sub]

variable {k R M} {N : Type*} [AddCommGroup N] [Module R N]

/-- `R`-linear maps out of `HHⁿ(R, M)` are determined by their values on classes of cocycles. -/
@[ext]
theorem linearMap_ext {n : ℕ} {f g : hochschildCommBimoduleCohomology k R M n →ₗ[R] N}
    (h : f ∘ₗ mk k R M n = g ∘ₗ mk k R M n) : f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨ψ, rfl⟩ := mk_surjective k R M n z
    exact LinearMap.congr_fun h ψ

/-- An `R`-linear map on Hochschild cocycles vanishing on coboundaries descends to `HHⁿ(R, M)`. -/
noncomputable def desc (n : ℕ) (f : hochschildCommBimoduleCocycles k R M n →ₗ[R] N)
    (hf : ∀ ψ : hochschildCommBimoduleCocycles k R M n,
      (ψ : (Fin n → R) →ₘₗ[k] M) ∈ hochschildBimoduleCoboundaries k R M n → f ψ = 0) :
    hochschildCommBimoduleCohomology k R M n →ₗ[R] N :=
  (mk k R M n).liftOfSurjective (mk_surjective k R M n)
    ⟨f, fun ψ hψ ↦ LinearMap.mem_ker.2
      (hf ψ ((mk_eq_zero_iff k R M n ψ).1 (LinearMap.mem_ker.1 hψ)))⟩

/-- The descended map evaluates on a class by evaluating on its representative. -/
@[simp]
theorem desc_mk (n : ℕ) (f : hochschildCommBimoduleCocycles k R M n →ₗ[R] N)
    (hf : ∀ ψ : hochschildCommBimoduleCocycles k R M n,
      (ψ : (Fin n → R) →ₘₗ[k] M) ∈ hochschildBimoduleCoboundaries k R M n → f ψ = 0)
    (ψ : hochschildCommBimoduleCocycles k R M n) :
    desc n f hf (mk k R M n ψ) = f ψ :=
  LinearMap.equivOfSurjective_apply _ _

/-- The descended map composed with the class map is the original map. -/
@[simp]
theorem desc_comp_mk (n : ℕ) (f : hochschildCommBimoduleCocycles k R M n →ₗ[R] N)
    (hf : ∀ ψ : hochschildCommBimoduleCocycles k R M n,
      (ψ : (Fin n → R) →ₘₗ[k] M) ∈ hochschildBimoduleCoboundaries k R M n → f ψ = 0) :
    desc n f hf ∘ₗ mk k R M n = f :=
  LinearMap.ext (desc_mk n f hf)

end hochschildCommBimoduleCohomology

/-- Restricting scalars along `k → R` turns Hochschild cohomology of a commutative algebra, an
`R`-module, back into Hochschild cohomology over `k`. Restriction of scalars is exact, so it
commutes with cohomology, and it carries the Hochschild cochain complex of `R`-modules to the one
over `k`. -/
noncomputable def hochschildCommBimoduleCohomologyRestrictScalarsIso (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k R)).obj (hochschildCommBimoduleCohomology k R M n) ≅
      hochschildBimoduleCohomology k R M n :=
  ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplexCompHomologyFunctorIso
      _ n).symm.app (hochschildCommBimoduleCochainComplex k R M) ≪≫
    HomologicalComplex.homologyMapIso (hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M)
      n

variable {k R M} in
/-- The underlying cochain of a cycle of the Hochschild cochain complex of `R`-modules is a
Hochschild cocycle. -/
theorem hochschildCommBimoduleCochainComplex_iCycles_mem {n : ℕ}
    (z : (hochschildCommBimoduleCochainComplex k R M).cycles n) :
    (hochschildCommBimoduleCochainComplexXIso k R M n).hom
        ((hochschildCommBimoduleCochainComplex k R M).iCycles n z) ∈
      hochschildBimoduleCocycles k R M n := by
  have h := congrArg (hochschildCommBimoduleCochainComplexXIso k R M (n + 1)).hom
    ((hochschildCommBimoduleCochainComplex k R M).moduleCat_d_iCycles_apply n (n + 1) z)
  rw [hochschildCommBimoduleCochainComplex_d_apply, map_zero] at h
  exact mem_hochschildBimoduleCocycles_iff.2 h

variable {k R M} in
/-- Restricting scalars and identifying sends the class in `HHⁿ(R, M)`, as an `R`-module, of a
cycle of the Hochschild cochain complex of `R`-modules to the Hochschild cohomology class over `k`
of the same cocycle. -/
@[simp]
theorem hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_homologyπ {n : ℕ}
    (z : (hochschildCommBimoduleCochainComplex k R M).cycles n) :
    (hochschildCommBimoduleCohomologyRestrictScalarsIso k R M n).hom
        ((hochschildCommBimoduleCochainComplex k R M).homologyπ n z) =
      hochschildBimoduleCohomology.mk k R M n
        ⟨_, hochschildCommBimoduleCochainComplex_iCycles_mem z⟩ := by
  let K := hochschildBimoduleCochainComplex k R M
  let y := (hochschildCommBimoduleCochainComplex k R M).iCycles n z
  let x := (hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).hom.f n y
  have hψ : (hochschildBimoduleCochainComplexXIso k R M n).hom x =
      (hochschildCommBimoduleCochainComplexXIso k R M n).hom y := by
    simpa only [Iso.hom_inv_id_apply] using
      hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_f_apply n
        ((hochschildCommBimoduleCochainComplexXIso k R M n).hom y)
  -- The cocycle, as a cycle of the Hochschild cochain complex over `k`.
  have hx : K.d n (n + 1) x = 0 := (hochschildBimoduleCochainComplex_d_eq_zero_iff x).2 <| by
    rw [hψ]
    exact hochschildCommBimoduleCochainComplex_iCycles_mem z
  let w := K.moduleCatCyclesMk x (n + 1) (CochainComplex.next ℕ n) hx
  have hw : K.iCycles n w = x := by simp [w]
  rw [hochschildBimoduleCohomology.mk_eq_homologyπ k R M _ w (by rw [hw, hψ])]
  exact HomologicalComplex.homologyMap_restrictScalars_homologyπ _ _ _ n z w hw

/-- Hochschild cohomology of a commutative algebra, as an `R`-module, has the same underlying
additive group as Hochschild cohomology over `k`. This is
`TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso` without the restriction of scalars. -/
noncomputable def hochschildCommBimoduleCohomologyAddEquiv (n : ℕ) :
    hochschildCommBimoduleCohomology k R M n ≃+ hochschildBimoduleCohomology k R M n :=
  (hochschildCommBimoduleCohomologyRestrictScalarsIso k R M n).toLinearEquiv.toAddEquiv

/-- The additive isomorphism `TauCeti.hochschildCommBimoduleCohomologyAddEquiv` is the map of
`TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso`. -/
-- Not `@[simp]`: the additive isomorphism is the normal form, since its domain is the `R`-module
-- `HHⁿ(R, M)` itself. Restriction of scalars does not change the underlying type of a module, so
-- the two sides agree by definition.
theorem hochschildCommBimoduleCohomologyAddEquiv_apply {n : ℕ}
    (x : hochschildCommBimoduleCohomology k R M n) :
    hochschildCommBimoduleCohomologyAddEquiv k R M n x =
      (hochschildCommBimoduleCohomologyRestrictScalarsIso k R M n).hom x :=
  (rfl)

/-- The identification of Hochschild cohomology as an `R`-module with Hochschild cohomology over `k`
sends the class of a cycle to the class of the same cocycle. -/
@[simp]
theorem hochschildCommBimoduleCohomologyAddEquiv_homologyπ {n : ℕ}
    (z : (hochschildCommBimoduleCochainComplex k R M).cycles n) :
    hochschildCommBimoduleCohomologyAddEquiv k R M n
        ((hochschildCommBimoduleCochainComplex k R M).homologyπ n z) =
      hochschildBimoduleCohomology.mk k R M n
        ⟨_, hochschildCommBimoduleCochainComplex_iCycles_mem z⟩ :=
  (hochschildCommBimoduleCohomologyAddEquiv_apply k R M _).trans
    (hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_homologyπ z)

section Derivation

variable {k R M} [IsCentralScalar R M]

/-- The Hochschild `1`-cocycle of a `k`-linear derivation `D : R → M` into an `R`-module, viewed
as a symmetric bimodule, as a cycle of the Hochschild cochain complex of `R`-modules. -/
noncomputable def _root_.Derivation.hochschildCommCocycle (D : Derivation k R M) :
    (hochschildCommBimoduleCochainComplex k R M).cycles 1 :=
  (hochschildCommBimoduleCochainComplex k R M).moduleCatCyclesMk
    ((hochschildCommBimoduleCochainComplexXIso k R M 1).inv
      (MultilinearMap.ofSubsingleton (RingHom.id k) R M 0 D.toLinearMap)) 2 (by simp) <| by
    refine (hochschildCommBimoduleCochainComplex_X_ext_iff).2 ?_
    rw [hochschildCommBimoduleCochainComplex_d_apply, Iso.inv_hom_id_apply, map_zero,
      hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff]
    intro x y
    simp [D.leibniz, op_smul_eq_smul]

/-- The underlying cochain of the Hochschild `1`-cocycle of a derivation `D` is `D`, as a
multilinear map in one variable. -/
@[simp]
theorem hochschildCommBimoduleCochainComplexXIso_hom_iCycles_hochschildCommCocycle
    (D : Derivation k R M) :
    (hochschildCommBimoduleCochainComplexXIso k R M 1).hom
        ((hochschildCommBimoduleCochainComplex k R M).iCycles 1 D.hochschildCommCocycle) =
      MultilinearMap.ofSubsingleton (RingHom.id k) R M 0 D.toLinearMap := by
  rw [Derivation.hochschildCommCocycle, HomologicalComplex.iCycles_moduleCatCyclesMk,
    Iso.inv_hom_id_apply]

end Derivation

variable {k R M} in
/-- Restricting scalars and identifying sends the class of a Hochschild cocycle in `HHⁿ(R, M)`, as
an `R`-module, to its Hochschild cohomology class over `k`. -/
@[simp]
theorem hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_mk {n : ℕ}
    (ψ : hochschildCommBimoduleCocycles k R M n) :
    (hochschildCommBimoduleCohomologyRestrictScalarsIso k R M n).hom
        (hochschildCommBimoduleCohomology.mk k R M n ψ) =
      hochschildBimoduleCohomology.mk k R M n
        ⟨ψ, mem_hochschildCommBimoduleCocycles_iff.1 ψ.property⟩ := by
  obtain ⟨z, hz⟩ := exists_iCycles_hochschildCommBimoduleCochainComplex_eq ψ
  rw [hochschildCommBimoduleCohomology.mk_eq_homologyπ k R M ψ z hz,
    hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_homologyπ]
  exact congrArg _ (Subtype.ext hz)

section Coefficients

variable {k R M} {N : Type w} [AddCommGroup N] [Module k N] [Module R N] [Module Rᵐᵒᵖ N]
  [IsScalarTower k R N] [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R Rᵐᵒᵖ N]

/-- A bimodule homomorphism induces an `R`-linear map of Hochschild cochain complexes. -/
noncomputable def _root_.LinearMap.hochschildCommBimoduleCochainComplexMap (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) :
    hochschildCommBimoduleCochainComplex k R M ⟶ hochschildCommBimoduleCochainComplex k R N where
  f n := (hochschildCommBimoduleCochainComplexXIso k R M n).hom ≫ ModuleCat.ofHom
    (f.compMultilinearMapₗOfRestrictScalars k) ≫
    (hochschildCommBimoduleCochainComplexXIso k R N n).inv
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    apply (cancel_mono (hochschildCommBimoduleCochainComplexXIso k R N (i + 1)).hom).1
    simp only [Category.assoc]
    rw [hochschildCommBimoduleCochainComplex_d k R N i]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hochschildCommBimoduleCochainComplex_d_assoc k R M i]
    apply congrArg ((hochschildCommBimoduleCochainComplexXIso k R M i).hom ≫ ·)
    apply ModuleCat.hom_ext
    have h := (NonUnitalAlgHom.id k R).hochschildBimoduleCoboundary_comp_mapLinearMap
      (f.restrictScalars k) (fun a m ↦ f.map_smul a m) hr i
    have he (j : ℕ) : MultilinearMap.mapLinearMap
        (fun _ : Fin j ↦ (NonUnitalAlgHom.id k R).toLinearMap) (f.restrictScalars k) =
          (f.restrictScalars k).compMultilinearMapₗ k :=
      MultilinearMap.mapLinearMap_id_eq_compMultilinearMapₗ _
    rw [he, he] at h
    ext g : 1
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.compMultilinearMapₗOfRestrictScalars_apply, hochschildCommBimoduleCoboundary_apply]
    simpa only [LinearMap.comp_apply, LinearMap.compMultilinearMapₗ_apply] using
      LinearMap.congr_fun h g

/-- The coefficient map in degree `n` corresponds to `R`-linear postcomposition under the
term isomorphisms. -/
@[reassoc]
theorem _root_.LinearMap.hochschildCommBimoduleCochainComplexMap_f (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    (f.hochschildCommBimoduleCochainComplexMap hr).f n ≫
        (hochschildCommBimoduleCochainComplexXIso k R N n).hom =
      (hochschildCommBimoduleCochainComplexXIso k R M n).hom ≫
        ModuleCat.ofHom (f.compMultilinearMapₗOfRestrictScalars k) := by
  simp only [LinearMap.hochschildCommBimoduleCochainComplexMap, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Under the term identifications, the coefficient map is postcomposition in every arity. -/
@[simp]
theorem _root_.LinearMap.hochschildCommBimoduleCochainComplexMap_f_apply (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) {n : ℕ}
    (x : (hochschildCommBimoduleCochainComplex k R M).X n) :
    (hochschildCommBimoduleCochainComplexXIso k R N n).hom
        ((f.hochschildCommBimoduleCochainComplexMap hr).f n x) =
      (f.restrictScalars k).compMultilinearMap
        ((hochschildCommBimoduleCochainComplexXIso k R M n).hom x) := by
  rw [← ModuleCat.comp_apply, f.hochschildCommBimoduleCochainComplexMap_f hr n,
    ModuleCat.comp_apply, ModuleCat.ofHom_apply,
    LinearMap.compMultilinearMapₗOfRestrictScalars_apply]

/-- The map `HHⁿ(R, M) → HHⁿ(R, N)` of `R`-modules induced by a bimodule homomorphism `f` sends the
class of a cocycle `ψ` to the class of `f ∘ ψ`. -/
@[simp]
theorem _root_.LinearMap.homologyMap_hochschildCommBimoduleCochainComplexMap_mk (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) {n : ℕ}
    (ψ : hochschildCommBimoduleCocycles k R M n) :
    HomologicalComplex.homologyMap (f.hochschildCommBimoduleCochainComplexMap hr) n
        (hochschildCommBimoduleCohomology.mk k R M n ψ) =
      hochschildCommBimoduleCohomology.mk k R N n ⟨(f.restrictScalars k).compMultilinearMap ψ.val,
        f.compMultilinearMap_mem_hochschildCommBimoduleCocycles hr ψ.property⟩ := by
  obtain ⟨z, hz⟩ := exists_iCycles_hochschildCommBimoduleCochainComplex_eq ψ
  rw [hochschildCommBimoduleCohomology.mk_eq_homologyπ k R M ψ z hz,
    HomologicalComplex.moduleCat_homologyMap_homologyπ]
  refine (hochschildCommBimoduleCohomology.mk_eq_homologyπ k R N _ _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    LinearMap.hochschildCommBimoduleCochainComplexMap_f_apply, hz]

/-- The identity on coefficients induces the identity on the `R`-linear Hochschild cochain
complex. -/
@[simp]
theorem _root_.LinearMap.hochschildCommBimoduleCochainComplexMap_id :
    (LinearMap.id : M →ₗ[R] M).hochschildCommBimoduleCochainComplexMap (k := k) (fun _ _ ↦ rfl) =
      𝟙 (hochschildCommBimoduleCochainComplex k R M) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply hochschildCommBimoduleCochainComplex_X_ext_iff.2
  ext a
  simp only [HomologicalComplex.id_f, ModuleCat.id_apply]
  have h := (LinearMap.id : M →ₗ[R] M).hochschildCommBimoduleCochainComplexMap_f_apply
    (fun _ _ ↦ rfl) x
  rw [h, LinearMap.compMultilinearMap_apply, LinearMap.restrictScalars_apply,
    LinearMap.id_apply]

variable {P : Type w} [AddCommGroup P] [Module k P] [Module R P] [Module Rᵐᵒᵖ P]
  [IsScalarTower k R P] [IsScalarTower k Rᵐᵒᵖ P] [SMulCommClass R Rᵐᵒᵖ P]

/-- The `R`-linear maps of Hochschild cochain complexes compose. -/
theorem _root_.LinearMap.hochschildCommBimoduleCochainComplexMap_comp
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ (a : R) (m : M), f (op a • m) = op a • f m)
    (hg : ∀ (a : R) (m : N), g (op a • m) = op a • g m) :
    (g ∘ₗ f).hochschildCommBimoduleCochainComplexMap (k := k) (fun a m ↦ by simp [hf, hg]) =
      f.hochschildCommBimoduleCochainComplexMap hf ≫
        g.hochschildCommBimoduleCochainComplexMap hg := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  apply hochschildCommBimoduleCochainComplex_X_ext_iff.2
  ext a
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have h₁ := f.hochschildCommBimoduleCochainComplexMap_f_apply hf x
  have h₂ := g.hochschildCommBimoduleCochainComplexMap_f_apply hg
    ((f.hochschildCommBimoduleCochainComplexMap hf).f n x)
  have h₃ := (g ∘ₗ f).hochschildCommBimoduleCochainComplexMap_f_apply
    (fun a m ↦ by simp [hf, hg]) x
  rw [h₂, h₁, h₃]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.restrictScalars_apply,
    LinearMap.comp_apply]

/-- Restricting scalars of the coefficient cochain map recovers the classical coefficient map. -/
@[reassoc]
theorem _root_.LinearMap.hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_naturality
    (f : M →ₗ[R] N) (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).map
        (f.hochschildCommBimoduleCochainComplexMap hr) ≫
        (hochschildCommBimoduleCochainComplexRestrictScalarsIso k R N).hom =
      (hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).hom ≫
        (NonUnitalAlgHom.id k R).hochschildBimoduleCochainComplexMap (f.restrictScalars k)
          (fun a m ↦ f.map_smul a m) hr := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  apply (cancel_mono (hochschildBimoduleCochainComplexXIso k R N n).hom).1
  rw [Category.assoc, Category.assoc]
  -- The intertwining hypotheses use the identity algebra homomorphism, which is semireducible.
  erw [NonUnitalAlgHom.hochschildBimoduleCochainComplexMap_id_f]
  apply ConcreteCategory.hom_ext
  intro x
  -- The restricted module has the same underlying carrier as the original module.
  let y : (hochschildCommBimoduleCochainComplex k R M).X n := x
  have hM := hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_f_apply n
    ((hochschildCommBimoduleCochainComplexXIso k R M n).hom y)
  have hN := hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_f_apply n
    ((hochschildCommBimoduleCochainComplexXIso k R N n).hom
      ((f.hochschildCommBimoduleCochainComplexMap hr).f n y))
  simp only [Iso.hom_inv_id_apply] at hM hN
  -- Use semireducible transparency for the restricted carriers in these evaluations.
  erw [hN, f.hochschildCommBimoduleCochainComplexMap_f_apply hr y,
    ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.ofHom_apply ((f.restrictScalars k).compMultilinearMapₗ k),
    LinearMap.compMultilinearMapₗ_apply, hM]

/-- The restriction-of-scalars comparison on Hochschild cohomology is natural in the
coefficients. -/
@[reassoc]
theorem _root_.LinearMap.hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_naturality
    (f : M →ₗ[R] N) (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k R)).map
        (HomologicalComplex.homologyMap (f.hochschildCommBimoduleCochainComplexMap hr) n) ≫
        (hochschildCommBimoduleCohomologyRestrictScalarsIso k R N n).hom =
      (hochschildCommBimoduleCohomologyRestrictScalarsIso k R M n).hom ≫ ModuleCat.ofHom
        ((NonUnitalAlgHom.id k R).hochschildBimoduleCohomologyMap (f.restrictScalars k)
          (fun a m ↦ f.map_smul a m) hr n) := by
  -- Use semireducible transparency for the intertwining hypotheses of the classical map.
  erw [NonUnitalAlgHom.hochschildBimoduleCohomologyMap_def, ModuleCat.ofHom_hom]
  exact (Functor.map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv
    (ModuleCat.restrictScalars (algebraMap k R)) _ _ _ _
      (f.hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_naturality hr) n).trans
    (Category.assoc _ _ _).symm

end Coefficients

end TauCeti
