/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.Multilinear.ScalarTower
public import TauCeti.RingTheory.HochschildCohomology.Bimodule
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Hochschild cochains of a commutative algebra as a complex of modules over the algebra

Let `R` be a commutative `k`-algebra and `M` an `R`-bimodule. The ring `R` acts on the Hochschild
cochains `Cⁿ(R, M)`, the `k`-multilinear maps `Rⁿ → M`, through the left action on their values,
`(r • ψ)(a₁, …, aₙ) = r ψ(a₁, …, aₙ)`. Every coface, and hence the Hochschild coboundary `δ`,
commutes with this action: the zeroth coface uses `a₁ (r m) = r (a₁ m)`, which holds because `R` is
commutative, and the last coface uses `(r m) aₙ = r (m aₙ)`, which holds because the two actions
on `M` commute. So the Hochschild cochain complex of `R` is a complex of `R`-modules, and Hochschild
cohomology `HHⁿ(R, M)` is an `R`-module. Restricting scalars along `k → R` recovers the Hochschild
cochain complex and Hochschild cohomology over `k`.

In degree one the `R`-module structure on cochains is the pointwise one on `k`-linear maps
`R → M`, so on the degree-one cocycles, the derivations, it is the pointwise `R`-module structure
of derivations.

The `R`-module structure is the one through which the Hochschild cochains of `R` with
coefficients in a symmetric bimodule `M` are the `R`-linear duals of the Hochschild chains of `R`,
and in which the Hochschild–Kostant–Rosenberg theorem identifies `HHⁿ(R, M)` with
`Hom_R(Ωⁿ_{R/k}, M)` for smooth `R`.

## Main definitions

* `TauCeti.hochschildCommBimoduleCoboundary`: the Hochschild coboundary of a commutative algebra,
  as an `R`-linear map.
* `TauCeti.hochschildCommBimoduleCochainComplex`: the Hochschild cochain complex of a commutative
  algebra, as a complex of `R`-modules.
* `TauCeti.hochschildCommBimoduleCohomology`: Hochschild cohomology of a commutative algebra, as an
  `R`-module.
* `TauCeti.hochschildCommBimoduleCochainComplexRestrictScalarsIso`: restricting scalars along
  `k → R` recovers the Hochschild cochain complex over `k`.
* `TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso`: restricting scalars along `k → R`
  recovers Hochschild cohomology over `k`.

## Main results

* `TauCeti.hochschildBimoduleCoface_smul`, `TauCeti.hochschildBimoduleCoboundary_smul`: the cofaces
  and the Hochschild coboundary commute with the action of `R` on values.
* `TauCeti.hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_homologyπ`: the identification
  of cohomology sends the class of a cycle to the Hochschild cohomology class of the same cocycle.

## References

* J.-L. Loday, *Cyclic Homology*, §1.5.
* V. Ginzburg, *Lectures on noncommutative geometry*, §9.2.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe u v w

variable (k : Type u) (R : Type v) (M : Type w) [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [IsScalarTower k R M]
  [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

variable {k R M} in
/-- The cofaces of the Hochschild cochains of a commutative algebra commute with the action of the
algebra on values. -/
theorem hochschildBimoduleCoface_smul {n : ℕ} (i : Fin (n + 2)) (r : R)
    (ψ : (Fin n → R) →ₘₗ[k] M) :
    hochschildBimoduleCoface k R M i (r • ψ) = r • hochschildBimoduleCoface k R M i ψ := by
  ext a
  induction i using Fin.cases with
  | zero => simp [smul_comm (a 0) r]
  | succ i =>
    induction i using Fin.lastCases with
    | last => simp [Fin.succ_last, smul_comm r (op (a (Fin.last n)))]
    | cast j => simp

variable {k R M} in
/-- The Hochschild coboundary of a commutative algebra commutes with the action of the algebra on
values. -/
theorem hochschildBimoduleCoboundary_smul (n : ℕ) (r : R) (ψ : (Fin n → R) →ₘₗ[k] M) :
    hochschildBimoduleCoboundary k R M n (r • ψ) = r • hochschildBimoduleCoboundary k R M n ψ := by
  simp only [hochschildBimoduleCoboundary_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply,
    hochschildBimoduleCoface_smul, Finset.smul_sum, smul_comm r]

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

/-- The Hochschild cochain complex `C^•(R, M)` of a commutative `k`-algebra `R` with coefficients
in an `R`-bimodule `M`, as a complex of `R`-modules: its term of degree `n` is the module of
`k`-multilinear maps `Rⁿ → M`, on which `R` acts through `M`, and its differential is the
Hochschild coboundary. -/
-- Exposed so that its terms unfold to the cochain modules in the statements below.
@[expose] noncomputable def hochschildCommBimoduleCochainComplex :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R ((Fin n → R) →ₘₗ[k] M))
    (fun n ↦ ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n))
    (fun n ↦ by ext ψ : 2; simp)

/-- The term of degree `n` of the Hochschild cochain complex of a commutative algebra is the
module of `k`-multilinear maps `Rⁿ → M`, as an `R`-module. -/
@[simp]
theorem hochschildCommBimoduleCochainComplex_X (n : ℕ) :
    (hochschildCommBimoduleCochainComplex k R M).X n =
      ModuleCat.of R ((Fin n → R) →ₘₗ[k] M) :=
  (rfl)

/-- The differential of the Hochschild cochain complex of a commutative algebra is the `R`-linear
Hochschild coboundary. -/
@[simp]
theorem hochschildCommBimoduleCochainComplex_d (n : ℕ) :
    (hochschildCommBimoduleCochainComplex k R M).d n (n + 1) =
      ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n) :=
  CochainComplex.of_d (fun n ↦ ModuleCat.of R ((Fin n → R) →ₘₗ[k] M))
    (fun n ↦ ModuleCat.ofHom (hochschildCommBimoduleCoboundary k R M n)) n

/-- Restricting scalars along `k → R` turns the Hochschild cochain complex of a commutative
algebra, a complex of `R`-modules, back into the Hochschild cochain complex over `k`. Each
component is the identity of the module of `k`-multilinear maps `Rⁿ → M`. -/
noncomputable def hochschildCommBimoduleCochainComplexRestrictScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).obj
        (hochschildCommBimoduleCochainComplex k R M) ≅
      hochschildBimoduleCochainComplex k R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R) ((Fin n → R) →ₘₗ[k] M) ≪≫
      (hochschildBimoduleCochainComplexXIso k R M n).symm) <| by
      rintro n _ rfl
      rw [Functor.mapHomologicalComplex_obj_d, hochschildCommBimoduleCochainComplex_d]
      ext ψ
      refine (hochschildBimoduleCochainComplex_X_ext_iff (R := k) (A := R) (M := M)).2 ?_
      -- Each component, read through `hochschildBimoduleCochainComplexXIso`, is the identity
      -- function. Its evaluation lemma `ModuleCat.restrictScalarsAlgebraMapIso_hom_apply` is stated
      -- on the unrestricted carrier, so it does not rewrite here and is applied by `exact`.
      have e (m : ℕ) (φ : (Fin m → R) →ₘₗ[k] M) :
          (hochschildBimoduleCochainComplexXIso k R M m).hom
            ((hochschildBimoduleCochainComplexXIso k R M m).inv
              ((ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
                ((Fin m → R) →ₘₗ[k] M)).hom φ)) = φ :=
        (Iso.inv_hom_id_apply _ _).trans
          (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ φ)
      -- Both composites send `ψ` to its Hochschild coboundary.
      exact ((hochschildBimoduleCochainComplex_d_apply k R M n _).trans
        (congrArg (hochschildBimoduleCoboundary k R M n) (e n ψ))).trans
          (e (n + 1) (hochschildBimoduleCoboundary k R M n ψ)).symm

variable {k R M} in
/-- In each degree, the identification of the restricted Hochschild cochain complex is the
identification `hochschildBimoduleCochainComplexXIso` of the term of the Hochschild cochain
complex over `k` with the module of cochains. -/
theorem hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_f_apply
    (n : ℕ) (ψ : (Fin n → R) →ₘₗ[k] M) :
    (hochschildBimoduleCochainComplexXIso k R M n).hom
        ((hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).hom.f n ψ) = ψ :=
  (congrArg (hochschildBimoduleCochainComplexXIso k R M n).hom
    (congrArg (hochschildBimoduleCochainComplexXIso k R M n).inv
      (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R)
        ((Fin n → R) →ₘₗ[k] M) ψ))).trans
    ((hochschildBimoduleCochainComplexXIso k R M n).inv_hom_id_apply ψ)

variable {k R M} in
/-- In each degree, the inverse identification of the restricted Hochschild cochain complex is the
inverse of the identification `hochschildBimoduleCochainComplexXIso` of the term of the Hochschild
cochain complex over `k` with the module of cochains. -/
theorem hochschildCommBimoduleCochainComplexRestrictScalarsIso_inv_f_apply (n : ℕ)
    (ψ : (Fin n → R) →ₘₗ[k] M) :
    (hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).inv.f n
        ((hochschildBimoduleCochainComplexXIso k R M n).inv ψ) = ψ :=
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
    (hochschildCommBimoduleCochainComplex k R M).iCycles n z ∈
      hochschildBimoduleCocycles k R M n := by
  have h := (hochschildCommBimoduleCochainComplex k R M).moduleCat_d_iCycles_apply n (n + 1) z
  rw [hochschildCommBimoduleCochainComplex_d] at h
  exact mem_hochschildBimoduleCocycles_iff.2 h

variable {k R M} in
/-- Restricting scalars and identifying sends the class in `HHⁿ(R, M)`, as an `R`-module, of a
cycle of the Hochschild cochain complex of `R`-modules to the Hochschild cohomology class over `k`
of the same cocycle. -/
theorem hochschildCommBimoduleCohomologyRestrictScalarsIso_hom_homologyπ {n : ℕ}
    (z : (hochschildCommBimoduleCochainComplex k R M).cycles n) :
    (hochschildCommBimoduleCohomologyRestrictScalarsIso k R M n).hom
        ((hochschildCommBimoduleCochainComplex k R M).homologyπ n z) =
      hochschildBimoduleCohomology.mk k R M n
        ⟨_, hochschildCommBimoduleCochainComplex_iCycles_mem z⟩ := by
  let K := hochschildBimoduleCochainComplex k R M
  let x := (hochschildCommBimoduleCochainComplexRestrictScalarsIso k R M).hom.f n
    ((hochschildCommBimoduleCochainComplex k R M).iCycles n z)
  have hψ : (hochschildBimoduleCochainComplexXIso k R M n).hom x =
      (hochschildCommBimoduleCochainComplex k R M).iCycles n z :=
    hochschildCommBimoduleCochainComplexRestrictScalarsIso_hom_f_apply n _
  -- The cocycle, as a cycle of the Hochschild cochain complex over `k`.
  have hx : K.d n (n + 1) x = 0 := (hochschildBimoduleCochainComplex_d_eq_zero_iff x).2 <| by
    rw [hψ]
    exact hochschildCommBimoduleCochainComplex_iCycles_mem z
  let w := K.moduleCatCyclesMk x (n + 1) (CochainComplex.next ℕ n) hx
  have hw : K.iCycles n w = x := by simp [w]
  rw [hochschildBimoduleCohomology.mk_eq_homologyπ k R M _ w (by rw [hw, hψ])]
  exact HomologicalComplex.homologyMap_restrictScalars_homologyπ _ _ _ n z w hw

end TauCeti
