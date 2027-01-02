/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.HochschildHomology.Basic
public import TauCeti.RingTheory.HochschildHomology.Functoriality
import TauCeti.Algebra.Homology.HomologicalComplex.MapHomologyFunctorIso
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Hochschild chains of a commutative algebra as a complex of modules over the algebra

Let `R` be a commutative `k`-algebra and `M` an `R`-bimodule. The ring `R` acts on the Hochschild
chains `Cₙ(R, M) = M ⊗[k] R^{⊗n}` through the coefficient factor,
`r • (m ⊗ a₁ ⊗ ⋯ ⊗ aₙ) = (r m) ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. This is the map of chains induced by `r • ·` on
`M`, so every face, and hence the Hochschild boundary `b`, commutes with it: the zeroth face uses
`(r m) a₁ = r (m a₁)`, which holds because the two actions on `M` commute, and the last face uses
`aₙ (r m) = r (aₙ m)`, which holds because `R` is commutative. So the Hochschild chain complex of
`R` is a complex of `R`-modules, and Hochschild homology `HHₙ(R, M)` is an `R`-module. Restricting
scalars along `k → R` recovers the Hochschild chain complex and Hochschild homology over `k`.

For a noncommutative algebra the left action of `A` on the coefficients does not commute with `b`:
for `A = M = Mat₂(k)`, `b(E₁₁ E₁₂ ⊗ E₂₁) = E₁₁ - E₂₂` while `E₁₁ b(E₁₂ ⊗ E₂₁) = E₁₁`.

The `R`-module structure is the one through which the Hochschild chains of `R` pair with the
Hochschild cochains as complexes of `R`-modules, and in which the Hochschild–Kostant–Rosenberg
theorem identifies `HHₙ(R, R)` with the module of differential `n`-forms for smooth `R`.

## Main definitions

* `TauCeti.hochschildCommBoundary`: the Hochschild boundary of a commutative algebra, as an
  `R`-linear map.
* `TauCeti.hochschildCommChainComplex`: the Hochschild chain complex of a commutative algebra, as
  a complex of `R`-modules.
* `TauCeti.hochschildCommHomology`: Hochschild homology of a commutative algebra, as an
  `R`-module.
* `TauCeti.hochschildCommChainComplexRestrictScalarsIso`: restricting scalars along `k → R`
  recovers the Hochschild chain complex over `k`.
* `TauCeti.hochschildCommHomologyRestrictScalarsIso`: restricting scalars along `k → R` recovers
  Hochschild homology over `k`.
* `TauCeti.hochschildCommTmulCycle`: the Hochschild `1`-cycle `r₀ ⊗ r` of a commutative algebra.
* `LinearMap.hochschildCommChainComplexMap`: the `R`-linear chain map induced by a bimodule
  homomorphism.

## Main results

* `TauCeti.hochschildBoundary_smul`: the Hochschild boundary commutes with the action of `R` on
  the coefficients.
* `TauCeti.hochschildCommChainComplex_d_apply_eq_zero_iff`: a chain is a cycle over `R` exactly
  when it is a cycle over `k`.
* `TauCeti.exists_iCycles_hochschildChainComplex_eq`: every cycle over `R` is a cycle over `k`.
* `TauCeti.hochschildCommHomologyRestrictScalarsIso_hom_smul`: the action of `R` on Hochschild
  homology is induced by its action on the coefficients.
* `TauCeti.hochschildHomologyMap_hochschildCommHomologyRestrictScalarsIso_homologyπ`: the values
  of the maps induced on Hochschild homology, on classes of cycles over `R`.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
* V. Ginzburg, *Lectures on noncommutative geometry*, §9.2.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k R M : Type u) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
  [Module R M] [Module Rᵐᵒᵖ M] [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

variable {k R M} in
/-- The Hochschild boundary of a commutative algebra commutes with the action of the algebra on
the coefficients. -/
theorem hochschildBoundary_smul (n : ℕ) (r : R) (x : hochschildChains k R M (n + 1)) :
    hochschildBoundary k R M n (r • x) = r • hochschildBoundary k R M n x := by
  -- Acting by `r` on the coefficients is the map of chains induced by the identity of `R` and by
  -- `r • ·` on `M`. The latter commutes with the left action of `R` on `M`, used by the last face,
  -- because `R` is commutative, and with the right action, used by the zeroth face, because the
  -- two actions commute.
  have h (m : ℕ) : hochschildChainsMap (AlgHom.id k R) (DistribSMul.toLinearMap k M r) m =
      DistribSMul.toLinearMap k _ r :=
    hochschildChains_hom_ext fun _ _ ↦ by simp [TensorProduct.smul_tmul']
  simpa [h] using LinearMap.congr_fun (hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k R)
    (DistribSMul.toLinearMap k M r) (fun a m ↦ smul_comm r a m) (fun a m ↦ smul_comm r (op a) m)
    n) x

/-- The Hochschild boundary `b : Cₙ₊₁(R, M) → Cₙ(R, M)` of a commutative `k`-algebra `R`, as an
`R`-linear map for the action of `R` on the coefficients. -/
noncomputable def hochschildCommBoundary (n : ℕ) :
    hochschildChains k R M (n + 1) →ₗ[R] hochschildChains k R M n where
  toFun := hochschildBoundary k R M n
  map_add' := map_add _
  map_smul' := hochschildBoundary_smul n

variable {k R M} in
/-- The `R`-linear Hochschild boundary is the Hochschild boundary. -/
@[simp]
theorem hochschildCommBoundary_apply (n : ℕ) (x : hochschildChains k R M (n + 1)) :
    hochschildCommBoundary k R M n x = hochschildBoundary k R M n x :=
  (rfl)

/-- Restricting the scalars of the `R`-linear Hochschild boundary to `k` gives the Hochschild
boundary. -/
@[simp]
theorem restrictScalars_hochschildCommBoundary (n : ℕ) :
    (hochschildCommBoundary k R M n).restrictScalars k = hochschildBoundary k R M n :=
  (rfl)

/-- The Hochschild chain complex `C•(R, M)` of a commutative `k`-algebra `R` with coefficients in
an `R`-bimodule `M`, as a complex of `R`-modules: its term of degree `n` is `M ⊗[k] R^{⊗n}`, on
which `R` acts through `M`, and its differential is the Hochschild boundary. -/
-- Exposed so that its terms unfold to the chain modules in the statements below.
@[expose] noncomputable def hochschildCommChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (hochschildChains k R M n))
    (fun n ↦ ModuleCat.ofHom (hochschildCommBoundary k R M n))
    (fun n ↦ by ext x; simp)

/-- The term of degree `n` of the Hochschild chain complex of a commutative algebra is
`M ⊗[k] R^{⊗n}`, as an `R`-module. -/
@[simp]
theorem hochschildCommChainComplex_X (n : ℕ) :
    (hochschildCommChainComplex k R M).X n = ModuleCat.of R (hochschildChains k R M n) :=
  (rfl)

/-- The differential of the Hochschild chain complex of a commutative algebra is the `R`-linear
Hochschild boundary. -/
@[simp]
theorem hochschildCommChainComplex_d (n : ℕ) :
    (hochschildCommChainComplex k R M).d (n + 1) n =
      ModuleCat.ofHom (hochschildCommBoundary k R M n) :=
  ChainComplex.of_d (fun n ↦ ModuleCat.of R (hochschildChains k R M n))
    (fun n ↦ ModuleCat.ofHom (hochschildCommBoundary k R M n)) n

variable {k R M} in
/-- On elements, the differential of the Hochschild chain complex of a commutative algebra is the
Hochschild boundary. -/
theorem hochschildCommChainComplex_d_apply (n : ℕ) (x : hochschildChains k R M (n + 1)) :
    (hochschildCommChainComplex k R M).d (n + 1) n x = hochschildBoundary k R M n x := by
  rw [hochschildCommChainComplex_d]
  exact hochschildCommBoundary_apply n x

variable {k R M} in
/-- A chain is a cycle of the complex of `R`-modules exactly when it is a cycle over `k`. -/
theorem hochschildCommChainComplex_d_apply_eq_zero_iff {n m : ℕ} (c : hochschildChains k R M n) :
    (hochschildCommChainComplex k R M).d n m c = 0 ↔
      (hochschildChainComplex k R M).d n m c = 0 := by
  by_cases h : m + 1 = n
  · subst h
    rw [hochschildCommChainComplex_d_apply, hochschildChainComplex_d]
    -- Both sides now say that the boundary of `c` vanishes, in the terms of degree `m` of the
    -- complexes over `R` and over `k`, which have the same underlying additive group.
    exact Iff.rfl
  · rw [HomologicalComplex.shape _ _ _ h, HomologicalComplex.shape _ _ _ h]
    exact iff_of_true rfl rfl

/-- For a symmetric bimodule, such as the algebra itself, every Hochschild chain of degree zero or
one of a commutative algebra is a cycle. -/
theorem hochschildCommChainComplex_d_eq_zero_of_le_one [IsCentralScalar R M] {n : ℕ} (hn : n ≤ 1)
    (m : ℕ) : (hochschildCommChainComplex k R M).d n m = 0 := by
  by_cases h : m + 1 = n
  · obtain rfl : m = 0 := by omega
    obtain rfl := h
    refine ModuleCat.hom_ext <| LinearMap.ext fun c ↦ ?_
    exact (hochschildCommChainComplex_d_apply 0 c).trans
      (LinearMap.congr_fun (hochschildBoundary_zero_eq_zero k R M) c)
  · exact HomologicalComplex.shape _ _ _ h

/-- Restricting scalars along `k → R` turns the Hochschild chain complex of a commutative algebra,
a complex of `R`-modules, back into the Hochschild chain complex over `k`. Each component is the
identity of `M ⊗[k] R^{⊗n}`. -/
noncomputable def hochschildCommChainComplexRestrictScalarsIso :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).obj
        (hochschildCommChainComplex k R M) ≅
      hochschildChainComplex k R M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ModuleCat.restrictScalarsAlgebraMapIso (R := k) (S := R)
      (hochschildChains k R M n)) <| by
      rintro _ n rfl
      ext x
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Functor.mapHomologicalComplex_obj_d,
        hochschildCommChainComplex_d, hochschildChainComplex_d]
      -- Both composites send `x` to its Hochschild boundary, the components being identity
      -- functions. The evaluation lemma `ModuleCat.restrictScalarsAlgebraMapIso_hom_apply` is
      -- stated on the unrestricted carrier, so it does not rewrite here and is applied by `exact`.
      exact (congrArg (hochschildBoundary k R M n)
        (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R)
          (hochschildChains k R M (n + 1)) x)).trans
        (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R)
          (hochschildChains k R M n) (hochschildBoundary k R M n x)).symm

variable {k R M} in
/-- In each degree, the identification of the restricted Hochschild chain complex is the identity
of `M ⊗[k] R^{⊗n}`. -/
theorem hochschildCommChainComplexRestrictScalarsIso_hom_f_apply (n : ℕ)
    (x : hochschildChains k R M n) :
    (hochschildCommChainComplexRestrictScalarsIso k R M).hom.f n x = x :=
  ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := k) (S := R) _ x

variable {k R M} in
/-- In each degree, the inverse identification of the restricted Hochschild chain complex is the
identity of `M ⊗[k] R^{⊗n}`. -/
theorem hochschildCommChainComplexRestrictScalarsIso_inv_f_apply (n : ℕ)
    (x : hochschildChains k R M n) :
    (hochschildCommChainComplexRestrictScalarsIso k R M).inv.f n x = x :=
  ModuleCat.restrictScalarsAlgebraMapIso_inv_apply (R := k) (S := R) _ x

/-- Hochschild homology `HHₙ(R, M)` of a commutative `k`-algebra `R` with coefficients in an
`R`-bimodule `M`, as an `R`-module: the homology of the Hochschild chain complex of `R`-modules.
Its restriction of scalars to `k` is `HHₙ(R, M)`
(`TauCeti.hochschildCommHomologyRestrictScalarsIso`). -/
noncomputable abbrev hochschildCommHomology (n : ℕ) : ModuleCat.{u} R :=
  (hochschildCommChainComplex k R M).homology n

/-- Restricting scalars along `k → R` turns Hochschild homology of a commutative algebra, an
`R`-module, back into Hochschild homology over `k`. Restriction of scalars is exact, so it commutes
with homology, and it carries the Hochschild chain complex of `R`-modules to the one over `k`. -/
noncomputable def hochschildCommHomologyRestrictScalarsIso (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k R)).obj (hochschildCommHomology k R M n) ≅
      hochschildHomology k R M n :=
  ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplexCompHomologyFunctorIso
      _ n).symm.app (hochschildCommChainComplex k R M) ≪≫
    HomologicalComplex.homologyMapIso (hochschildCommChainComplexRestrictScalarsIso k R M) n

variable {k R M} in
/-- Every cycle of the Hochschild chain complex of `R`-modules is, as a chain, a cycle of the
Hochschild chain complex over `k`. -/
theorem exists_iCycles_hochschildChainComplex_eq {n : ℕ}
    (z : (hochschildCommChainComplex k R M).cycles n) :
    ∃ w : (hochschildChainComplex k R M).cycles n,
      (hochschildChainComplex k R M).iCycles n w =
        (hochschildCommChainComplex k R M).iCycles n z :=
  ⟨(hochschildChainComplex k R M).moduleCatCyclesMk _ _ rfl
    ((hochschildCommChainComplex_d_apply_eq_zero_iff _).1
      ((hochschildCommChainComplex k R M).moduleCat_d_iCycles_apply n _ z)),
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _⟩

variable {k R M} in
/-- Restricting scalars and identifying sends the class in `HHₙ(R, M)`, as an `R`-module, of a
cycle of the Hochschild chain complex of `R`-modules to the class in `HHₙ(R, M)` over `k` of the
same chain. -/
theorem hochschildCommHomologyRestrictScalarsIso_hom_homologyπ {n : ℕ}
    (z : (hochschildCommChainComplex k R M).cycles n) (w : (hochschildChainComplex k R M).cycles n)
    (h : (hochschildChainComplex k R M).iCycles n w =
      (hochschildCommChainComplex k R M).iCycles n z) :
    (hochschildCommHomologyRestrictScalarsIso k R M n).hom
        ((hochschildCommChainComplex k R M).homologyπ n z) =
      (hochschildChainComplex k R M).homologyπ n w :=
  HomologicalComplex.homologyMap_restrictScalars_homologyπ _ _ _ n z w
    (h.trans (hochschildCommChainComplexRestrictScalarsIso_hom_f_apply n _).symm)

section Functoriality

variable {k R M}
variable {S N : Type u} [CommRing S] [Algebra k S] [AddCommGroup N] [Module k N] [Module S N]
  [Module Sᵐᵒᵖ N] [IsScalarTower k S N] [IsScalarTower k Sᵐᵒᵖ N] [SMulCommClass S Sᵐᵒᵖ N]
  (φ : R →ₐ[k] S) (f : M →ₗ[k] N)

/-- The map of Hochschild chains induced by a homomorphism `φ : R → S` of commutative algebras and
a compatible map of the coefficients sends the underlying chain of a cycle over `R` to the
underlying chain of a cycle over `S`. -/
theorem exists_iCycles_eq_hochschildChainsMap
    (hl : ∀ (a : R) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op (φ a) • f m) {n : ℕ}
    (z : (hochschildCommChainComplex k R M).cycles n) :
    ∃ w : (hochschildCommChainComplex k S N).cycles n,
      (hochschildCommChainComplex k S N).iCycles n w =
        hochschildChainsMap φ f n ((hochschildCommChainComplex k R M).iCycles n z) := by
  let F := hochschildChainComplexMap φ f hl hr
  have hz := (hochschildCommChainComplex_d_apply_eq_zero_iff _).1
    ((hochschildCommChainComplex k R M).moduleCat_d_iCycles_apply n
      ((ComplexShape.down ℕ).next n) z)
  exact ⟨_, (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ rfl
    ((hochschildCommChainComplex_d_apply_eq_zero_iff _).2
      (F.d_apply_eq_zero_of_d_apply_eq_zero n _ _ hz))).trans
        (LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ f hl hr n) _)⟩

/-- The map induced on Hochschild homology by a homomorphism `φ : R → S` of commutative algebras and
a compatible map of the coefficients sends the class of a cycle `z` over `R` to the class of any
cycle `w` over `S` whose underlying chain is the image of that of `z`. The induced map is defined on
Hochschild homology over `k`, where both classes are read through
`TauCeti.hochschildCommHomologyRestrictScalarsIso`. -/
theorem hochschildHomologyMap_hochschildCommHomologyRestrictScalarsIso_homologyπ
    (hl : ∀ (a : R) (m : M), f (a • m) = φ a • f m)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op (φ a) • f m) {n : ℕ}
    (z : (hochschildCommChainComplex k R M).cycles n)
    (w : (hochschildCommChainComplex k S N).cycles n)
    (h : (hochschildCommChainComplex k S N).iCycles n w =
      hochschildChainsMap φ f n ((hochschildCommChainComplex k R M).iCycles n z)) :
    hochschildHomologyMap φ f hl hr n ((hochschildCommHomologyRestrictScalarsIso k R M n).hom
        ((hochschildCommChainComplex k R M).homologyπ n z)) =
      (hochschildCommHomologyRestrictScalarsIso k S N n).hom
        ((hochschildCommChainComplex k S N).homologyπ n w) := by
  obtain ⟨z', hz'⟩ := exists_iCycles_hochschildChainComplex_eq z
  rw [hochschildCommHomologyRestrictScalarsIso_hom_homologyπ z z' hz',
    hochschildHomologyMap_homologyπ]
  refine (hochschildCommHomologyRestrictScalarsIso_hom_homologyπ w _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hz', h]
  exact LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ f hl hr n) _

/-- `hochschildCommHomologyRestrictScalarsIso` is additive. This is `map_add`, stated for the
addition of `hochschildCommHomology k R M n`: the source of the isomorphism is a restriction of
scalars, whose carrier agrees with that module only by unfolding, so that `map_add` does not rewrite
a sum of classes. -/
@[simp]
theorem hochschildCommHomologyRestrictScalarsIso_hom_add {n : ℕ}
    (x y : hochschildCommHomology k R M n) :
    (hochschildCommHomologyRestrictScalarsIso k R M n).hom (x + y) =
      (hochschildCommHomologyRestrictScalarsIso k R M n).hom x +
        (hochschildCommHomologyRestrictScalarsIso k R M n).hom y :=
  map_add _ x y

/-- `hochschildCommHomologyRestrictScalarsIso` sends zero to zero. This is `map_zero`, stated for
the zero of `hochschildCommHomology k R M n`, for the same reason as
`TauCeti.hochschildCommHomologyRestrictScalarsIso_hom_add`. -/
@[simp]
theorem hochschildCommHomologyRestrictScalarsIso_hom_zero {n : ℕ} :
    (hochschildCommHomologyRestrictScalarsIso k R M n).hom (0 : hochschildCommHomology k R M n) =
      0 :=
  map_zero _

/-- The action of `r : R` on `HHₙ(R, M)` is the map induced by the action of `r` on the
coefficients. -/
theorem hochschildCommHomologyRestrictScalarsIso_hom_smul {n : ℕ} (r : R)
    (x : hochschildCommHomology k R M n) :
    (hochschildCommHomologyRestrictScalarsIso k R M n).hom.hom (r • x) =
      hochschildHomologyMap (AlgHom.id k R) (DistribSMul.toLinearMap k M r)
        (fun a m ↦ smul_comm r a m) (fun a m ↦ smul_comm r (op a) m) n
          ((hochschildCommHomologyRestrictScalarsIso k R M n).hom.hom x) := by
  obtain ⟨z, rfl⟩ := (hochschildCommChainComplex k R M).moduleCat_homologyπ_surjective n x
  rw [← map_smul]
  refine (hochschildHomologyMap_hochschildCommHomologyRestrictScalarsIso_homologyπ (AlgHom.id k R)
    (DistribSMul.toLinearMap k M r) _ _ z (r • z) ?_).symm
  rw [map_smul]
  exact (hochschildChainsMap_id_distribSMulToLinearMap_apply _ _).symm

end Functoriality

variable {R} in
/-- The Hochschild chain `r₀ ⊗ r` of degree one of a commutative algebra, as a cycle of the
Hochschild chain complex of `R`-modules: its boundary `r₀ r - r r₀` vanishes. -/
noncomputable def hochschildCommTmulCycle (r₀ r : R) :
    (hochschildCommChainComplex k R R).cycles 1 :=
  (hochschildCommChainComplex k R R).moduleCatCyclesMk (r₀ ⊗ₜ tprod k ![r]) 0 (by simp) <| by
    rw [hochschildCommChainComplex_d_eq_zero_of_le_one k R R le_rfl]
    rfl

variable {k R} in
/-- The underlying chain of the cycle `hochschildCommTmulCycle k r₀ r` is `r₀ ⊗ r`. -/
@[simp]
theorem iCycles_hochschildCommTmulCycle (r₀ r : R) :
    (hochschildCommChainComplex k R R).iCycles 1 (hochschildCommTmulCycle k r₀ r) =
      r₀ ⊗ₜ tprod k ![r] :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

section Coefficients

variable {k R M} {N : Type u} [AddCommGroup N] [Module k N] [Module R N] [Module Rᵐᵒᵖ N]
  [IsScalarTower k R N] [IsScalarTower k Rᵐᵒᵖ N] [SMulCommClass R Rᵐᵒᵖ N]

/-- A bimodule homomorphism induces an `R`-linear map of Hochschild chain complexes. -/
noncomputable def _root_.LinearMap.hochschildCommChainComplexMap (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) :
    hochschildCommChainComplex k R M ⟶ hochschildCommChainComplex k R N :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom
    (TensorProduct.AlgebraTensorModule.rTensor k (⨂[k]^n R) f)) fun n ↦ by
    rw [hochschildCommChainComplex_d, hochschildCommChainComplex_d]
    apply ModuleCat.hom_ext
    have h := hochschildBoundary_comp_hochschildChainsMap (AlgHom.id k R)
      (f.restrictScalars k) (fun a m ↦ f.map_smul a m) hr n
    rw [hochschildChainsMap_id_eq_rTensor, hochschildChainsMap_id_eq_rTensor] at h
    refine LinearMap.ext fun x ↦ ?_
    -- The component types of the complex only unfold at semireducible transparency, so
    -- the bundled-morphism evaluation lemmas cannot rewrite the original goal.
    change hochschildCommBoundary k R N n
        (TensorProduct.AlgebraTensorModule.rTensor k (⨂[k]^(n + 1) R) f x) =
      TensorProduct.AlgebraTensorModule.rTensor k (⨂[k]^n R) f
        (hochschildCommBoundary k R M n x)
    simp only [hochschildCommBoundary_apply, TensorProduct.AlgebraTensorModule.coe_rTensor]
    exact LinearMap.congr_fun h x

/-- The coefficient map induces its tensor product with the identity in each degree. -/
@[simp]
theorem _root_.LinearMap.hochschildCommChainComplexMap_f (f : M →ₗ[R] N)
    (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    (f.hochschildCommChainComplexMap hr).f n = ModuleCat.ofHom
      (TensorProduct.AlgebraTensorModule.rTensor k (⨂[k]^n R) f) :=
  (rfl)

/-- The identity on coefficients induces the identity on the `R`-linear Hochschild complex. -/
@[simp]
theorem _root_.LinearMap.hochschildCommChainComplexMap_id :
    (LinearMap.id : M →ₗ[R] M).hochschildCommChainComplexMap (k := k) (fun _ _ ↦ rfl) =
      𝟙 (hochschildCommChainComplex k R M) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [LinearMap.hochschildCommChainComplexMap_f,
    TensorProduct.AlgebraTensorModule.rTensor_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

variable {P : Type u} [AddCommGroup P] [Module k P] [Module R P] [Module Rᵐᵒᵖ P]
  [IsScalarTower k R P] [IsScalarTower k Rᵐᵒᵖ P] [SMulCommClass R Rᵐᵒᵖ P]

/-- The `R`-linear maps of Hochschild chain complexes compose. -/
theorem _root_.LinearMap.hochschildCommChainComplexMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : ∀ (a : R) (m : M), f (op a • m) = op a • f m)
    (hg : ∀ (a : R) (m : N), g (op a • m) = op a • g m) :
    (g ∘ₗ f).hochschildCommChainComplexMap (k := k) (fun a m ↦ by simp [hf, hg]) =
      f.hochschildCommChainComplexMap hf ≫ g.hochschildCommChainComplexMap hg := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [LinearMap.hochschildCommChainComplexMap_f,
    TensorProduct.AlgebraTensorModule.rTensor_comp, HomologicalComplex.comp_f]
  exact ModuleCat.ofHom_comp _ _

/-- Restricting scalars of the coefficient chain map recovers the classical coefficient map. -/
@[reassoc]
theorem _root_.LinearMap.hochschildCommChainComplexRestrictScalarsIso_hom_naturality
    (f : M →ₗ[R] N) (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) :
    ((ModuleCat.restrictScalars (algebraMap k R)).mapHomologicalComplex _).map
        (f.hochschildCommChainComplexMap hr) ≫
        (hochschildCommChainComplexRestrictScalarsIso k R N).hom =
      (hochschildCommChainComplexRestrictScalarsIso k R M).hom ≫
        hochschildChainComplexMap (AlgHom.id k R) (f.restrictScalars k)
          (fun a m ↦ f.map_smul a m) hr := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, Functor.mapHomologicalComplex_map_f,
    LinearMap.hochschildCommChainComplexMap_f]
  -- The comparison acts as the identity on the underlying tensors. Apply this fact directly
  -- since the carrier of a restriction of scalars does not simplify to the unrestricted carrier.
  refine (hochschildCommChainComplexRestrictScalarsIso_hom_f_apply n _).trans ?_
  refine (ModuleCat.restrictScalars.map_apply _ _ x).trans ?_
  -- The component types of the complex only unfold at semireducible transparency.
  erw [ModuleCat.ofHom_apply]
  rw [TensorProduct.AlgebraTensorModule.coe_rTensor]
  have h := hochschildChainComplexMap_id_f_hom
    (f.restrictScalars k) (fun a m ↦ f.map_smul a m) hr n
  exact (LinearMap.congr_fun h x).symm.trans
    (congrArg _ (hochschildCommChainComplexRestrictScalarsIso_hom_f_apply n x).symm)

/-- The restriction-of-scalars comparison on Hochschild homology is natural in the coefficients. -/
@[reassoc]
theorem _root_.LinearMap.hochschildCommHomologyRestrictScalarsIso_hom_naturality
    (f : M →ₗ[R] N) (hr : ∀ (a : R) (m : M), f (op a • m) = op a • f m) (n : ℕ) :
    (ModuleCat.restrictScalars (algebraMap k R)).map
        (HomologicalComplex.homologyMap (f.hochschildCommChainComplexMap hr) n) ≫
        (hochschildCommHomologyRestrictScalarsIso k R N n).hom =
      (hochschildCommHomologyRestrictScalarsIso k R M n).hom ≫ ModuleCat.ofHom
        (hochschildHomologyMap (AlgHom.id k R) (f.restrictScalars k)
          (fun a m ↦ f.map_smul a m) hr n) := by
  -- Use semireducible transparency for the intertwining hypotheses of the classical map.
  erw [hochschildHomologyMap_def, ModuleCat.ofHom_hom]
  exact (Functor.map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv
    (ModuleCat.restrictScalars (algebraMap k R)) _ _ _ _
      (f.hochschildCommChainComplexRestrictScalarsIso_hom_naturality hr) n).trans
    (Category.assoc _ _ _).symm

end Coefficients

end TauCeti
