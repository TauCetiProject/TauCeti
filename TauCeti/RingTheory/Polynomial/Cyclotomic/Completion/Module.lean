/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Module.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module
import TauCeti.Algebra.Polynomial.Module.Regular

/-!
# The cyclotomic completion of a polynomial module

For an `R`-module `M` and a set `S` of orders, Habiro's cyclotomic completion of the polynomial
module `M[q] = PolynomialModule R M` is the inverse limit
`M[q]^S = lim_{f ∈ cycloIndex R S} M[q]/f M[q]`
over the products `f` of cyclotomic polynomials of orders in `S`
(`TauCeti.CycloCompletionModule R S M`). It is the polynomial-family limit module
`TauCeti.PolyFamilyLimitModule` along the index family of the cyclotomic completion
`R[q]^S = TauCeti.CycloCompletion R S`. So it is an `R[q]^S`-module whose action commutes with
every projection, and the projections `TauCeti.PolyFamilyLimitModule.proj`, the polynomial map
`TauCeti.PolyFamilyLimitModule.of`, extensionality and the universal property of that limit apply
to it directly.

It carries the inverse-limit topology of that limit, for which it is complete and Hausdorff and the
action of `R[q]^S` is continuous. The submodules `f M[q]^S` form a neighborhood basis of `0`, and
the image of `M[q]` is dense. A family in `M[q]^S` is summable exactly when, for every index `f`,
all but finitely many of its members vanish modulo `f`
(`TauCeti.PolyFamilyLimitModule.summable_iff_forall_eventually_proj_eq_zero`).

The main result is the completed kernel theorem `TauCeti.CycloCompletionModule.ker_proj`: the
kernel of the projection `M[q]^S → M[q]/f M[q]` is `f M[q]^S`. It holds for every `R`-module `M`,
with no torsion-freeness assumption, because every index is monic and a monic polynomial acts
injectively on every polynomial module (`PolynomialModule.isSMulRegular_of_monic`). It is the case
of the kernel theorem `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular` for the products of
cyclotomic polynomials, which form a monoid of monic polynomials.

For `M = R`, the scalar-module comparison `TauCeti.CycloCompletionModule.scalarEquiv` identifies
the completion of `R[q]` with the ring completion `R[q]^S`, linearly over `R[q]^S`. It sends the
image of a vector of `R[q]` to the image of the same polynomial. At the index `f` it is the inverse
of the identification `LinearEquiv.quotientSMulTopEquiv` of `R[q]/(f)` with the quotient of the
polynomial module `R[q]` by `f`.

The completion is zero when `M` is zero, and when `S` contains no positive order.

The completion is functorial in `M` and in `S`. An `R`-linear map `φ : M → M'` induces an
`R[q]^S`-linear map `M[q]^S → M'[q]^S`, which applies `φ` to every coefficient at each finite level.
For `T ⊆ S`, order restriction `M[q]^S → M[q]^T` forgets the coordinates at the indices of `S`
that are not indices of `T`; it is semilinear over the restriction `R[q]^S → R[q]^T` of the
completed rings, `TauCeti.CycloCompletion.restrict`. Both send identities to identities, respect
composites, and commute with each other.

## Main definitions

* `TauCeti.CycloCompletionModule R S M`: the completion `M[q]^S`.
* `TauCeti.CycloCompletionModule.map φ`: the map `M[q]^S → M'[q]^S` induced by an `R`-linear map
  `φ : M → M'`.
* `TauCeti.CycloCompletionModule.restrict hTS`: order restriction `M[q]^S → M[q]^T` for `T ⊆ S`.

## Main results

* `TauCeti.CycloCompletionModule.scalarEquiv`, `TauCeti.CycloCompletionModule.scalarEquiv_of`,
  `TauCeti.CycloCompletionModule.proj_scalarEquiv`: for `M = R`, the scalar-module comparison of
  `M[q]^S` with the ring completion `R[q]^S`. It sends the image of a vector of `R[q]` to the image
  of the same polynomial, and is coordinatewise the identification of the quotient of `R[q]` by `f`
  with `R[q]/(f)`.
* `TauCeti.CycloCompletionModule.ker_proj`, `TauCeti.CycloCompletionModule.proj_eq_zero_iff`: the
  completed kernel theorem.
* `TauCeti.CycloCompletionModule.hasBasis_nhds_zero_span_smul_top`: the submodules `f M[q]^S` form a
  neighborhood basis of `0`.
* `TauCeti.CycloCompletionModule.denseRange_of`: the image of `M[q]` is dense.
* `TauCeti.CycloCompletionModule.summable_factorialPoly_smul`: every factorial series
  `∑ P_n • c n` converges, for coefficients `c n` in any `R[q]`-module.
* `TauCeti.CycloCompletionModule.subsingleton_of_subset_zero`: without positive orders the
  completion is zero.
* `TauCeti.CycloCompletionModule.map_id`, `TauCeti.CycloCompletionModule.map_comp`,
  `TauCeti.CycloCompletionModule.map_map`: functoriality in the module.
* `TauCeti.CycloCompletionModule.restrict_rfl_apply`,
  `TauCeti.CycloCompletionModule.restrict_restrict`: functoriality in the order set.
* `TauCeti.CycloCompletionModule.restrict_map`: restriction commutes with induced maps.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.3.
-/

public section

noncomputable section

open Polynomial
open scoped Topology

namespace TauCeti

variable (R : Type*) [CommRing R] (S : Set ℕ) (M : Type*) [AddCommGroup M] [Module R M]

/-- Habiro's completion `M[q]^S = lim_f M[q]/f M[q]` of the polynomial module
`M[q] = PolynomialModule R M`, over the products `f` of cyclotomic polynomials of orders in `S`. -/
abbrev CycloCompletionModule : Type _ :=
  PolyFamilyLimitModule (fun f : cycloIndex R S ↦ (f : R[X])) (PolynomialModule R M)

namespace CycloCompletionModule

open PolyFamilyLimitModule

variable {R S M}

/-- **Completed kernel theorem.** The kernel of the projection `M[q]^S → M[q]/f M[q]` is
`f M[q]^S`. -/
theorem ker_proj (f : cycloIndex R S) :
    LinearMap.ker (proj f) =
      Ideal.span {(f : R[X])} • (⊤ : Submodule R[X] (CycloCompletionModule R S M)) :=
  ker_proj_of_isSMulRegular (fun g ↦ ⟨f * g, Submonoid.coe_mul _ f g⟩)
    (PolynomialModule.isSMulRegular_of_monic (monic_of_mem_cycloIndex f.property))

/-- An element of `M[q]^S` projects to zero modulo the index `f` exactly when it is `f` times an
element of `M[q]^S`. -/
theorem proj_eq_zero_iff (f : cycloIndex R S) (x : CycloCompletionModule R S M) :
    proj f x = 0 ↔ ∃ y, (f : R[X]) • y = x :=
  proj_eq_zero_iff_of_isSMulRegular (fun g ↦ ⟨f * g, Submonoid.coe_mul _ f g⟩)
    (PolynomialModule.isSMulRegular_of_monic (monic_of_mem_cycloIndex f.property)) x

/-- The submodules `f M[q]^S`, for the indices `f`, form a neighborhood basis of `0` in `M[q]^S`. -/
theorem hasBasis_nhds_zero_span_smul_top :
    (𝓝 (0 : CycloCompletionModule R S M)).HasBasis (fun _ : cycloIndex R S ↦ True)
      fun f ↦ (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] (CycloCompletionModule R S M)) := by
  simpa only [ker_proj] using
    hasBasis_nhds_zero (N := PolynomialModule R M) (cycloIndex.directed_dvd (R := R) (S := S))

/-- The image of the polynomial module `M[q]` is dense in `M[q]^S`. -/
theorem denseRange_of :
    DenseRange (of (fun f : cycloIndex R S ↦ (f : R[X])) (PolynomialModule R M)) :=
  PolyFamilyLimitModule.denseRange_of (cycloIndex.directed_dvd (R := R) (S := S))

/-- The factorial terms `P_n • c n` of any sequence `c` in an `R[q]`-module `N` are summable in the
cyclotomic completion `lim_f N/fN`: modulo each index only finitely many of them are nonzero. For
`N = PolynomialModule R M` this completion is `M[q]^S`. -/
theorem summable_factorialPoly_smul {N : Type*} [AddCommGroup N] [Module R[X] N] (c : ℕ → N) :
    Summable fun n ↦ of (fun f : cycloIndex R S ↦ (f : R[X])) N (factorialPoly R n • c n) := by
  refine summable_of_forall_eventually_dvd (fun f ↦ ?_) c
  obtain ⟨m, hm⟩ := exists_dvd_factorialPoly f.property
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  exact hm.trans (factorialPoly_dvd_factorialPoly hn)

/-- Without positive orders, `M[q]^S` is zero: it is a module over the zero ring `R[q]^S`. -/
theorem subsingleton_of_subset_zero (hS : S ⊆ {0}) : Subsingleton (CycloCompletionModule R S M) :=
  have := CycloCompletion.subsingleton_of_subset_zero (R := R) hS
  Module.subsingleton (CycloCompletion R S) _

instance : Subsingleton (CycloCompletionModule R ∅ M) :=
  subsingleton_of_subset_zero (Set.empty_subset _)

instance : Subsingleton (CycloCompletionModule R {0} M) :=
  subsingleton_of_subset_zero subset_rfl

/-! ### Induced maps -/

section Map

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The map `M[q]^S → M'[q]^S` induced by an `R`-linear map `φ : M → M'`, linear over `R[q]^S`. Its
coordinate at an index `f` is the map `M[q]/f M[q] → M'[q]/f M'[q]` induced by applying `φ` to
every coefficient. -/
noncomputable def map (φ : M →ₗ[R] M') :
    CycloCompletionModule R S M →ₗ[CycloCompletion R S] CycloCompletionModule R S M' :=
  PolyFamilyLimitModule.map _ (PolynomialModule.mapLinear φ)

/-- The induced map is the map of polynomial-family limits induced by applying `φ` to every
coefficient. -/
theorem map_def (φ : M →ₗ[R] M') :
    map (S := S) φ = PolyFamilyLimitModule.map _ (PolynomialModule.mapLinear φ) :=
  (rfl)

/-- The coordinate at an index `f` of the induced map is the map `M[q]/f M[q] → M'[q]/f M'[q]`
induced by `φ`. -/
@[simp]
theorem proj_map (φ : M →ₗ[R] M') (f : cycloIndex R S) (x : CycloCompletionModule R S M) :
    proj f (map φ x) = Submodule.mapQ _ _ (PolynomialModule.mapLinear φ)
      (Submodule.smul_top_le_comap_smul_top _ _) (proj f x) :=
  PolyFamilyLimitModule.proj_map _ f x

/-- The induced map extends the map `M[q] → M'[q]` that applies `φ` to every coefficient. -/
@[simp]
theorem map_of (φ : M →ₗ[R] M') (v : PolynomialModule R M) :
    map (S := S) φ (of _ _ v) = of _ _ (PolynomialModule.map R φ v) := by
  rw [map, PolyFamilyLimitModule.map_of, PolynomialModule.mapLinear_apply]

/-- The identity of `M` induces the identity of `M[q]^S`. -/
@[simp]
theorem map_id : map (S := S) (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  rw [map, PolynomialModule.mapLinear_id, PolyFamilyLimitModule.map_id]

/-- A composite induces the composite of the induced maps. -/
theorem map_comp (ψ : M' →ₗ[R] M'') (φ : M →ₗ[R] M') :
    map (S := S) (ψ.comp φ) = (map ψ).comp (map φ) := by
  rw [map, map, map, PolynomialModule.mapLinear_comp, PolyFamilyLimitModule.map_comp]

/-- `map_comp`, evaluated at an element. -/
@[simp]
theorem map_map (ψ : M' →ₗ[R] M'') (φ : M →ₗ[R] M') (x : CycloCompletionModule R S M) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  rw [map_comp, LinearMap.comp_apply]

end Map

/-! ### Order restriction -/

section Restrict

variable {T U : Set ℕ}

/-- Order restriction `M[q]^S → M[q]^T` for `T ⊆ S`, forgetting the coordinates at the indices of
`S` that are not indices of `T`. It is semilinear over the restriction `R[q]^S → R[q]^T` of the
completed rings, `TauCeti.CycloCompletion.restrict`. -/
noncomputable def restrict (hTS : T ⊆ S) :
    CycloCompletionModule R S M →ₛₗ[(CycloCompletion.restrict R hTS :
      CycloCompletion R S →+* CycloCompletion R T)] CycloCompletionModule R T M where
  -- The index `f` of `T` is sent to the index `⟨f, _⟩` of `S` rather than to its image under
  -- `Submonoid.inclusion`, so that the two quotients modulo `f` agree up to reducible unfolding.
  toFun := liftCompatLinearMap (g := fun f : cycloIndex R T ↦ (f : R[X]))
    (fun f ↦ proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      ⟨(f : R[X]), cycloIndex_mono hTS f.property⟩)
    fun f f' h ↦ LinearMap.ext (factor_proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      (i := ⟨(f : R[X]), cycloIndex_mono hTS f.property⟩)
      (j := ⟨(f' : R[X]), cycloIndex_mono hTS f'.property⟩) h)
  map_add' := map_add _
  map_smul' a x := ext fun ⟨f, hf⟩ ↦ by
    simp only [proj_liftCompatLinearMap, proj_smul, AlgHom.coe_toRingHom]
    rw [CycloCompletion.proj_mk_restrict]

/-- The coordinate of the restriction at an index `f` of `T` is the coordinate at `f` as an index of
`S`. -/
@[simp]
theorem proj_restrict (hTS : T ⊆ S) (f : cycloIndex R T) (x : CycloCompletionModule R S M) :
    proj f (restrict hTS x) = proj ⟨(f : R[X]), cycloIndex_mono hTS f.property⟩ x := by
  simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, proj_liftCompatLinearMap]

/-- Restriction extends the identity of `M[q]`. -/
@[simp]
theorem restrict_of (hTS : T ⊆ S) (v : PolynomialModule R M) :
    restrict hTS (of _ _ v : CycloCompletionModule R S M) = of _ _ v :=
  ext fun f ↦ by rw [proj_restrict, proj_of, proj_of]

/-- Restriction from `S` to itself is the identity. -/
@[simp]
theorem restrict_rfl_apply (x : CycloCompletionModule R S M) :
    restrict (Set.Subset.rfl : S ⊆ S) x = x :=
  ext fun f ↦ by rw [proj_restrict]

/-- Restrictions compose. -/
@[simp]
theorem restrict_restrict (hUT : U ⊆ T) (hTS : T ⊆ S) (x : CycloCompletionModule R S M) :
    restrict hUT (restrict hTS x) = restrict (hUT.trans hTS) x :=
  ext fun f ↦ by rw [proj_restrict, proj_restrict, proj_restrict]

/-- Restriction commutes with induced maps. -/
@[simp]
theorem restrict_map {M' : Type*} [AddCommGroup M'] [Module R M'] (hTS : T ⊆ S)
    (φ : M →ₗ[R] M') (x : CycloCompletionModule R S M) :
    restrict hTS (map φ x) = map φ (restrict hTS x) :=
  ext fun f ↦ by rw [proj_restrict, proj_map, proj_map, proj_restrict]

end Restrict

end CycloCompletionModule

/-! ### The scalar-module comparison -/

namespace CycloCompletionModule

open PolyFamilyLimitModule

variable {R S}

/-- **Scalar-module comparison.** For `M = R`, the completion `M[q]^S` of the polynomial module
`R[q]` is the ring completion `R[q]^S`, linearly over `R[q]^S`. -/
noncomputable def scalarEquiv :
    CycloCompletionModule R S R ≃ₗ[CycloCompletion R S] CycloCompletion R S :=
  PolynomialModule.equivPolynomialSelf.symm.polyFamilyLimitModuleEquiv.symm

/-- The scalar-module comparison is the inverse of the identification of the limit ring with the
limit for the rank-one module `PolynomialModule R R`. -/
theorem scalarEquiv_def :
    scalarEquiv (R := R) (S := S) =
      PolynomialModule.equivPolynomialSelf.symm.polyFamilyLimitModuleEquiv.symm :=
  (rfl)

/-- The comparison sends the image of a vector `v` of `R[q]` to the image of `v` as a
polynomial. -/
@[simp]
theorem scalarEquiv_of (v : PolynomialModule R R) :
    scalarEquiv (of _ _ v : CycloCompletionModule R S R) =
      CycloCompletion.fromPoly R S (PolynomialModule.equivPolynomialSelf v) := by
  rw [scalarEquiv, LinearEquiv.polyFamilyLimitModuleEquiv_symm_of, LinearEquiv.symm_symm]

/-- The inverse comparison sends the image of a polynomial `p` to the image of `p` as a vector of
`R[q]`. -/
@[simp]
theorem scalarEquiv_symm_fromPoly (p : R[X]) :
    scalarEquiv.symm (CycloCompletion.fromPoly R S p) =
      (of _ _ (PolynomialModule.equivPolynomialSelf.symm p) : CycloCompletionModule R S R) := by
  rw [scalarEquiv, LinearEquiv.symm_symm, LinearEquiv.polyFamilyLimitModuleEquiv_fromPoly]

/-- The inverse comparison sends `a` to `a` acting on the image of the constant vector `1`. -/
theorem scalarEquiv_symm_apply (a : CycloCompletion R S) :
    scalarEquiv.symm a = a • of _ _ (PolynomialModule.single R 0 1) := by
  have h1 :
      PolynomialModule.equivPolynomialSelf.symm (1 : R[X]) = PolynomialModule.single R 0 1 := by
    simp [LinearEquiv.symm_apply_eq]
  rw [scalarEquiv, LinearEquiv.symm_symm, LinearEquiv.polyFamilyLimitModuleEquiv_apply, h1]

/-- The coordinate at `f` of the inverse image of `a` is the image of the coordinate of `a` under
the identification of `R[q]/(f)` with the quotient of the polynomial module `R[q]` by `f`. -/
@[simp]
theorem proj_scalarEquiv_symm (f : cycloIndex R S) (a : CycloCompletion R S) :
    proj f (scalarEquiv.symm a) =
      PolynomialModule.equivPolynomialSelf.symm.quotientSMulTopEquiv (f : R[X])
        (PolyFamilyLimit.proj f a) := by
  rw [scalarEquiv, LinearEquiv.symm_symm, LinearEquiv.proj_polyFamilyLimitModuleEquiv]

/-- The coordinate at `f` of the image of `x` is the inverse image of the coordinate of `x` under
the identification of `R[q]/(f)` with the quotient of the polynomial module `R[q]` by `f`. -/
@[simp]
theorem proj_scalarEquiv (f : cycloIndex R S) (x : CycloCompletionModule R S R) :
    PolyFamilyLimit.proj f (scalarEquiv x) =
      (PolynomialModule.equivPolynomialSelf.symm.quotientSMulTopEquiv (f : R[X])).symm
        (proj f x) := by
  rw [scalarEquiv, LinearEquiv.proj_polyFamilyLimitModuleEquiv_symm]

end CycloCompletionModule

end TauCeti
