/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.LinearAlgebra.Pi.Telescope
public import TauCeti.Order.Directed
public import TauCeti.RingTheory.AdjoinRoot.Module
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Basic
-- Proof-only: summability in a complete nonarchimedean group.
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
import TauCeti.Topology.Algebra.OpenMapping.Complete
import TauCeti.Topology.Discrete

/-!
# Inverse limits of module quotients along a family of polynomials

For a family of polynomials `g : ι → R[X]` over a ring `R` and an `R[X]`-module `N`, the
*polynomial-family limit* of `N` is the `R[X]`-module
`TauCeti.PolyFamilyLimitModule g N = lim_i N/(g i)N` of families `x i ∈ N/(g i)N` that are
compatible with every reduction map: whenever `g i ∣ g j`, reducing `x j` modulo `g i` gives
`x i`. The compatible-family construction, the projections, the universal property and the residue
map follow those of the polynomial-family limit of rings `TauCeti.PolyFamilyLimit g`, in
`TauCeti.RingTheory.Polynomial.FamilyLimit.Basic`.

When `R` is commutative, the limit ring `TauCeti.PolyFamilyLimit g = lim_i R[X]/(g i)` acts on
`lim_i N/(g i)N` coordinatewise: each `R[X]/(g i)` acts on `N/(g i)N`. This action extends that
of `R[X]` through `TauCeti.PolyFamilyLimit.fromPoly`. An `R[X]`-linear equivalence `e : R[X] ≃ N`
identifies the limit ring with `lim_i N/(g i)N`, sending `a` to `a • of g N (e 1)`: at the index
`i`, a residue in `R[X]/(g i)` goes to its action on the class of `e 1` in `N/(g i)N`.

An `R[X]`-linear map `φ : N → N'` induces maps `N/(g i)N → N'/(g i)N'` that commute with the
reductions, hence a map `lim_i N/(g i)N → lim_i N'/(g i)N'`. It is linear over the limit ring,
sends identities to identities and composites to composites.

A directed family and a family mutually cofinal with it for divisibility give isomorphic limits, by
the topological isomorphism induced by the identity of `N`
(`TauCeti.PolyFamilyLimitModule.cofinalEquiv`), as for the limits of rings.

For an `R`-module `M`, Mathlib's polynomial module `M[q] = PolynomialModule R M` and the family of
products of cyclotomic polynomials of orders in a set `S`, this is Habiro's completion `M[q]^S` of
the polynomial module, `TauCeti.CycloCompletionModule R S M`.

The limit carries the inverse-limit topology, induced from the product of the discrete quotients
`N/(g i)N`. For it the limit is a complete Hausdorff topological additive group, the projections are
locally constant, and the action of the limit ring is continuous. The finite intersections of the
kernels of the projections form a basis of neighborhoods of `0`. As these kernels are submodules
over `R[X]` and over the limit ring, the topology is linear over both, and the limit is a
nonarchimedean group. So a family in the limit is summable exactly when, for every index `i`, all
but finitely many of its members vanish modulo `g i`. When the family is directed for
divisibility, the kernels of the single projections already form such a basis, and the image of
`N` is dense.

## Main definitions

* `TauCeti.polyFamilyModuleCompat g N`: the submodule of compatible families in `∏ i, N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule g N`: the limit `lim_i N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.proj i`: the projection to `N/(g i)N`.
* `TauCeti.PolyFamilyLimitModule.liftCompatLinearMap`: the linear map induced by a compatible
  family of linear maps into the quotients.
* `TauCeti.PolyFamilyLimitModule.of g N`: the map `N → lim_i N/(g i)N` sending an element to its
  family of residues.
* `TauCeti.PolyFamilyLimitModule.projOfDvd`: the reduction to `N/(p)N` for a polynomial `p`
  dividing some member of the family; for a directed family it reduces any coordinate `x i` with
  `p ∣ g i` (`TauCeti.PolyFamilyLimitModule.projOfDvd_eq`).
* `TauCeti.PolyFamilyLimitModule.instTopologicalSpace g N`: the inverse-limit topology, induced from
  the product of the discrete quotients `N/(g i)N`.
* For a commutative ring `R`, the `TauCeti.PolyFamilyLimit g`-module structure on
  `TauCeti.PolyFamilyLimitModule g N`, built from the action of `AdjoinRoot (g i) = R[X]/(g i)` on
  `N/(g i)N`.
* `LinearEquiv.polyFamilyLimitModuleEquiv e`: the identification of the limit ring with
  `lim_i N/(g i)N` induced by a linear equivalence `e : R[X] ≃ N`.
* `TauCeti.PolyFamilyLimitModule.projSemilinearMap i`: the projection to `N/(g i)N`, semilinear
  over the projection `TauCeti.PolyFamilyLimit.proj i` of the limit ring.
* `TauCeti.PolyFamilyLimitModule.map g φ`: the map of limits induced by an `R[X]`-linear map `φ`,
  linear over `TauCeti.PolyFamilyLimit g`.
* `TauCeti.PolyFamilyLimitModule.reduce`: the map of limits induced by the identity of `N`, from a
  directed family to a family that it dominates.
* `TauCeti.PolyFamilyLimitModule.cofinalEquiv`: the topological isomorphism between the limits along
  a directed family and a family mutually cofinal with it.

## Main results

* `TauCeti.PolyFamilyLimitModule.ext`: an element is determined by its projections.
* `TauCeti.PolyFamilyLimitModule.factor_proj`: the transition equation of the projections.
* `TauCeti.PolyFamilyLimitModule.proj_liftCompatLinearMap`,
  `TauCeti.PolyFamilyLimitModule.liftCompatLinearMap_unique`: the universal property of the
  inverse limit.
* `TauCeti.PolyFamilyLimitModule.proj_surjective`: every projection is surjective.
* `TauCeti.isClosed_polyFamilyModuleCompat`: the compatible families are closed in the product of
  the discrete quotients, so the limit is complete.
* `TauCeti.PolyFamilyLimitModule.isLocallyConstant_proj`,
  `TauCeti.PolyFamilyLimitModule.continuous_iff`: the projections are locally constant, and a map
  into the limit is continuous exactly when its coordinates are locally constant.
* `TauCeti.PolyFamilyLimitModule.hasBasis_nhds_zero_iInf_ker`: the finite intersections of the
  kernels of the projections form a basis of neighborhoods of `0`.
* `TauCeti.PolyFamilyLimitModule.summable_iff_forall_eventually_proj_eq_zero`: a family is summable
  exactly when, for every index `i`, all but finitely many of its members vanish modulo `g i`.
* `TauCeti.PolyFamilyLimitModule.summable_of_forall_eventually_dvd`: the images of the products
  `p a • c a` are summable when, for every index `i`, all but finitely many of the `p a` are
  multiples of `g i`.
* `TauCeti.PolyFamilyLimitModule.hasBasis_nhds`, `TauCeti.PolyFamilyLimitModule.hasBasis_nhds_zero`:
  for a directed family, the elements that agree with `x` at one index form a basis of
  neighborhoods of `x`.
* `TauCeti.PolyFamilyLimitModule.denseRange_of`: for a directed family, the image of `N` is dense.
* `TauCeti.PolyFamilyLimitModule.proj_smul`: the polynomial-family limit acts coordinatewise.
  Likewise for the residues modulo a divisor of a member of the family
  (`TauCeti.PolyFamilyLimitModule.projOfDvd_smul`).
* `TauCeti.PolyFamilyLimitModule.fromPoly_smul`: its action extends that of `R[X]`.
* `LinearEquiv.polyFamilyLimitModuleEquiv_fromPoly`, `LinearEquiv.proj_polyFamilyLimitModuleEquiv`,
  `LinearEquiv.proj_polyFamilyLimitModuleEquiv_symm`: the identification induced by `e` sends the
  image of a polynomial `p` to the image of `e p`. At the index `i` it is the identification
  `LinearEquiv.quotientSMulTopEquiv` of `R[X]/(g i)` with `N/(g i)N`, under which a residue acts on
  the class of `e 1` in `N/(g i)N`.
* `LinearEquiv.projOfDvd_polyFamilyLimitModuleEquiv`: likewise for the residues modulo a divisor `p`
  of a member of the family.
* `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular`,
  `TauCeti.PolyFamilyLimitModule.proj_eq_zero_iff_of_isSMulRegular`,
  `TauCeti.PolyFamilyLimitModule.exists_of_add_smul_eq`: if `g i` acts injectively on `N` and every
  product `g i * g j` is a member of the family, the kernel of the projection to `N/(g i)N` is `g i`
  times the limit, and every element of the limit comes from `N` modulo `g i` times the limit.
* `TauCeti.PolyFamilyLimitModule.isSMulRegular_of_isSMulRegular`,
  `TauCeti.PolyFamilyLimitModule.exists_smul_eq_of_of_eq_zero`: if `g i` acts injectively on `N` and
  every product `g i * g j` divides a member of the family, `g i` acts injectively on the limit and
  surjectively on the kernel of the map from `N` to the limit.
* `TauCeti.PolyFamilyLimitModule.injective_quotSMulTop_map_of`: the map from `N` to the limit is
  injective modulo every `g i`. So if `g i` acts injectively on the limit, it acts injectively on
  the cokernel of this map (`TauCeti.isSMulRegular_quotient_range_of_injective_quotSMulTop_map`).
* `TauCeti.PolyFamilyLimitModule.bijective_seqTelescope`: a telescope map that is bijective on every
  quotient `N/(g i)N` is bijective on the limit.
* `TauCeti.PolyFamilyLimitModule.proj_map`, `TauCeti.PolyFamilyLimitModule.map_of`,
  `TauCeti.PolyFamilyLimitModule.map_id`, `TauCeti.PolyFamilyLimitModule.map_comp`: the coordinates
  of the induced map, its compatibility with `TauCeti.PolyFamilyLimitModule.of`, and functoriality.
  `TauCeti.PolyFamilyLimitModule.projOfDvd_map` gives its residues modulo a divisor of a member of
  the family.
* `TauCeti.PolyFamilyLimitModule.continuous_map`: the induced map is continuous.
* `TauCeti.PolyFamilyLimitModule.map_zero`, `TauCeti.PolyFamilyLimitModule.map_add`,
  `TauCeti.PolyFamilyLimitModule.map_sum`: the induced map is additive in the linear map.
* `TauCeti.PolyFamilyLimitModule.map_surjective`: for a directed family with a countable cofinal
  subfamily, a surjective linear map induces a surjective map of limits.
* `TauCeti.PolyFamilyLimitModule.proj_reduce`, `TauCeti.PolyFamilyLimitModule.reduce_of`,
  `TauCeti.PolyFamilyLimitModule.reduce_smul`, `TauCeti.PolyFamilyLimitModule.reduce_map`: the
  coordinates of the comparison map, its compatibility with `TauCeti.PolyFamilyLimitModule.of` and
  with the actions of the limit rings, and its naturality in the module.
* `TauCeti.PolyFamilyLimitModule.of_bijective_of_forall_smul_eq_zero`: for a directed family, a
  module killed by a member of the family is its own limit.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.3.
-/

public section

open Filter Polynomial
open scoped Topology

namespace TauCeti

variable {R : Type*} {ι : Type*}

section Ring

variable [Ring R] (g : ι → R[X]) (N : Type*) [AddCommGroup N] [Module R[X] N]

/-- The compatible families in `∏ i, N/(g i)N`: those `x` for which, whenever `g i ∣ g j`, the
reduction from the quotient by `g j` to the quotient by `g i` sends `x j` to `x i`. -/
def polyFamilyModuleCompat :
    Submodule R[X] (∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) where
  carrier := {x | ∀ (i j : ι) (h : g i ∣ g j),
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) (x j) = x i}
  add_mem' hx hy i j h := by simp only [Pi.add_apply, map_add, hx i j h, hy i j h]
  zero_mem' i j h := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c x hx i j h := by simp only [Pi.smul_apply, map_smul, hx i j h]

variable {g N} in
/-- A family of residues is compatible exactly when, for `g i ∣ g j`, reducing its coordinate at
`j` modulo `g i` gives its coordinate at `i`. -/
theorem mem_polyFamilyModuleCompat {x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)} :
    x ∈ polyFamilyModuleCompat g N ↔ ∀ (i j : ι) (h : g i ∣ g j),
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) (x j) = x i :=
  Iff.rfl

/-- The compatible families form a closed subset of the product of the discrete quotients
`N/(g i)N`. -/
theorem isClosed_polyFamilyModuleCompat :
    @IsClosed (∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))
      (@Pi.topologicalSpace ι (fun i ↦ N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) fun _ ↦ ⊥)
      (polyFamilyModuleCompat g N : Set (∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))) := by
  let _ : ∀ i, TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) :=
    fun _ ↦ discreteTopology_bot _
  have hset :
      (polyFamilyModuleCompat g N : Set (∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))) =
        ⋂ (i : ι) (j : ι) (h : g i ∣ g j), {x | Submodule.factor
          (Submodule.ideal_span_singleton_smul_le_of_dvd h ⊤) (x j) = x i} := by
    ext x
    simp [mem_polyFamilyModuleCompat]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply j)) (continuous_apply i)

/-- The polynomial-family limit `lim_i N/(g i)N` of an `R[X]`-module `N`: the module of families
of residues compatible with the reductions along divisibility in the family `g`. -/
abbrev PolyFamilyLimitModule := ↥(polyFamilyModuleCompat g N)

namespace PolyFamilyLimitModule

variable {g N}

/-- The projection `lim_i N/(g i)N → N/(g i)N` to the coordinate indexed by `i`. -/
noncomputable def proj (i : ι) :
    PolyFamilyLimitModule g N →ₗ[R[X]] N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N) :=
  (LinearMap.proj i).comp (polyFamilyModuleCompat g N).subtype

/-- The projection to `N/(g i)N` takes the coordinate at `i` of the underlying family. -/
theorem proj_apply (i : ι) (x : PolyFamilyLimitModule g N) :
    proj i x = (x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) i :=
  (rfl)

/-- The projection of a compatible family, viewed in the limit, is its coordinate. -/
@[simp]
theorem proj_mk (i : ι) (x : ∀ i, N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))
    (hx : x ∈ polyFamilyModuleCompat g N) :
    proj i (⟨x, hx⟩ : PolyFamilyLimitModule g N) = x i :=
  (rfl)

/-- The transition equation: for `g i ∣ g j`, reducing the coordinate at `j` modulo `g i` gives
the coordinate at `i`. -/
@[simp]
theorem factor_proj {i j : ι} (hij : g i ∣ g j) (x : PolyFamilyLimitModule g N) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤) (proj j x) =
      proj i x := by
  rw [proj_apply, proj_apply]
  exact mem_polyFamilyModuleCompat.mp x.property i j hij

/-- `factor_proj` as an equality of linear maps out of the limit. -/
@[simp]
theorem factor_comp_proj {i j : ι} (hij : g i ∣ g j) :
    (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤)).comp (proj j) =
      proj (g := g) (N := N) i :=
  LinearMap.ext (factor_proj hij)

/-- An element of the limit is determined by its projections. -/
@[ext]
theorem ext {x y : PolyFamilyLimitModule g N} (hxy : ∀ i, proj i x = proj i y) : x = y :=
  Subtype.ext <| funext fun i ↦ by simpa only [proj_apply] using hxy i

section liftCompatLinearMap

variable {P : Type*} [AddCommMonoid P] [Module R[X] P]
  {φ : ∀ i, P →ₗ[R[X]] N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)}

/-- The universal property of the inverse limit: a family of linear maps `P → N/(g i)N`
compatible with the reductions induces a linear map into the limit. -/
noncomputable def liftCompatLinearMap
    (φ : ∀ i, P →ₗ[R[X]] N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))
    (hφ : ∀ (i j : ι) (hij : g i ∣ g j),
      (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤)).comp (φ j) =
        φ i) :
    P →ₗ[R[X]] PolyFamilyLimitModule g N :=
  (LinearMap.pi φ).codRestrict _ fun p ↦
    mem_polyFamilyModuleCompat.mpr fun i j hij ↦ by
      simpa using LinearMap.congr_fun (hφ i j hij) p

/-- The coordinate at `i` of the induced map is `φ i`. -/
@[simp]
theorem proj_liftCompatLinearMap (hφ) (i : ι) (p : P) :
    proj i (liftCompatLinearMap φ hφ p) = φ i p := by
  simp [proj_apply, liftCompatLinearMap]

/-- `proj_liftCompatLinearMap` as an equality of linear maps. -/
theorem proj_comp_liftCompatLinearMap (hφ) (i : ι) :
    (proj i).comp (liftCompatLinearMap φ hφ) = φ i :=
  LinearMap.ext (proj_liftCompatLinearMap hφ i)

/-- Two linear maps into the limit agree when all their projections agree. -/
theorem linearMap_ext {ψ₁ ψ₂ : P →ₗ[R[X]] PolyFamilyLimitModule g N}
    (hψ : ∀ i, (proj i).comp ψ₁ = (proj i).comp ψ₂) : ψ₁ = ψ₂ :=
  LinearMap.ext fun p ↦ ext fun i ↦ LinearMap.congr_fun (hψ i) p

/-- The induced map is the only linear map with the given projections. -/
theorem liftCompatLinearMap_unique (hφ) (ψ : P →ₗ[R[X]] PolyFamilyLimitModule g N)
    (hψ : ∀ i, (proj i).comp ψ = φ i) : ψ = liftCompatLinearMap φ hφ :=
  linearMap_ext fun i ↦ by rw [hψ, proj_comp_liftCompatLinearMap]

end liftCompatLinearMap

variable (g N) in
/-- The map `N → lim_i N/(g i)N` sending an element to its family of residues, induced by the
quotient maps `N → N/(g i)N`. -/
noncomputable def of : N →ₗ[R[X]] PolyFamilyLimitModule g N :=
  liftCompatLinearMap (fun i ↦ (Ideal.span {g i} • ⊤ : Submodule R[X] N).mkQ) fun _ _ hij ↦
    Submodule.factor_comp_mk (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤)

/-- The projection to `N/(g i)N` of the image of `n` is the residue of `n`. -/
@[simp]
theorem proj_of (i : ι) (n : N) :
    proj i (of g N n) = Submodule.Quotient.mk (p := Ideal.span {g i} • ⊤) n := by
  simp [of]

/-- Every projection is surjective: a residue is the projection of the image of any element
representing it. -/
theorem proj_surjective (i : ι) : Function.Surjective (proj (g := g) (N := N) i) := fun y ↦ by
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨of g N n, proj_of i n⟩

/-! ### Reduction from a dominating coordinate -/

/-- For a directed family, reducing a coordinate `x i` modulo a divisor `p ∣ g i` does not depend
on the choice of `i`. -/
theorem factor_comp_proj_eq (hg : Directed (· ∣ ·) g) {p : R[X]} {i i' : ι}
    (hi : p ∣ g i) (hi' : p ∣ g i') :
    (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤)).comp
        (proj (g := g) (N := N) i) =
      (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi' ⊤)).comp (proj i') := by
  obtain ⟨j, hij, hi'j⟩ := hg i i'
  rw [← factor_comp_proj hij, ← factor_comp_proj hi'j, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, Submodule.factor_comp, Submodule.factor_comp]

/-- For a polynomial `p` dividing some `g i`, the reduction `lim_i N/(g i)N → N/(p)N` of the
coordinate at a chosen such `i`. When `g` is directed, every such `i` gives the same map
(`TauCeti.PolyFamilyLimitModule.projOfDvd_eq`). -/
noncomputable def projOfDvd {p : R[X]} (hp : ∃ i, p ∣ g i) :
    PolyFamilyLimitModule g N →ₗ[R[X]] N ⧸ (Ideal.span {p} • ⊤ : Submodule R[X] N) :=
  (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hp.choose_spec ⊤)).comp
    (proj hp.choose)

/-- `projOfDvd` reduces the coordinate at the chosen index, for any family. -/
theorem projOfDvd_def {p : R[X]} (hp : ∃ i, p ∣ g i) :
    projOfDvd (N := N) hp =
      (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hp.choose_spec ⊤)).comp
        (proj hp.choose) :=
  (rfl)

/-- `projOfDvd` reduces the coordinate at any `i` with `p ∣ g i`. -/
theorem projOfDvd_eq (hg : Directed (· ∣ ·) g) {p : R[X]} {i : ι} (hi : p ∣ g i) :
    projOfDvd (N := N) ⟨i, hi⟩ =
      (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤)).comp (proj i) :=
  have hp : ∃ j, p ∣ g j := ⟨i, hi⟩
  factor_comp_proj_eq hg hp.choose_spec hi

/-- `projOfDvd_eq`, evaluated at an element. -/
theorem projOfDvd_apply (hg : Directed (· ∣ ·) g) {p : R[X]} {i : ι} (hi : p ∣ g i)
    (x : PolyFamilyLimitModule g N) :
    projOfDvd ⟨i, hi⟩ x =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤) (proj i x) := by
  rw [projOfDvd_eq hg hi, LinearMap.comp_apply]

/-- On a member of the family, `projOfDvd` is the projection. -/
@[simp]
theorem projOfDvd_self (i : ι) : projOfDvd (N := N) ⟨i, dvd_refl (g i)⟩ = proj i :=
  have hp : ∃ j, g i ∣ g j := ⟨i, dvd_refl (g i)⟩
  factor_comp_proj hp.choose_spec

/-- The reduction to `N/(p)N` of the image of `n` is the residue of `n`. -/
@[simp]
theorem projOfDvd_of {p : R[X]} (hp : ∃ i, p ∣ g i) (n : N) :
    projOfDvd hp (of g N n) = Submodule.Quotient.mk (p := Ideal.span {p} • ⊤) n := by
  rw [projOfDvd_def, LinearMap.comp_apply, proj_of, ← Submodule.mkQ_apply, Submodule.factor_mk,
    Submodule.mkQ_apply]

/-- Reducing `projOfDvd` further modulo `p' ∣ p` is `projOfDvd` for `p'`. -/
theorem factor_comp_projOfDvd (hg : Directed (· ∣ ·) g) {p p' : R[X]} (hp : ∃ i, p ∣ g i)
    (hp' : p' ∣ p) :
    (Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hp' ⊤)).comp
        (projOfDvd (N := N) hp) =
      projOfDvd (hp.imp fun _ hi ↦ hp'.trans hi) := by
  obtain ⟨i, hi⟩ := hp
  rw [projOfDvd_eq hg hi, projOfDvd_eq hg (hp'.trans hi), ← LinearMap.comp_assoc,
    Submodule.factor_comp]

/-! ### The inverse-limit topology -/

variable (g N) in
/-- The inverse-limit topology on `PolyFamilyLimitModule g N`, induced from the product of the
discrete quotients `N/(g i)N`. -/
instance instTopologicalSpace : TopologicalSpace (PolyFamilyLimitModule g N) :=
  TopologicalSpace.induced Subtype.val
    (@Pi.topologicalSpace ι (fun i ↦ N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) fun _ ↦ ⊥)

variable (g N) in
/-- The topology on `PolyFamilyLimitModule g N` is the initial topology of the projections into
the discrete quotients. -/
theorem topologicalSpace_eq_iInf_induced :
    instTopologicalSpace g N = ⨅ i, TopologicalSpace.induced (proj (g := g) (N := N) i) ⊥ := by
  let _ : ∀ i, TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := fun _ ↦ ⊥
  rw [instTopologicalSpace, Pi.topologicalSpace, induced_iInf]
  refine iInf_congr fun i ↦ ?_
  rw [induced_compose]
  exact congrArg (TopologicalSpace.induced · ⊥) (funext fun x ↦ (proj_apply i x).symm)

/-- The neighborhoods of `x` are generated by the sets of elements with the same coordinate as `x`
at one index. -/
theorem nhds_eq_iInf (x : PolyFamilyLimitModule g N) :
    𝓝 x = ⨅ i, 𝓟 {y | proj i y = proj i x} := by
  rw [topologicalSpace_eq_iInf_induced, nhds_iInf]
  exact iInf_congr fun i ↦ nhds_induced_bot _ x

/-- Every projection is locally constant. -/
theorem isLocallyConstant_proj (i : ι) : IsLocallyConstant (proj (g := g) (N := N) i) := by
  let _ : TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := ⊥
  have : DiscreteTopology (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := discreteTopology_bot _
  rw [IsLocallyConstant.iff_continuous, continuous_iff_le_induced,
    topologicalSpace_eq_iInf_induced]
  exact iInf_le _ i

/-- Every projection is continuous, for any topology on the quotient. -/
@[fun_prop, continuity]
theorem continuous_proj (i : ι)
    [TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N))] :
    Continuous (proj (g := g) (N := N) i) :=
  (isLocallyConstant_proj i).continuous

/-- The reduction modulo a divisor of a member of the family is locally constant. -/
theorem isLocallyConstant_projOfDvd {p : R[X]} (hp : ∃ i, p ∣ g i) :
    IsLocallyConstant (projOfDvd (N := N) hp) :=
  (isLocallyConstant_proj _).comp _

/-- A map into `PolyFamilyLimitModule g N` is continuous if and only if all its coordinates are
locally constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → PolyFamilyLimitModule g N} :
    Continuous f ↔ ∀ i, IsLocallyConstant (proj i ∘ f) := by
  rw [topologicalSpace_eq_iInf_induced, continuous_iInf_rng]
  refine forall_congr' fun i ↦ ?_
  let _ : TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := ⊥
  have : DiscreteTopology (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := discreteTopology_bot _
  rw [continuous_induced_rng, IsLocallyConstant.iff_continuous]

/-- The kernel of every projection is open. -/
theorem isOpen_ker_proj (i : ι) :
    IsOpen (LinearMap.ker (proj (g := g) (N := N) i) : Set (PolyFamilyLimitModule g N)) :=
  (isLocallyConstant_proj i).isOpen_fiber 0

/-- The kernel of every projection is closed. -/
theorem isClosed_ker_proj (i : ι) :
    IsClosed (LinearMap.ker (proj (g := g) (N := N) i) : Set (PolyFamilyLimitModule g N)) :=
  (isLocallyConstant_proj i).isClosed_fiber 0

/-- `PolyFamilyLimitModule g N` is a topological additive group: it is a submodule of the product of
the discrete quotients `N/(g i)N`, with the induced topology. -/
instance : IsTopologicalAddGroup (PolyFamilyLimitModule g N) := by
  let _ : ∀ i, TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) :=
    fun _ ↦ discreteTopology_bot _
  exact inferInstance

/-- Addition on `PolyFamilyLimitModule g N` is continuous. Instance search does not find this from
the topological additive group, whose addition it would have to unify with that of a submodule. -/
instance : ContinuousAdd (PolyFamilyLimitModule g N) :=
  have h : IsTopologicalAddGroup (PolyFamilyLimitModule g N) := inferInstance
  h.toContinuousAdd

/-- `PolyFamilyLimitModule g N` is Hausdorff: its topology is induced by the inclusion into the
product of the discrete quotients `N/(g i)N`. -/
instance : T2Space (PolyFamilyLimitModule g N) := by
  let _ : ∀ i, TopologicalSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := fun _ ↦ ⊥
  have : ∀ i, DiscreteTopology (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) :=
    fun _ ↦ discreteTopology_bot _
  exact inferInstance

/-- The canonical additive-group uniform structure on `PolyFamilyLimitModule g N` compatible with
its inverse-limit topology. -/
noncomputable instance : UniformSpace (PolyFamilyLimitModule g N) :=
  IsTopologicalAddGroup.rightUniformSpace (PolyFamilyLimitModule g N)

instance : IsUniformAddGroup (PolyFamilyLimitModule g N) :=
  isUniformAddGroup_of_addCommGroup

/-- `PolyFamilyLimitModule g N` is complete for its group uniformity: it is a closed additive
subgroup of the product of the discrete, hence complete, quotients `N/(g i)N`. -/
instance : CompleteSpace (PolyFamilyLimitModule g N) := by
  let _ : ∀ i, UniformSpace (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) := fun _ ↦ ⊥
  have hind : Topology.IsInducing (polyFamilyModuleCompat g N).subtype :=
    Topology.IsInducing.subtypeVal
  have hrange : Set.range (polyFamilyModuleCompat g N).subtype = polyFamilyModuleCompat g N :=
    Subtype.range_val
  exact (AddMonoidHom.isUniformInducing_of_isInducing hind).completeSpace
    (hrange ▸ (isClosed_polyFamilyModuleCompat g N).isComplete)

/-- The finite intersections of the kernels of the projections form a neighborhood basis of `0`. -/
theorem hasBasis_nhds_zero_iInf_ker :
    (𝓝 (0 : PolyFamilyLimitModule g N)).HasBasis (fun t : Set ι ↦ t.Finite)
      fun t ↦ ((⨅ i ∈ t, LinearMap.ker (proj (g := g) (N := N) i) :
        Submodule R[X] (PolyFamilyLimitModule g N)) : Set (PolyFamilyLimitModule g N)) := by
  convert hasBasis_iInf_principal_finite fun i ↦ {y : PolyFamilyLimitModule g N | proj i y = 0}
    using 1
  · simp only [nhds_eq_iInf, map_zero]
  · ext t y
    simp

/-- The topology of `PolyFamilyLimitModule g N` is linear over `R[X]`. -/
instance : IsLinearTopology R[X] (PolyFamilyLimitModule g N) :=
  IsLinearTopology.mk_of_hasBasis R[X] hasBasis_nhds_zero_iInf_ker

/-- `PolyFamilyLimitModule g N` is a nonarchimedean additive group. -/
instance : NonarchimedeanAddGroup (PolyFamilyLimitModule g N) :=
  IsLinearTopology.nonarchimedeanAddGroup R[X]

/-- **Summability in the limit.** A family in `lim_i N/(g i)N` is summable exactly when, for every
index `i`, all but finitely many of its members vanish modulo `g i`. -/
theorem summable_iff_forall_eventually_proj_eq_zero {α : Type*}
    {x : α → PolyFamilyLimitModule g N} :
    Summable x ↔ ∀ i, ∀ᶠ a in cofinite, proj i (x a) = 0 := by
  refine (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero x).trans ?_
  rw [nhds_eq_iInf, tendsto_iInf]
  simp only [tendsto_principal, Set.mem_ofPred_eq, map_zero]

/-- The images of the products `p a • c a` are summable, for any elements `c a` of `N`, if for every
index `i` all but finitely many of the polynomials `p a` are multiples of `g i`. -/
theorem summable_of_forall_eventually_dvd {α : Type*} {p : α → R[X]}
    (hp : ∀ i, ∀ᶠ a in cofinite, g i ∣ p a) (c : α → N) :
    Summable fun a ↦ of g N (p a • c a) := by
  refine summable_iff_forall_eventually_proj_eq_zero.2 fun i ↦ (hp i).mono fun a ⟨d, hd⟩ ↦ ?_
  rw [proj_of, Submodule.Quotient.mk_eq_zero, hd, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- For a directed family, the elements with the same coordinate as `x` at one index form a
neighborhood basis of `x`. -/
theorem hasBasis_nhds [Nonempty ι] (hg : Directed (· ∣ ·) g) (x : PolyFamilyLimitModule g N) :
    (𝓝 x).HasBasis (fun _ : ι ↦ True) fun i ↦ {y | proj i y = proj i x} := by
  rw [nhds_eq_iInf]
  refine hasBasis_iInf_principal fun i j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := hg i j
  refine ⟨k, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← factor_proj hik, hy, factor_proj hik]
  · rw [Set.mem_ofPred_eq, ← factor_proj hjk, hy, factor_proj hjk]

/-- For a directed family, the kernels of the projections form a neighborhood basis of `0`. -/
theorem hasBasis_nhds_zero [Nonempty ι] (hg : Directed (· ∣ ·) g) :
    (𝓝 (0 : PolyFamilyLimitModule g N)).HasBasis (fun _ : ι ↦ True)
      fun i ↦ (LinearMap.ker (proj (g := g) (N := N) i) : Set (PolyFamilyLimitModule g N)) := by
  convert hasBasis_nhds hg (0 : PolyFamilyLimitModule g N) using 2 with i
  ext y
  simp

/-- For a directed family, the image of `N` is dense in `lim_i N/(g i)N`: an element agrees at any
index with the image of a representative of its coordinate there. -/
theorem denseRange_of (hg : Directed (· ∣ ·) g) : DenseRange (of g N) := by
  intro x
  cases isEmpty_or_nonempty ι
  · exact subset_closure ⟨0, ext isEmptyElim⟩
  refine (mem_closure_iff_nhds_basis (hasBasis_nhds hg x)).2 fun i _ ↦ ?_
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
  exact ⟨of g N n, ⟨n, rfl⟩, by rw [Set.mem_ofPred_eq, proj_of, hn]⟩

/-! ### Comparison of cofinal families -/

section Cofinal

variable {κ l : Type*} {h : κ → R[X]} {k : l → R[X]}

/-- For a directed family, the residue modulo `p` obtained by reducing the coordinate at an index
`i` with `p ∣ g i` does not depend on `i`. -/
theorem factor_proj_eq_factor_proj (hg : Directed (· ∣ ·) g) {p : R[X]} {i i' : ι}
    (hi : p ∣ g i) (hi' : p ∣ g i') (x : PolyFamilyLimitModule g N) :
    Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤) (proj i x) =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hi' ⊤) (proj i' x) := by
  obtain ⟨j, hj, hj'⟩ := hg i i'
  rw [← factor_proj hj x, ← factor_proj hj' x, Submodule.factor_comp_apply,
    Submodule.factor_comp_apply]

/-- For a directed family `g` dominating `h` (every `h j` divides some `g i`), the linear map
`lim_i N/(g i)N → lim_j N/(h j)N` induced by the identity of `N`: its coordinate at `j` is the
reduction of any coordinate `x i` with `h j ∣ g i`. It is the module version of
`TauCeti.PolyFamilyLimit.reduce`. -/
noncomputable def reduce (hg : Directed (· ∣ ·) g) (hhg : ∀ j, ∃ i, h j ∣ g i) :
    PolyFamilyLimitModule g N →ₗ[R[X]] PolyFamilyLimitModule h N :=
  liftCompatLinearMap
    (fun j ↦ (Submodule.factor
      (Submodule.ideal_span_singleton_smul_le_of_dvd (hhg j).choose_spec ⊤)).comp
        (proj (hhg j).choose))
    fun j j' hjj' ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.factor_comp_apply]
      exact factor_proj_eq_factor_proj hg (hjj'.trans (hhg j').choose_spec) (hhg j).choose_spec x

/-- The coordinate equation: the coordinate at `j` of the comparison map is the reduction of the
coordinate at any `i` with `h j ∣ g i`. -/
theorem proj_reduce (hg : Directed (· ∣ ·) g) (hhg : ∀ j, ∃ i, h j ∣ g i) {j : κ} {i : ι}
    (hji : h j ∣ g i) (x : PolyFamilyLimitModule g N) :
    proj j (reduce hg hhg x) =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hji ⊤) (proj i x) := by
  rw [reduce, proj_liftCompatLinearMap, LinearMap.comp_apply]
  exact factor_proj_eq_factor_proj hg (hhg j).choose_spec hji x

/-- The comparison map extends the identity of `N`. -/
@[simp]
theorem reduce_of (hg : Directed (· ∣ ·) g) (hhg : ∀ j, ∃ i, h j ∣ g i) (n : N) :
    reduce hg hhg (of g N n) = of h N n :=
  ext fun j ↦ by
    obtain ⟨i, hi⟩ := hhg j
    rw [proj_reduce hg hhg hi, proj_of, proj_of, ← Submodule.mkQ_apply, Submodule.factor_mk,
      Submodule.mkQ_apply]

/-- The comparison of a directed family with itself is the identity. -/
@[simp]
theorem reduce_eq_id (hg : Directed (· ∣ ·) g) :
    reduce hg (fun i ↦ ⟨i, dvd_rfl⟩) = (LinearMap.id : PolyFamilyLimitModule g N →ₗ[R[X]] _) :=
  LinearMap.ext fun x ↦ ext fun i ↦ by
    rw [proj_reduce hg _ (dvd_refl (g i)), factor_proj (dvd_refl (g i)), LinearMap.id_apply]

/-- Comparison maps compose. -/
theorem reduce_reduce (hg : Directed (· ∣ ·) g) (hh : Directed (· ∣ ·) h)
    (hhg : ∀ j, ∃ i, h j ∣ g i) (hkh : ∀ l, ∃ j, k l ∣ h j) (x : PolyFamilyLimitModule g N) :
    reduce hh hkh (reduce hg hhg x) =
      reduce hg (fun l ↦ (hkh l).elim fun j hlj ↦ (hhg j).imp fun _ ↦ hlj.trans) x :=
  ext fun l ↦ by
    obtain ⟨j, hlj⟩ := hkh l
    obtain ⟨i, hji⟩ := hhg j
    rw [proj_reduce hh hkh hlj, proj_reduce hg hhg hji, Submodule.factor_comp_apply,
      proj_reduce hg _ (hlj.trans hji)]

/-- The comparison map is continuous. -/
@[fun_prop, continuity]
theorem continuous_reduce (hg : Directed (· ∣ ·) g) (hhg : ∀ j, ∃ i, h j ∣ g i) :
    Continuous (reduce (N := N) hg hhg) :=
  continuous_iff.2 fun j ↦ by
    obtain ⟨i, hi⟩ := hhg j
    simp only [Function.comp_def, proj_reduce hg hhg hi]
    exact (isLocallyConstant_proj i).comp _

/-- **Cofinal change of presentation.** A directed family of polynomials and a family mutually
cofinal with it, which is then directed as well (`Directed.of_forall_exists`), give isomorphic
limits of quotients of `N`, by the topological isomorphism induced by the identity of `N`. It is the
module version of `TauCeti.PolyFamilyLimit.cofinalEquiv`. -/
noncomputable def cofinalEquiv (hg : Directed (· ∣ ·) g) (hhg : ∀ j, ∃ i, h j ∣ g i)
    (hgh : ∀ i, ∃ j, g i ∣ h j) :
    PolyFamilyLimitModule g N ≃L[R[X]] PolyFamilyLimitModule h N where
  toLinearEquiv := LinearEquiv.ofLinearMap (reduce hg hhg)
    (reduce (hg.of_forall_exists hhg hgh) hgh)
    (LinearMap.ext fun x ↦ by rw [LinearMap.comp_apply, reduce_reduce, reduce_eq_id])
    (LinearMap.ext fun x ↦ by rw [LinearMap.comp_apply, reduce_reduce, reduce_eq_id])
  continuous_toFun := continuous_reduce hg hhg
  continuous_invFun := continuous_reduce _ hgh

variable (hg : Directed (· ∣ ·) g) (hhg : ∀ j, ∃ i, h j ∣ g i) (hgh : ∀ i, ∃ j, g i ∣ h j)

/-- A cofinal equivalence is given by the comparison map. -/
theorem cofinalEquiv_apply (x : PolyFamilyLimitModule g N) :
    cofinalEquiv hg hhg hgh x = reduce hg hhg x :=
  (rfl)

/-- The inverse of a cofinal equivalence is the cofinal equivalence in the other direction. -/
@[simp]
theorem cofinalEquiv_symm :
    (cofinalEquiv (N := N) hg hhg hgh).symm =
      cofinalEquiv (hg.of_forall_exists hhg hgh) hgh hhg :=
  ContinuousLinearEquiv.ext <| funext fun x ↦ by
    rw [ContinuousLinearEquiv.symm_apply_eq, cofinalEquiv_apply, cofinalEquiv_apply, reduce_reduce,
      reduce_eq_id, LinearMap.id_apply]

/-- The coordinate equation of a cofinal equivalence. -/
theorem proj_cofinalEquiv {j : κ} {i : ι} (hji : h j ∣ g i) (x : PolyFamilyLimitModule g N) :
    proj j (cofinalEquiv hg hhg hgh x) =
      Submodule.factor (Submodule.ideal_span_singleton_smul_le_of_dvd hji ⊤) (proj i x) :=
  proj_reduce hg hhg hji x

/-- A cofinal equivalence extends the identity of `N`. -/
@[simp]
theorem cofinalEquiv_of (n : N) : cofinalEquiv hg hhg hgh (of g N n) = of h N n :=
  reduce_of hg hhg n

end Cofinal

/-- For a directed family, a module killed by one `g i` is its own limit: the quotients
`N/(g j)N` are constant once `g i ∣ g j`. -/
theorem of_bijective_of_forall_smul_eq_zero (hg : Directed (· ∣ ·) g) {i : ι}
    (hi : ∀ n : N, g i • n = 0) : Function.Bijective (of g N) := by
  have hbot : (Ideal.span {g i} • ⊤ : Submodule R[X] N) ≤ ⊥ := Submodule.smul_le.2 fun r hr n _ ↦ by
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    rw [mul_smul, hi, smul_zero]
    exact zero_mem _
  -- Two elements with the same residue modulo `g i` are equal.
  have hinj {m n : N} (hmn : (Submodule.Quotient.mk m : N ⧸ (Ideal.span {g i} • ⊤ :
      Submodule R[X] N)) = Submodule.Quotient.mk n) : m = n :=
    sub_eq_zero.1 ((Submodule.mem_bot _).1 (hbot ((Submodule.Quotient.eq _).1 hmn)))
  refine ⟨fun m n hmn ↦ hinj ?_, fun x ↦ ?_⟩
  · rw [← proj_of, hmn, proj_of]
  · obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
    refine ⟨n, ext fun j ↦ ?_⟩
    obtain ⟨k, hik, hjk⟩ := hg i j
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (proj k x)
    have hmn : m = n := hinj <| by
      rw [hn, ← factor_proj hik x, ← hm, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
        Submodule.factor_mk]
    rw [proj_of, ← factor_proj hjk x, ← hm, hmn, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply,
      Submodule.factor_mk]

end PolyFamilyLimitModule

end Ring

/-! ### The action of the polynomial-family limit -/

namespace PolyFamilyLimitModule

variable [CommRing R] {g : ι → R[X]} {N : Type*} [AddCommGroup N] [Module R[X] N]

/-- For a commutative ring `R`, the polynomial-family limit `lim_i R[X]/(g i)` acts on
`lim_i N/(g i)N` coordinatewise. -/
noncomputable instance : SMul (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  smul a x := ⟨fun i ↦ PolyFamilyLimit.proj i a • proj i x,
    mem_polyFamilyModuleCompat.mpr fun i j h ↦ by
      simp only [AdjoinRoot.factor_smul h, PolyFamilyLimit.algHomOfDvd_proj, factor_proj h]⟩

/-- The coordinates of `a • x` are the products of the coordinates of `a` and `x`. -/
@[simp]
theorem proj_smul (i : ι) (a : PolyFamilyLimit g) (x : PolyFamilyLimitModule g N) :
    proj i (a • x) = PolyFamilyLimit.proj i a • proj i x :=
  (rfl)

/-- The residue of `a • x` modulo a divisor `p` of a member of the family is the product of the
residues of `a` and `x`. -/
@[simp]
theorem projOfDvd_smul {p : R[X]} (hp : ∃ i, p ∣ g i) (a : PolyFamilyLimit g)
    (x : PolyFamilyLimitModule g N) :
    projOfDvd hp (a • x) = PolyFamilyLimit.projOfDvd hp a • projOfDvd hp x := by
  rw [projOfDvd_def, LinearMap.comp_apply, proj_smul, AdjoinRoot.factor_smul,
    PolyFamilyLimit.projOfDvd_def, AlgHom.comp_apply, LinearMap.comp_apply]

noncomputable instance : Module (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  one_smul x := ext fun i ↦ by simp only [proj_smul, map_one, one_smul]
  mul_smul a b x := ext fun i ↦ by simp only [proj_smul, map_mul, mul_smul]
  smul_zero a := ext fun i ↦ by simp only [proj_smul, map_zero, smul_zero]
  smul_add a x y := ext fun i ↦ by simp only [proj_smul, map_add, smul_add]
  add_smul a b x := ext fun i ↦ by simp only [proj_smul, map_add, add_smul]
  zero_smul x := ext fun i ↦ by simp only [proj_smul, map_zero, zero_smul]

/-- The projection to `N/(g i)N` as a semilinear map over the projection
`TauCeti.PolyFamilyLimit.proj i` of the limit ring. -/
noncomputable def projSemilinearMap (i : ι) :
    PolyFamilyLimitModule g N
      →ₛₗ[(PolyFamilyLimit.proj (g := g) i : PolyFamilyLimit g →+* AdjoinRoot (g i))]
      N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N) where
  toFun := proj i
  map_add' := map_add (proj i)
  map_smul' := proj_smul i

/-- The bundled projection is the `R[X]`-linear projection `TauCeti.PolyFamilyLimitModule.proj`. -/
@[simp]
theorem projSemilinearMap_apply (i : ι) (x : PolyFamilyLimitModule g N) :
    projSemilinearMap i x = proj i x :=
  (rfl)

/-- The action of the polynomial-family limit extends that of `R[X]`. -/
@[simp]
theorem fromPoly_smul (p : R[X]) (x : PolyFamilyLimitModule g N) :
    PolyFamilyLimit.fromPoly g p • x = p • x :=
  ext fun i ↦ by simp only [proj_smul, PolyFamilyLimit.proj_fromPoly, AdjoinRoot.mk_smul, map_smul]

/-- A multiple of `g i` acts on the limit with values in the kernel of the projection to
`N/(g i)N`. -/
theorem proj_smul_eq_zero {p : R[X]} {i : ι} (hp : g i ∣ p) (x : PolyFamilyLimitModule g N) :
    proj i (p • x) = 0 := by
  rw [map_smul]
  exact Module.isTorsionBySet_quotient_ideal_smul N _ (x := proj i x)
    (a := ⟨p, Ideal.mem_span_singleton.2 hp⟩)

/-- The comparison map of cofinal families is semilinear over the comparison map
`TauCeti.PolyFamilyLimit.reduce` of the limit rings. -/
theorem reduce_smul {κ : Type*} {h : κ → R[X]} (hg : Directed (· ∣ ·) g)
    (hhg : ∀ j, ∃ i, h j ∣ g i) (a : PolyFamilyLimit g) (x : PolyFamilyLimitModule g N) :
    reduce hg hhg (a • x) = PolyFamilyLimit.reduce hg hhg a • reduce hg hhg x :=
  ext fun j ↦ by
    obtain ⟨i, hi⟩ := hhg j
    rw [proj_reduce hg hhg hi, proj_smul, proj_smul, AdjoinRoot.factor_smul hi,
      PolyFamilyLimit.proj_reduce hg hhg hi, proj_reduce hg hhg hi]

/-- A map between polynomial-family limits that is linear over the limit ring is linear over
`R[X]`. -/
instance {N' : Type*} [AddCommGroup N'] [Module R[X] N'] :
    LinearMap.CompatibleSMul (PolyFamilyLimitModule g N) (PolyFamilyLimitModule g N') R[X]
      (PolyFamilyLimit g) where
  map_smul φ p x := by rw [← fromPoly_smul, map_smul, fromPoly_smul]

/-- The actions of `R` and of the polynomial-family limit, which is an `R`-algebra, are
compatible. -/
instance [Module R N] [IsScalarTower R R[X] N] :
    IsScalarTower R (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  smul_assoc r a x := by
    rw [← algebraMap_smul R[X] r (a • x), ← fromPoly_smul, Algebra.smul_def, mul_smul,
      AlgHom.commutes]

/-- The action of the polynomial-family limit is continuous: each coordinate of `a • x` depends only
on the coordinates of `a` and of `x` at the same index. -/
instance : ContinuousSMul (PolyFamilyLimit g) (PolyFamilyLimitModule g N) where
  continuous_smul := continuous_iff.2 fun i ↦ by
    simp only [Function.comp_def, proj_smul]
    exact ((PolyFamilyLimit.isLocallyConstant_proj i).comp_continuous continuous_fst).comp₂
      ((isLocallyConstant_proj i).comp_continuous continuous_snd) (· • ·)

/-- The topology of `PolyFamilyLimitModule g N` is linear over the polynomial-family limit, as the
kernels of the projections are submodules over it. -/
instance : IsLinearTopology (PolyFamilyLimit g) (PolyFamilyLimitModule g N) :=
  IsLinearTopology.mk_of_hasBasis (PolyFamilyLimit g)
    (s := fun t : Set ι ↦ ⨅ i ∈ t, LinearMap.ker (projSemilinearMap (g := g) (N := N) i))
    (hasBasis_nhds_zero_iInf_ker.congr (fun _ ↦ Iff.rfl) fun _ _ ↦ by ext; simp)

/-! ### Kernels of the projections -/

section Kernel

variable {i : ι}

/-- **The kernel of a projection.** If `g i` acts injectively on `N` and every product
`g i * g j` is a member `g k` of the family, the kernel of the projection to `N/(g i)N` is `g i`
times the limit. -/
theorem ker_proj_of_isSMulRegular (hmul : ∀ j, ∃ k, g k = g i * g j)
    (hreg : IsSMulRegular N (g i)) :
    LinearMap.ker (proj i) =
      Ideal.span {g i} • (⊤ : Submodule R[X] (PolyFamilyLimitModule g N)) := by
  choose k hk using hmul
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.smul_le.2 fun r hr y _ ↦ ?_)
  · rw [LinearMap.mem_ker] at hx
    -- For each index `j`, the coordinate of `x` at `k j` is the class of some `g i • b j`.
    have hb (j : ι) : ∃ b : N, proj (k j) x = Submodule.Quotient.mk (g i • b) := by
      obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (proj (k j) x)
      have hp' : p ∈ Ideal.span {g i} • (⊤ : Submodule R[X] N) := by
        rw [← Submodule.Quotient.mk_eq_zero, ← hx,
          ← factor_proj (i := i) (j := k j) (by rw [hk]; exact dvd_mul_right _ _) x, ← hp,
          Submodule.mapQ_apply, LinearMap.id_apply]
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.1 hp'
      exact ⟨b, hp.symm⟩
    choose b hb using hb
    -- The residues of the `b j` are compatible, as `g i` acts injectively on `N`.
    have hc : (fun j ↦ Submodule.Quotient.mk (p := Ideal.span {g j} • ⊤) (b j)) ∈
        polyFamilyModuleCompat g N := by
      refine mem_polyFamilyModuleCompat.2 fun j j' h ↦ ?_
      rw [Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.eq]
      have hgb : g i • (b j' - b j) ∈ Ideal.span {g (k j)} • (⊤ : Submodule R[X] N) := by
        rw [smul_sub, ← Submodule.Quotient.eq, ← hb j,
          ← factor_proj (i := k j) (j := k j') (by rw [hk, hk]; exact mul_dvd_mul_left _ h) x,
          hb j', Submodule.mapQ_apply, LinearMap.id_apply]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton_smul_top_iff.1 hgb
      rw [hk, mul_smul] at hc
      exact Submodule.mem_span_singleton_smul_top_iff.2 ⟨c, hreg hc⟩
    refine Submodule.mem_span_singleton_smul_top_iff.2 ⟨⟨_, hc⟩, ext fun j ↦ ?_⟩
    rw [map_smul, proj_mk, ← Submodule.Quotient.mk_smul,
      ← factor_proj (i := j) (j := k j) (by rw [hk]; exact dvd_mul_left _ _) x, hb j,
      Submodule.mapQ_apply, LinearMap.id_apply]
  · obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ (proj i y)
    rw [LinearMap.mem_ker, map_smul, ← hp, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top

/-- Under the hypotheses of `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular`, an element
of the limit projects to zero modulo `g i` exactly when it is `g i` times an element. -/
theorem proj_eq_zero_iff_of_isSMulRegular (hmul : ∀ j, ∃ k, g k = g i * g j)
    (hreg : IsSMulRegular N (g i)) (x : PolyFamilyLimitModule g N) :
    proj i x = 0 ↔ ∃ y, g i • y = x := by
  rw [← LinearMap.mem_ker, ker_proj_of_isSMulRegular hmul hreg,
    Submodule.mem_span_singleton_smul_top_iff]

/-- Under the hypotheses of `TauCeti.PolyFamilyLimitModule.ker_proj_of_isSMulRegular`, every element
of the limit is the sum of the image of an element of `N` and of `g i` times an element of the
limit. -/
theorem exists_of_add_smul_eq (hmul : ∀ j, ∃ k, g k = g i * g j) (hreg : IsSMulRegular N (g i))
    (x : PolyFamilyLimitModule g N) : ∃ n y, of g N n + g i • y = x := by
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
  obtain ⟨y, hy⟩ := (proj_eq_zero_iff_of_isSMulRegular hmul hreg (x + of g N (-n))).1
    (by rw [map_add, proj_of, Submodule.Quotient.mk_neg, hn, add_neg_cancel])
  exact ⟨n, y, by rw [hy, add_left_comm, ← map_add, add_neg_cancel, map_zero, add_zero]⟩

/-- If `g i` acts injectively on `N` and every product `g i * g j` divides a member of the family,
`g i` acts injectively on the limit. -/
theorem isSMulRegular_of_isSMulRegular (hmul : ∀ j, ∃ k, g i * g j ∣ g k)
    (hreg : IsSMulRegular N (g i)) : IsSMulRegular (PolyFamilyLimitModule g N) (g i) := by
  refine (isSMulRegular_iff_right_eq_zero_of_smul (M := PolyFamilyLimitModule g N)).2
    fun x hx ↦ ext fun j ↦ ?_
  obtain ⟨k, d, hd⟩ := hmul j
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj k x)
  have h0 : g i • n ∈ Ideal.span {g k} • (⊤ : Submodule R[X] N) := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hn, ← map_smul, hx, map_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton_smul_top_iff.1 h0
  rw [hd, mul_assoc, mul_smul] at hc
  rw [map_zero, ← factor_proj (i := j) (j := k) ((dvd_mul_left _ _).trans ⟨d, hd⟩) x, ← hn,
    Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_span_singleton_smul_top_iff.2 ⟨d • c, by rw [← mul_smul]; exact hreg hc⟩

/-- The map from `N` to the limit is injective modulo `g i`: an element of `N` whose image in the
limit is `g i` times an element is itself `g i` times an element. -/
theorem injective_quotSMulTop_map_of (i : ι) :
    Function.Injective (QuotSMulTop.map (M' := PolyFamilyLimitModule g N) (g i) (of g N)) := by
  refine QuotSMulTop.map_injective_iff_comap_smul_top_le.2 fun n hn ↦ ?_
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hn
  rw [← Submodule.ideal_span_singleton_smul, ← Submodule.Quotient.mk_eq_zero, ← proj_of, ← hy]
  exact proj_smul_eq_zero dvd_rfl y

/-- If `g i` acts injectively on `N` and every product `g i * g j` divides a member of the family,
`g i` acts surjectively on the kernel of the map from `N` to the limit. -/
theorem exists_smul_eq_of_of_eq_zero (hmul : ∀ j, ∃ k, g i * g j ∣ g k)
    (hreg : IsSMulRegular N (g i)) {n : N} (hn : of g N n = 0) :
    ∃ m, of g N m = 0 ∧ g i • m = n := by
  obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 <|
    QuotSMulTop.map_injective_iff_comap_smul_top_le.1 (injective_quotSMulTop_map_of i)
      (Submodule.mem_comap.2 (hn ▸ zero_mem _))
  rw [map_smul] at hn
  exact ⟨m, (isSMulRegular_of_isSMulRegular hmul hreg).right_eq_zero_of_smul hn, rfl⟩

end Kernel

/-! ### Telescopes -/

/-- If the telescope map `(xₖ) ↦ (xₖ - aₖ • xₖ₊₁)` of a sequence `a` is bijective on every quotient
`N/(g i)N`, then it is bijective on `lim_i N/(g i)N`. -/
theorem bijective_seqTelescope {a : ℕ → R[X]}
    (h : ∀ i, Function.Bijective (seqTelescope (N ⧸ (Ideal.span {g i} • ⊤ : Submodule R[X] N)) a)) :
    Function.Bijective (seqTelescope (PolyFamilyLimitModule g N) a) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · refine funext fun k ↦ ext fun i ↦ congrFun ((h i).1 (a₁ := fun k ↦ proj i (x k))
      (a₂ := fun k ↦ proj i (y k)) (funext fun k ↦ ?_)) k
    have := congrArg (proj i) (congrFun hxy k)
    simpa only [seqTelescope_apply, map_sub, map_smul] using this
  · choose x hx using fun i ↦ (h i).2 fun k ↦ proj i (y k)
    have hc (k : ℕ) : (fun i ↦ x i k) ∈ polyFamilyModuleCompat g N := by
      refine mem_polyFamilyModuleCompat.2 fun i j hij ↦ ?_
      refine congrFun ((h i).1 (a₁ := fun k ↦ Submodule.factor
        (Submodule.ideal_span_singleton_smul_le_of_dvd hij ⊤) (x j k)) (a₂ := x i)
          (funext fun k ↦ ?_)) k
      rw [hx i]
      beta_reduce
      rw [← factor_proj hij, ← congrFun (hx j) k]
      simp only [seqTelescope_apply, map_sub, map_smul]
    refine ⟨fun k ↦ ⟨_, hc k⟩, funext fun k ↦ ext fun i ↦ ?_⟩
    have := congrFun (hx i) k
    simpa only [seqTelescope_apply, map_sub, map_smul, proj_mk] using this

/-! ### Induced maps -/

section Map

variable {N' N'' : Type*} [AddCommGroup N'] [Module R[X] N'] [AddCommGroup N''] [Module R[X] N'']

variable (g) in
/-- The map `lim_i N/(g i)N → lim_i N'/(g i)N'` induced by an `R[X]`-linear map `φ : N → N'`. Its
coordinate at `i` is the map `N/(g i)N → N'/(g i)N'` that `φ` induces, and it is linear over the
limit ring `TauCeti.PolyFamilyLimit g`. -/
noncomputable def map (φ : N →ₗ[R[X]] N') :
    PolyFamilyLimitModule g N →ₗ[PolyFamilyLimit g] PolyFamilyLimitModule g N' where
  toFun := liftCompatLinearMap
    (fun i ↦ (Submodule.mapQ _ _ φ (Submodule.smul_top_le_comap_smul_top _ φ)).comp (proj i))
    fun i j h ↦ LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← factor_proj h x]
      induction proj j x using Submodule.Quotient.induction_on with
      | H n => simp only [Submodule.mapQ_apply, LinearMap.id_apply]
  map_add' := map_add _
  map_smul' a x := ext fun i ↦ by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (PolyFamilyLimit.proj i a)
    simp only [proj_liftCompatLinearMap, LinearMap.comp_apply, proj_smul, RingHom.id_apply, ← hp,
      AdjoinRoot.mk_smul, map_smul]

/-- The coordinate at `i` of the induced map is the map `N/(g i)N → N'/(g i)N'` induced by `φ`. -/
@[simp]
theorem proj_map (φ : N →ₗ[R[X]] N') (i : ι) (x : PolyFamilyLimitModule g N) :
    proj i (map g φ x) =
      Submodule.mapQ _ _ φ (Submodule.smul_top_le_comap_smul_top _ φ) (proj i x) := by
  simp [map]

/-- The coordinate at `i` of the image of `x` is the class of `φ n`, for any representative `n` of
the coordinate of `x`. -/
theorem proj_map_of_proj_eq_mk (φ : N →ₗ[R[X]] N') {i : ι} {x : PolyFamilyLimitModule g N} {n : N}
    (hn : proj i x = Submodule.Quotient.mk n) :
    proj i (map g φ x) = Submodule.Quotient.mk (φ n) := by
  rw [proj_map, hn, Submodule.mapQ_apply]

/-- The residue of `map g φ x` modulo a divisor `p` of a member of the family is the image of that
of `x` under the map `N/(p)N → N'/(p)N'` induced by `φ`. -/
@[simp]
theorem projOfDvd_map (φ : N →ₗ[R[X]] N') {p : R[X]} (hp : ∃ i, p ∣ g i)
    (x : PolyFamilyLimitModule g N) :
    projOfDvd hp (map g φ x) =
      Submodule.mapQ _ _ φ (Submodule.smul_top_le_comap_smul_top _ φ) (projOfDvd hp x) := by
  rw [projOfDvd_def, projOfDvd_def, LinearMap.comp_apply, LinearMap.comp_apply, proj_map]
  induction proj hp.choose x using Submodule.Quotient.induction_on with
  | H n => simp only [Submodule.mapQ_apply, LinearMap.id_apply]

/-- The induced map extends `φ`. -/
@[simp]
theorem map_of (φ : N →ₗ[R[X]] N') (n : N) : map g φ (of g N n) = of g N' (φ n) :=
  ext fun i ↦ by simp only [proj_map, proj_of, Submodule.mapQ_apply]

/-- The induced map is continuous. -/
@[fun_prop, continuity]
theorem continuous_map (φ : N →ₗ[R[X]] N') : Continuous (map g φ) :=
  continuous_iff.2 fun i ↦ by
    have h : proj i ∘ map g φ =
        Submodule.mapQ _ _ φ (Submodule.smul_top_le_comap_smul_top _ φ) ∘ proj i :=
      funext fun x ↦ proj_map φ i x
    rw [h]
    exact (isLocallyConstant_proj i).comp _

/-- The identity induces the identity. -/
@[simp]
theorem map_id : map g (LinearMap.id : N →ₗ[R[X]] N) = LinearMap.id :=
  LinearMap.ext fun x ↦ ext fun i ↦ by
    rw [proj_map, Submodule.mapQ_id, LinearMap.id_apply, LinearMap.id_apply]

/-- A composite induces the composite of the induced maps. -/
theorem map_comp (ψ : N' →ₗ[R[X]] N'') (φ : N →ₗ[R[X]] N') :
    map g (ψ.comp φ) = (map g ψ).comp (map g φ) :=
  LinearMap.ext fun x ↦ ext fun i ↦ by
    rw [LinearMap.comp_apply, proj_map, proj_map, proj_map,
      ← LinearMap.comp_apply (Submodule.mapQ _ _ ψ _), ← Submodule.mapQ_comp]

/-- The zero map induces the zero map. -/
@[simp]
protected theorem map_zero : map g (0 : N →ₗ[R[X]] N') = 0 :=
  LinearMap.ext fun x ↦ ext fun i ↦ by
    rw [proj_map, Submodule.mapQ_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- The induced map is additive in the linear map. -/
protected theorem map_add (φ ψ : N →ₗ[R[X]] N') : map g (φ + ψ) = map g φ + map g ψ :=
  LinearMap.ext fun x ↦ ext fun i ↦ by
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
    simp only [LinearMap.add_apply, map_add, proj_map, ← hn, Submodule.mapQ_apply,
      Submodule.Quotient.mk_add]

/-- A finite sum of linear maps induces the sum of the induced maps. -/
protected theorem map_sum {κ : Type*} (s : Finset κ) (φ : κ → N →ₗ[R[X]] N') :
    map g (∑ k ∈ s, φ k) = ∑ k ∈ s, map g (φ k) :=
  map_sum (⟨⟨map g, PolyFamilyLimitModule.map_zero⟩, PolyFamilyLimitModule.map_add⟩ : _ →+ _) φ s

/-- **A surjective linear map induces a surjective map of limits**, for a family that is directed
for divisibility and has a countable cofinal subfamily. -/
theorem map_surjective (hg : Directed (· ∣ ·) g) {u : ℕ → ι} (hu : ∀ i, ∃ n, g i ∣ g (u n))
    {φ : N →ₗ[R[X]] N'} (hφ : Function.Surjective φ) : Function.Surjective (map g φ) := by
  have : Nonempty ι := ⟨u 0⟩
  -- The limit for `N` is first countable: the kernels of the projections at the `u n` are a basis.
  have : (𝓝 (0 : PolyFamilyLimitModule g N)).IsCountablyGenerated := by
    refine ((hasBasis_nhds_zero hg).to_hasBasis (p' := fun _ : ℕ ↦ True) (fun i _ ↦ ?_)
      fun n _ ↦ ⟨u n, trivial, subset_rfl⟩).isCountablyGenerated
    obtain ⟨n, hn⟩ := hu i
    refine ⟨n, trivial, fun y hy ↦ ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy ⊢
    rw [← factor_proj hn, hy, map_zero]
  -- By successive approximation, the induced map is open as soon as the image of the kernel of the
  -- projection at `i` is dense in the corresponding kernel.
  have hopen : IsOpenMap (map g φ) := by
    refine isOpenMap_of_closure_image_mem_nhds _ (continuous_map φ).continuousAt fun U hU ↦ ?_
    obtain ⟨i, -, hi⟩ := (hasBasis_nhds_zero hg).mem_iff.1 hU
    refine mem_of_superset ((hasBasis_nhds_zero hg).mem_of_mem (i := i) trivial) fun y hy ↦
      closure_mono (Set.image_mono hi) ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
    refine (mem_closure_iff_nhds_basis (hasBasis_nhds hg y)).2 fun j _ ↦ ?_
    obtain ⟨k, hik, hjk⟩ := hg i j
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj k y)
    rw [← proj_of] at hn
    have hni : proj i (of g N' n) = 0 := by rw [← factor_proj hik, hn, factor_proj hik, hy]
    rw [proj_of, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton_smul_top_iff] at hni
    obtain ⟨z, rfl⟩ := hni
    obtain ⟨w, rfl⟩ := hφ z
    refine ⟨_, ⟨of g N (g i • w), ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, proj_of, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_smul_top_iff.2 ⟨w, rfl⟩
    · rw [Set.mem_ofPred_eq, map_of, map_smul, ← factor_proj hjk, hn, factor_proj hjk]
  -- So the range contains the kernel of some projection, and every element differs from the image
  -- of a vector of `N` by an element of that kernel.
  intro x
  obtain ⟨i, -, hi⟩ := (hasBasis_nhds_zero hg).mem_iff.1
    (hopen.isOpen_range.mem_nhds ⟨0, map_zero _⟩)
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
  obtain ⟨m, rfl⟩ := hφ n
  obtain ⟨y, hy⟩ := hi (a := x - map g φ (of g N m)) (by
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub (proj i) x, map_of, proj_of, hn, sub_self])
  exact ⟨y + of g N m, by rw [map_add, hy, sub_add_cancel x]⟩

/-- Multiplication by a polynomial `p` on `N` induces multiplication by `p` on the limit. -/
@[simp]
theorem map_lsmul (p : R[X]) (x : PolyFamilyLimitModule g N) :
    map g (LinearMap.lsmul R[X] N p) x = p • x :=
  ext fun i ↦ by
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
    rw [proj_map_of_proj_eq_mk _ hn.symm, map_smul, ← hn, LinearMap.lsmul_apply,
      Submodule.Quotient.mk_smul]

/-- The comparison maps of cofinal families are natural in the module. -/
theorem reduce_map {κ : Type*} {h : κ → R[X]} (hg : Directed (· ∣ ·) g)
    (hhg : ∀ j, ∃ i, h j ∣ g i) (φ : N →ₗ[R[X]] N') (x : PolyFamilyLimitModule g N) :
    reduce hg hhg (map g φ x) = map h φ (reduce hg hhg x) :=
  ext fun j ↦ by
    obtain ⟨i, hi⟩ := hhg j
    obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
    have hj : proj j (reduce hg hhg x) = Submodule.Quotient.mk n := by
      rw [proj_reduce hg hhg hi, ← hn, ← Submodule.mkQ_apply, Submodule.factor_mk,
        Submodule.mkQ_apply]
    rw [proj_reduce hg hhg hi, proj_map_of_proj_eq_mk _ hn.symm, proj_map_of_proj_eq_mk _ hj,
      ← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply]

end Map

end PolyFamilyLimitModule

end TauCeti

/-! ### Rank-one free modules -/

namespace LinearEquiv

open TauCeti TauCeti.PolyFamilyLimitModule

variable {R ι : Type*} [CommRing R] {g : ι → R[X]} {N : Type*} [AddCommGroup N] [Module R[X] N]
  (e : R[X] ≃ₗ[R[X]] N)

private theorem proj_toSpanSingleton_of (a : PolyFamilyLimit g) (i : ι) :
    proj i (LinearMap.toSpanSingleton (PolyFamilyLimit g) _ (of g N (e 1)) a) =
      e.quotientSMulTopEquiv (g i) (PolyFamilyLimit.proj i a) := by
  simp [quotientSMulTopEquiv_apply]

/-- The coordinatewise identifications `e.quotientSMulTopEquiv (g i)` of `R[X]/(g i)` with
`N/(g i)N` identify the compatible families. -/
private theorem bijective_toSpanSingleton_of :
    Function.Bijective (LinearMap.toSpanSingleton (PolyFamilyLimit g) _ (of g N (e 1))) := by
  refine ⟨fun a b hab ↦ PolyFamilyLimit.ext fun i ↦ (e.quotientSMulTopEquiv (g i)).injective <| by
    rw [← proj_toSpanSingleton_of, ← proj_toSpanSingleton_of, hab], fun y ↦
    ⟨PolyFamilyLimit.mk (fun i ↦ (e.quotientSMulTopEquiv (g i)).symm (proj i y))
      fun i j hij ↦ (e.quotientSMulTopEquiv (g i)).injective ?_,
      PolyFamilyLimitModule.ext fun i ↦ ?_⟩⟩
  · rw [← factor_quotientSMulTopEquiv e hij, apply_symm_apply, apply_symm_apply, factor_proj hij]
  · rw [proj_toSpanSingleton_of, PolyFamilyLimit.proj_mk, apply_symm_apply]

/-- A linear equivalence `e : R[X] ≃ N` identifies the limit ring `lim_i R[X]/(g i)` with
`lim_i N/(g i)N`, linearly over the limit ring: `a` goes to `a • of g N (e 1)`. At the index `i` it
is the identification `e.quotientSMulTopEquiv (g i)` of `R[X]/(g i)` with `N/(g i)N`. -/
noncomputable def polyFamilyLimitModuleEquiv :
    PolyFamilyLimit g ≃ₗ[PolyFamilyLimit g] PolyFamilyLimitModule g N :=
  LinearEquiv.ofBijective _ (bijective_toSpanSingleton_of e)

/-- The identification induced by `e` sends `a` to `a` acting on the image of `e 1`. -/
theorem polyFamilyLimitModuleEquiv_apply (a : PolyFamilyLimit g) :
    e.polyFamilyLimitModuleEquiv a = a • of g N (e 1) := by
  rw [polyFamilyLimitModuleEquiv, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

/-- The coordinate at `i` of the image of `a` is the image of the coordinate of `a` under the
identification `e.quotientSMulTopEquiv (g i)`. -/
@[simp]
theorem proj_polyFamilyLimitModuleEquiv (i : ι) (a : PolyFamilyLimit g) :
    proj i (e.polyFamilyLimitModuleEquiv a) =
      e.quotientSMulTopEquiv (g i) (PolyFamilyLimit.proj i a) := by
  rw [polyFamilyLimitModuleEquiv_apply, proj_smul, proj_of, quotientSMulTopEquiv_apply]

/-- For `p` dividing a member of the family, the residue modulo `p` of the image of `a` is the image
of the residue of `a` under the identification `e.quotientSMulTopEquiv p`. -/
@[simp]
theorem projOfDvd_polyFamilyLimitModuleEquiv {p : R[X]} (hp : ∃ i, p ∣ g i)
    (a : PolyFamilyLimit g) :
    projOfDvd hp (e.polyFamilyLimitModuleEquiv a) =
      e.quotientSMulTopEquiv p (PolyFamilyLimit.projOfDvd hp a) := by
  rw [projOfDvd_def, LinearMap.comp_apply, proj_polyFamilyLimitModuleEquiv,
    factor_quotientSMulTopEquiv, PolyFamilyLimit.projOfDvd_def, AlgHom.comp_apply]

/-- The coordinate at `i` of the inverse image of `x` is the inverse image of the coordinate of `x`
under the identification `e.quotientSMulTopEquiv (g i)`. -/
@[simp]
theorem proj_polyFamilyLimitModuleEquiv_symm (i : ι) (x : PolyFamilyLimitModule g N) :
    PolyFamilyLimit.proj i (e.polyFamilyLimitModuleEquiv.symm x) =
      (e.quotientSMulTopEquiv (g i)).symm (proj i x) := by
  rw [LinearEquiv.eq_symm_apply, ← proj_polyFamilyLimitModuleEquiv, LinearEquiv.apply_symm_apply]

/-- The identification sends the image of a polynomial `p` in the limit ring to the image of
`e p`. -/
@[simp]
theorem polyFamilyLimitModuleEquiv_fromPoly (p : R[X]) :
    e.polyFamilyLimitModuleEquiv (PolyFamilyLimit.fromPoly g p) = of g N (e p) :=
  PolyFamilyLimitModule.ext fun i ↦ by simp

/-- The inverse identification sends the image of `n` to the image of the polynomial
`e.symm n`. -/
@[simp]
theorem polyFamilyLimitModuleEquiv_symm_of (n : N) :
    e.polyFamilyLimitModuleEquiv.symm (of g N n) = PolyFamilyLimit.fromPoly g (e.symm n) := by
  rw [LinearEquiv.symm_apply_eq, polyFamilyLimitModuleEquiv_fromPoly, LinearEquiv.apply_symm_apply]

end LinearEquiv
