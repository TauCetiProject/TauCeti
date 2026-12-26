/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.LinearAlgebra.HermiteInterpolation
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Singleton
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Topology
import TauCeti.RingTheory.Polynomial.Cyclotomic.Derivative

/-!
# Taylor expansions at all primitive roots of unity

Let `A` be a domain that is an algebra over `R`, and let `n ∈ S`. The joint Taylor expansion
`TauCeti.CycloCompletion.taylorAtPrimitiveRoots` sends an element of Habiro's cyclotomic completion
`R[q]^S` to its Taylor expansions at all primitive `n`-th roots of unity `ξ` of `A`. If `A` contains
`R` and a primitive `n`-th root of unity, and `S` is connected over `R`, it is injective. This needs
neither the separation of `R` at the primes dividing `n` that a single root needs in Habiro's
rigidity theorem, nor the irreducibility of `Φ_n`.

The primitive `n`-th roots of unity of `A` form together one root `(ξ)_ξ` of `Φ_n` in the product
algebra `∏_ξ A`, and the expansion at this root has the expansions at the `ξ` as components. As
`Φ_n` is the product of the distinct `q - ξ`, it divides every polynomial vanishing at `(ξ)_ξ`, and
`Φ_n′` is a non-zero-divisor there. So the joint expansion is injective by the results at a single
order, `TauCeti.CycloCompletion.taylorAt_singleton_injective`.

Over `R = A` and at the single order `n`, the joint expansion is surjective exactly when the
differences of the primitive `n`-th roots of unity are units, for instance if `n` is a unit of `A`
(`TauCeti.pairwise_isUnit_sub_primitiveRoots`). If moreover `A` contains a primitive `n`-th root of
unity, `A[q]^{n}` is the product of the rings `A⟦q - ξ⟧`, one for each `ξ`, and it is
not a domain if there are at least two of them.

The completion over a smaller ring `R` can be a domain all the same, by descent. Suppose that `A` is
an `n`-th cyclotomic extension of `R` and that `Φ_n` is irreducible over an integrally closed domain
containing `R`. The automorphisms of `A` over `R` permute the primitive `n`-th roots of unity
transitively (`IsPrimitiveRoot.existsUnique_algEquiv_apply_eq`), and they fix the coefficients of
`x ∈ R[q]^S`. So they carry the expansion of `x` at one root to those at the others, and `x` has
zero expansion at one root only if it has zero expansion at all of them. For connected `S` this
shows again that the expansion of `R[q]^S` at one root is injective
(`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`). For instance `ℤ[1/3][q]^{3}` is a
domain, while over `ℤ[1/3, ζ₃]` it becomes a product of two power series rings.

## Main definitions

* `TauCeti.CycloCompletion.taylorAtPrimitiveRoots`: the joint Taylor expansion of `R[q]^S` at the
  primitive `n`-th roots of unity of `A`.
* `TauCeti.CycloCompletion.taylorAtPrimitiveRootsEquiv`: the isomorphism of `A[q]^{n}` with a
  product of power series rings if `A` contains a primitive `n`-th root of unity and the differences
  of the primitive `n`-th roots of unity are units.

## Main results

* `TauCeti.CycloCompletion.taylorAtPrimitiveRoots_injective`: the joint expansion is injective for
  connected `S`, if `A` contains `R` and a primitive `n`-th root of unity.
* `TauCeti.CycloCompletion.forall_X_pow_dvd_taylorAtPrimitiveRoots_iff`: at the single order `n`,
  if `A` contains `R` and a primitive `n`-th root of unity, all expansions are divisible by `X ^ k`
  if and only if `Φ_n ^ k` divides the element.
* `TauCeti.CycloCompletion.taylorAtPrimitiveRoots_singleton_surjective_iff`: over `A` and at the
  single order `n`, the joint expansion is surjective if and only if the differences of the
  primitive `n`-th roots of unity are units.
* `TauCeti.CycloCompletion.not_isDomain_of_pairwise_isUnit_sub`: in that case `A[q]^{n}` is not a
  domain if there are at least two primitive `n`-th roots of unity.
* `TauCeti.CycloCompletion.exists_algEquiv_taylorAt_eq_map`: if `A` is an `n`-th cyclotomic
  extension of `R`, a domain containing `R`, and `Φ_n` is irreducible over an integrally closed
  domain containing `R`, the expansions of an element of `R[q]^S` at the primitive `n`-th roots of unity are conjugate under the
  automorphisms of `A` over `R`.
* `TauCeti.CycloCompletion.taylorAt_eq_zero_iff_taylorAtPrimitiveRoots_eq_zero`: if `A` contains `R`
  and `Φ_n` is irreducible over an integrally closed domain containing `R`, the expansion of an
  element of `R[q]^S` vanishes at one primitive `n`-th root of unity if and only if it vanishes at
  all of them.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §5, Theorems 5.1 and 5.2, pp. 1137–1138, for the expansion at a single root.
-/

public section

open Polynomial

open scoped PowerSeries Topology nonZeroDivisors

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] {S : Set ℕ} {n : ℕ}
  [NeZero n]

/-! ### The joint expansion -/

variable (A) in
/-- The joint Taylor expansion of `R[q]^S`, `n ∈ S`, at all primitive `n`-th roots of unity `ξ` of
an `R`-algebra `A` that is a domain, with component `TauCeti.CycloCompletion.taylorAt` at `ξ`. -/
noncomputable def taylorAtPrimitiveRoots (hn : n ∈ S) :
    CycloCompletion R S →ₐ[R] (primitiveRoots n A → A⟦X⟧) :=
  AlgHom.pi fun ξ ↦
    taylorAt hn (ξ : A) (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).aeval_cyclotomic

@[simp]
theorem taylorAtPrimitiveRoots_apply (hn : n ∈ S) (x : CycloCompletion R S)
    (ξ : primitiveRoots n A) :
    taylorAtPrimitiveRoots A hn x ξ =
      taylorAt hn (ξ : A)
        (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).aeval_cyclotomic x := by
  simp [taylorAtPrimitiveRoots]

/-- The joint Taylor expansion is continuous for the product topology on the coefficients, whatever
the topology on `A`. -/
@[fun_prop, continuity]
theorem continuous_taylorAtPrimitiveRoots [TopologicalSpace A] (hn : n ∈ S) :
    letI := PowerSeries.WithPiTopology.instTopologicalSpace A
    Continuous (taylorAtPrimitiveRoots (R := R) A hn) := by
  let := PowerSeries.WithPiTopology.instTopologicalSpace A
  exact continuous_pi fun ξ ↦ by simpa using continuous_taylorAt hn (ξ : A) _

/-! ### All primitive roots as one root -/

/-- The primitive `n`-th roots of unity of `A` form together a root of `Φ_n` in the product algebra
`∏_ξ A`. -/
private theorem aeval_primitiveRoots_val :
    aeval (fun ξ : primitiveRoots n A ↦ (ξ : A)) (cyclotomic n R) = 0 := by
  rw [aeval_pi_apply]
  exact funext fun ξ ↦ (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).aeval_cyclotomic

/-- The coefficients of the joint expansion are those of the expansion at the root `(ξ)_ξ` of
`∏_ξ A`. -/
private theorem coeff_taylorAtPrimitiveRoots (hn : n ∈ S) (x : CycloCompletion R S)
    (ξ : primitiveRoots n A) (k : ℕ) :
    PowerSeries.coeff k (taylorAtPrimitiveRoots A hn x ξ) =
      PowerSeries.coeff k (taylorAt hn _ (aeval_primitiveRoots_val (R := R) (A := A)) x) ξ := by
  rw [taylorAtPrimitiveRoots_apply, ← map_evalRingHom_taylorAt hn aeval_primitiveRoots_val,
    PowerSeries.coeff_map, Pi.evalRingHom_apply]

/-- The value of `Φ_n′` at the root `(ξ)_ξ` is a non-zero-divisor of `∏_ξ A`, as `Φ_n` has only
simple roots in `A`. -/
private theorem aeval_derivative_primitiveRoots_val_mem_nonZeroDivisors :
    aeval (fun ξ : primitiveRoots n A ↦ (ξ : A)) (derivative (cyclotomic n R)) ∈
      (primitiveRoots n A → A)⁰ := by
  classical
  rw [aeval_pi_apply, Pi.mem_nonZeroDivisors_iff]
  intro ξ
  rw [← eval_map_algebraMap, ← derivative_map, map_cyclotomic,
    (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).eval_derivative_cyclotomic_eq_prod,
    mem_nonZeroDivisors_iff_ne_zero, Finset.prod_ne_zero_iff]
  exact fun η hη ↦ sub_ne_zero.2 (Finset.ne_of_mem_erase hη).symm

omit [NeZero n] in
/-- `Φ_n` divides every polynomial over `R ⊆ A` vanishing at the root `(ξ)_ξ`, if `A` contains a
primitive `n`-th root of unity. -/
private theorem cyclotomic_dvd_of_aeval_primitiveRoots_val_eq_zero [FaithfulSMul R A] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) {p : R[X]}
    (hp : aeval (fun ξ : primitiveRoots n A ↦ (ξ : A)) p = 0) : cyclotomic n R ∣ p :=
  hζ.cyclotomic_dvd_iff_forall_aeval_eq_zero.2 fun ξ hξ ↦ by
    simpa [aeval_pi_apply] using congrFun hp ⟨ξ, hξ⟩

/-! ### Injectivity -/

/-- **The order of the joint expansion.** Let `A` be a domain containing `R` and a primitive `n`-th
root of unity. The expansions of `x ∈ R[q]^{n}` at all primitive `n`-th roots of unity of `A` are
divisible by `X ^ k` exactly when `Φ_n ^ k` divides `x`. -/
theorem forall_X_pow_dvd_taylorAtPrimitiveRoots_iff [FaithfulSMul R A] {ζ : A}
    (hζ : IsPrimitiveRoot ζ n) {x : CycloCompletion R {n}} {k : ℕ} :
    (∀ ξ, PowerSeries.X ^ k ∣ taylorAtPrimitiveRoots A (Set.mem_singleton n) x ξ) ↔
      fromPoly R {n} (cyclotomic n R) ^ k ∣ x := by
  rw [← X_pow_dvd_taylorAt_iff (B := primitiveRoots n A → A) aeval_primitiveRoots_val
    (fun p ↦ cyclotomic_dvd_of_aeval_primitiveRoots_val_eq_zero (R := R) (A := A) (p := p) hζ)
    aeval_derivative_primitiveRoots_val_mem_nonZeroDivisors]
  simp only [PowerSeries.X_pow_dvd_iff, coeff_taylorAtPrimitiveRoots]
  exact ⟨fun h m hm ↦ funext fun ξ ↦ h ξ m hm, fun h ξ m hm ↦ congrFun (h m hm) ξ⟩

/-- **The primitive roots jointly detect the completion.** Let `S` be a set of orders connected
over `R`, let `n ∈ S`, and let `A` be a domain containing `R` and a primitive `n`-th root of unity.
Then an element of `R[q]^S` is determined by its Taylor expansions at all primitive `n`-th roots of
unity of `A`. Unlike for a single root (`TauCeti.CycloCompletion.taylorAt_injective`,
`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`), neither separation of `R` nor
irreducibility of `Φ_n` is needed. -/
theorem taylorAtPrimitiveRoots_injective [FaithfulSMul R A] (hS : IsCycloAdjConnected R S)
    (hn : n ∈ S) {ζ : A} (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (taylorAtPrimitiveRoots (R := R) A hn) := by
  have hnS : {n} ⊆ S := Set.singleton_subset_iff.2 hn
  intro x y hxy
  refine restrict_injective_of_isCycloAdjConnected hS (Set.singleton_nonempty n) hnS <|
    taylorAt_singleton_injective (B := primitiveRoots n A → A) aeval_primitiveRoots_val
      (fun p ↦ cyclotomic_dvd_of_aeval_primitiveRoots_val_eq_zero (R := R) (A := A) (p := p) hζ)
      aeval_derivative_primitiveRoots_val_mem_nonZeroDivisors ?_
  rw [taylorAt_restrict, taylorAt_restrict]
  ext k ξ
  rw [← coeff_taylorAtPrimitiveRoots, hxy, coeff_taylorAtPrimitiveRoots]

/-! ### Splitting into linear factors -/

/-- **When the completion splits.** The joint Taylor expansion of `A[q]^{n}` at the primitive `n`-th
roots of unity of the domain `A` is surjective if and only if their pairwise differences are
units. -/
theorem taylorAtPrimitiveRoots_singleton_surjective_iff :
    Function.Surjective (taylorAtPrimitiveRoots (R := A) A (Set.mem_singleton n)) ↔
      Pairwise fun ξ η : primitiveRoots n A ↦ IsUnit (ξ - η : A) := by
  classical
  rw [← forall_exists_forall_eval_eq_iff_pairwise_isUnit_sub]
  refine ⟨fun h f ↦ ?_, fun h g ↦ ?_⟩
  · -- A preimage of the constants `f ξ` has a representative modulo `Φ_n` with values `f ξ`.
    obtain ⟨x, hx⟩ := h fun ξ ↦ PowerSeries.C (f ξ)
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
      (proj (⟨_, cyclotomic_mem_cycloIndex (Set.mem_singleton n)⟩ : cycloIndex A {n}) x)
    refine ⟨p, fun ξ ↦ ?_⟩
    have := congrArg PowerSeries.constantCoeff (congrFun hx ξ)
    rwa [taylorAtPrimitiveRoots_apply, constantCoeff_taylorAt, PowerSeries.constantCoeff_C,
      evalRoot_eq_aeval_of_proj_eq_mk _ _ _ dvd_rfl hp.symm, coe_aeval_eq_eval] at this
  · -- `Φ_n′` is a unit at the root `(ξ)_ξ`, which generates `∏_ξ A` by interpolation.
    have hd : IsUnit (aeval (fun ξ : primitiveRoots n A ↦ (ξ : A))
        (derivative (cyclotomic n A))) := by
      rw [aeval_pi_apply, Pi.isUnit_iff]
      intro ξ
      rw [coe_aeval_eq_eval, (isPrimitiveRoot_of_mem_primitiveRoots
        ξ.property).eval_derivative_cyclotomic_eq_prod, IsUnit.prod_iff]
      exact fun η hη ↦ forall_exists_forall_eval_eq_iff_pairwise_isUnit_sub.1 h
        (i := ξ) (j := ⟨η, Finset.mem_of_mem_erase hη⟩)
        (Subtype.coe_ne_coe.1 (Finset.ne_of_mem_erase hη).symm)
    have hgen : Algebra.adjoin A {fun ξ : primitiveRoots n A ↦ (ξ : A)} = ⊤ := by
      rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
      intro f
      obtain ⟨p, hp⟩ := h f
      exact ⟨p, funext fun ξ ↦ by rw [aeval_pi_apply₂, coe_aeval_eq_eval, hp]⟩
    obtain ⟨x, hx⟩ := taylorAt_singleton_surjective (R := A) (B := primitiveRoots n A → A)
      aeval_primitiveRoots_val hd hgen
      (PowerSeries.mk fun k ξ ↦ PowerSeries.coeff k (g ξ))
    refine ⟨x, funext fun ξ ↦ PowerSeries.ext fun k ↦ ?_⟩
    rw [coeff_taylorAtPrimitiveRoots, hx, PowerSeries.coeff_mk]

/-- If `A` contains a primitive `n`-th root of unity and the pairwise differences of the primitive
`n`-th roots of unity are units, then `A[q]^{n}` is the product of the power series rings `A⟦X⟧`,
`X = q - ξ`, over the primitive `n`-th roots of unity `ξ`. -/
noncomputable def taylorAtPrimitiveRootsEquiv {ζ : A} (hζ : IsPrimitiveRoot ζ n)
    (h : Pairwise fun ξ η : primitiveRoots n A ↦ IsUnit (ξ - η : A)) :
    CycloCompletion A {n} ≃ₐ[A] (primitiveRoots n A → A⟦X⟧) :=
  AlgEquiv.ofBijective (taylorAtPrimitiveRoots A (Set.mem_singleton n))
    ⟨taylorAtPrimitiveRoots_injective (Relation.isChainConnectedOn_singleton n) _ hζ,
      taylorAtPrimitiveRoots_singleton_surjective_iff.2 h⟩

section Equiv

variable {ζ : A} (hζ : IsPrimitiveRoot ζ n)
  (h : Pairwise fun ξ η : primitiveRoots n A ↦ IsUnit (ξ - η : A))

@[simp]
theorem taylorAtPrimitiveRootsEquiv_apply (x : CycloCompletion A {n}) :
    taylorAtPrimitiveRootsEquiv hζ h x = taylorAtPrimitiveRoots A (Set.mem_singleton n) x :=
  AlgEquiv.ofBijective_apply _ _ x

/-- The inverse of the splitting into linear factors is a section of the joint Taylor expansion. -/
@[simp]
theorem taylorAtPrimitiveRoots_taylorAtPrimitiveRootsEquiv_symm (g : primitiveRoots n A → A⟦X⟧) :
    taylorAtPrimitiveRoots A (Set.mem_singleton n) ((taylorAtPrimitiveRootsEquiv hζ h).symm g) =
      g := by
  rw [← taylorAtPrimitiveRootsEquiv_apply hζ h, AlgEquiv.apply_symm_apply]

/-- The inverse of the splitting into linear factors sends the expansions of `x` to `x`. -/
@[simp]
theorem taylorAtPrimitiveRootsEquiv_symm_taylorAtPrimitiveRoots (x : CycloCompletion A {n}) :
    (taylorAtPrimitiveRootsEquiv hζ h).symm (taylorAtPrimitiveRoots A (Set.mem_singleton n) x) =
      x := by
  rw [← taylorAtPrimitiveRootsEquiv_apply hζ h, AlgEquiv.symm_apply_apply]

/-- The element with prescribed Taylor expansions `g ξ` has these expansions. -/
@[simp]
theorem taylorAt_taylorAtPrimitiveRootsEquiv_symm (g : primitiveRoots n A → A⟦X⟧)
    (ξ : primitiveRoots n A) :
    taylorAt (Set.mem_singleton n) (ξ : A)
      (isPrimitiveRoot_of_mem_primitiveRoots ξ.property).aeval_cyclotomic
      ((taylorAtPrimitiveRootsEquiv hζ h).symm g) = g ξ := by
  rw [← taylorAtPrimitiveRoots_apply, taylorAtPrimitiveRoots_taylorAtPrimitiveRootsEquiv_symm]

include h in
/-- If `A` contains two different primitive `n`-th roots of unity, and the pairwise differences of
the primitive `n`-th roots of unity are units, then `A[q]^{n}` is not a domain. -/
theorem not_isDomain_of_pairwise_isUnit_sub (hne : (primitiveRoots n A).Nontrivial) :
    ¬IsDomain (CycloCompletion A {n}) := by
  intro hdom
  classical
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := hne
  have : IsDomain (primitiveRoots n A → A⟦X⟧) := (taylorAtPrimitiveRootsEquiv
    (isPrimitiveRoot_of_mem_primitiveRoots hξ) h).symm.toMulEquiv.isDomain _
  have h0 : (Pi.single ⟨ξ, hξ⟩ 1 : primitiveRoots n A → A⟦X⟧) * Pi.single ⟨η, hη⟩ 1 = 0 :=
    Pi.single_mul_single_of_ne (fun h ↦ hξη (congrArg Subtype.val h)) _ _
  simpa using mul_eq_zero.1 h0

open scoped PowerSeries.WithPiTopology in
/-- The splitting into linear factors is continuous for the product topology on the coefficients,
whatever the topology on `A`. -/
@[fun_prop, continuity]
theorem continuous_taylorAtPrimitiveRootsEquiv [TopologicalSpace A] :
    Continuous (taylorAtPrimitiveRootsEquiv hζ h) :=
  (continuous_taylorAtPrimitiveRoots _).congr fun x ↦
    (taylorAtPrimitiveRootsEquiv_apply hζ h x).symm

open scoped PowerSeries.WithPiTopology in
/-- When `A` is discrete, the inverse of the splitting into linear factors is continuous for the
product topology on the coefficients. -/
@[fun_prop, continuity]
theorem continuous_taylorAtPrimitiveRootsEquiv_symm [TopologicalSpace A] [DiscreteTopology A] :
    Continuous (taylorAtPrimitiveRootsEquiv hζ h).symm := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero A {n}).tendsto_right_iff]
  intro f _
  obtain ⟨k, hk⟩ := exists_dvd_pow_of_forall_cyclotomic_dvd_pow
    (fun m hm _ ↦ ⟨1, by rw [Set.mem_singleton_iff.1 hm, pow_one]⟩) f.property
  -- If the first `k` coefficients of every `g ξ` vanish, `Φ_n ^ k` divides the preimage of `g`.
  have hev : ∀ᶠ g : primitiveRoots n A → A⟦X⟧ in 𝓝 0, ∀ ξ, ∀ m ∈ Finset.range k,
      PowerSeries.coeff m (g ξ) = 0 := by
    refine Filter.eventually_all.2 fun ξ ↦ (Finset.eventually_all _).2 fun m _ ↦ ?_
    have hc : Continuous fun g : primitiveRoots n A → A⟦X⟧ ↦ PowerSeries.coeff m (g ξ) :=
      (PowerSeries.WithPiTopology.continuous_coeff A m).comp (continuous_apply ξ)
    exact ((isOpen_discrete {0}).preimage hc).mem_nhds (by simp)
  filter_upwards [hev] with g hg
  have hdvd := (forall_X_pow_dvd_taylorAtPrimitiveRoots_iff hζ (k := k)
    (x := (taylorAtPrimitiveRootsEquiv hζ h).symm g)).1 fun ξ ↦ by
      rw [taylorAtPrimitiveRoots_taylorAtPrimitiveRootsEquiv_symm, PowerSeries.X_pow_dvd_iff]
      exact fun m hm ↦ hg ξ m (Finset.mem_range.2 hm)
  rw [← map_pow] at hdvd
  exact (proj_eq_zero_iff_dvd f _).2 ((_root_.map_dvd (fromPoly A {n}) hk).trans hdvd)

end Equiv

/-! ### Descent to one root -/

section Descent

variable [FaithfulSMul R A] {F : Type*} [CommRing F] [IsDomain F] [IsIntegrallyClosed F]
  [Algebra R F] [FaithfulSMul R F] {ζ ω : A}

variable (R) in
/-- **Expansions at primitive roots are conjugate.** Let `A` be an `n`-th cyclotomic extension of
`R`, a domain containing `R`, and let `Φ_n` be irreducible over an integrally closed domain
containing `R`. For primitive `n`-th roots of unity `ζ`, `ω` of `A`, some `R`-algebra automorphism
`σ` of `A` with `σ ζ = ω` carries the coefficients of the expansion of every `x ∈ R[q]^S` at `ζ` to
those of its expansion at `ω`. -/
theorem exists_algEquiv_taylorAt_eq_map [IsCyclotomicExtension {n} R A]
    (hirr : Irreducible (cyclotomic n F)) (hn : n ∈ S) (hζ : IsPrimitiveRoot ζ n)
    (hω : IsPrimitiveRoot ω n) :
    ∃ σ : A ≃ₐ[R] A, σ ζ = ω ∧ ∀ x : CycloCompletion R S,
      taylorAt hn ω hω.aeval_cyclotomic x =
        PowerSeries.map (σ : A →+* A) (taylorAt hn ζ hζ.aeval_cyclotomic x) := by
  obtain ⟨σ, rfl, -⟩ := hζ.existsUnique_algEquiv_apply_eq R hirr hω
  exact ⟨σ, rfl, fun x ↦ by
    simpa using taylorAt_algHom_apply hn hζ.aeval_cyclotomic (σ : A →ₐ[R] A) x⟩

/-- **The expansion vanishes at one primitive root if and only if it vanishes at all.** Let `A` be a
domain containing `R`, and let `Φ_n` be irreducible over an integrally closed domain containing `R`.
Then an element of `R[q]^S` has zero expansion at one primitive `n`-th root of unity of `A` exactly
when its expansions at all of them vanish. This can fail for the elements of `A[q]^S`: if `A` has two
primitive `n`-th roots of unity and the pairwise differences of all of them are units, the
expansions of the elements of `A[q]^{n}` at the different roots are independent of each other, by
`TauCeti.CycloCompletion.taylorAtPrimitiveRootsEquiv`. -/
theorem taylorAt_eq_zero_iff_taylorAtPrimitiveRoots_eq_zero (hirr : Irreducible (cyclotomic n F))
    (hn : n ∈ S) (hζ : IsPrimitiveRoot ζ n) {x : CycloCompletion R S} :
    taylorAt hn ζ hζ.aeval_cyclotomic x = 0 ↔ taylorAtPrimitiveRoots A hn x = 0 := by
  refine ⟨fun h ↦ funext fun ξ ↦ ?_, fun h ↦ ?_⟩
  · -- The expansion at `ζ` is injective on `R[q]^{n}`, so the restriction of `x` to `{n}` is zero.
    let K := FractionRing F
    have : FaithfulSMul R K := .trans R F K
    have hirrK : Irreducible (cyclotomic n K) := by
      rw [← map_cyclotomic n (algebraMap F K)]
      exact (cyclotomic.monic n F).irreducible_iff_irreducible_map_fraction_map.1 hirr
    have h0 : restrict R (Set.singleton_subset_iff.2 hn) x = 0 :=
      taylorAt_injective_of_irreducible (Relation.isChainConnectedOn_singleton n)
        (Set.mem_singleton n) hirrK hζ.aeval_cyclotomic (by rw [taylorAt_restrict, h, map_zero])
    rw [taylorAtPrimitiveRoots_apply, Pi.zero_apply,
      ← taylorAt_restrict (Set.singleton_subset_iff.2 hn) (Set.mem_singleton n), h0, map_zero]
  · simpa using congrFun h ⟨ζ, (mem_primitiveRoots (NeZero.pos n)).2 hζ⟩

end Descent

end TauCeti.CycloCompletion
