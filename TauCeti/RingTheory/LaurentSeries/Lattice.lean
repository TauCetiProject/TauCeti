/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import TauCeti.RingTheory.HahnSeries.CoeffIdeal
public import TauCeti.RingTheory.LaurentSeries.Convergence
public import TauCeti.Topology.Algebra.ZeroSequenceOfUnits
import Mathlib.Data.Fintype.Order
import TauCeti.RingTheory.HahnSeries.Addition
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Multiplication
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The lattices `U_a` of Laurent series

For a module `V` over a semiring `R`, this file defines the `R`-submodules

`U_a(V) = Xᵃ V⟦X⟧ = {f | f.coeff n = 0 for all n < a}`

of `V`-valued Laurent series `HahnSeries ℤ V`. They decrease in `a`, exhaust all series and meet
in `0`. For `V = R` they are the translates `Xᵃ R⟦X⟧` of the power series, they multiply as
`U_a U_b ⊆ U_{a + b}`, and over a field they are the closed balls of the valuation topology.

For coefficients in an `R`-module, the quotient `U_a(V) / (U_a(V) ∩ U_b(V))` records exactly
the coefficients at the exponents `a ≤ n < b`. It is thus a finite product of copies of `V`,
with dimension `(b - a).toNat * Module.finrank R V` when `V` is finite free and `R` satisfies
the strong rank condition. The construction uses coefficients directly, without choosing a
basis of `V`.

The same lattices and finite jets on `HahnModule ℤ R V` are obtained through the
coefficient-preserving comparison `HahnModule.ofLinearEquiv`. This allows finite jets to be
used together with the action of scalar Laurent series on module-valued Laurent series.

The lattices also topologize `V((t)) = HahnModule ℤ R V`: its topology is the one for which the
`U_a(V)` form a basis of neighbourhoods of zero. The coefficients carry no topology here, so this
is the analogue for a discrete coefficient module of the valuation topology of a Laurent-series
field. It is a Hausdorff linear topology, and the lattices are open. Finite sums of monomials
are dense, so continuous linear maps out of `V((t))` are determined by their values on monomials,
and a linear map to a discrete module is continuous exactly when it vanishes on some lattice.
The associated additive uniformity is complete for every coefficient module: Cauchy filters
stabilize all coefficients below each exponent bound.
Applying a linear map to every coefficient gives `LinearMap.hahnModuleMap`, a continuous map
preserving every lattice; these maps respect identities, composition, and monomials.
Taking the coefficient at a fixed exponent is a linear map `HahnModule.coeffLinearMap`, continuous
for every topology on `V`.
Convolution `R((t)) × V((t)) → V((t))` is jointly continuous.

For every ring `R` the lattices `U_a(R)` are a basis of neighbourhoods of zero for a ring topology
on `R⸨X⸩` itself, `TauCeti.LaurentSeries.latticeTopology R`. Over a field it is the valuation
topology.

## Main definitions

* `TauCeti.LaurentSeries.lattice R V a`: the `R`-submodule `U_a(V)`.
* `TauCeti.LaurentSeries.latticeQuotient R V a b`: the finite-jet module.
* `TauCeti.LaurentSeries.latticeQuotientEquiv R V a b`: coefficients on `[a, b)` identify the
  finite-jet quotient with `Finset.Ico a b → V`.
* `TauCeti.HahnModule.lattice`, `TauCeti.HahnModule.latticeQuotient` and
  `TauCeti.HahnModule.latticeQuotientEquiv`:
  the corresponding lattice and finite-jet comparison on `HahnModule ℤ R V`.
* The lattice topology on `HahnModule ℤ R V`, an instance.
* `TauCeti.LaurentSeries.latticeTopology R`: the lattice topology on `R⸨X⸩`, not an instance.

## Main results

* `TauCeti.LaurentSeries.single_mem_lattice_iff`: the monomial `v Xⁿ` lies in `U_a(V)` exactly
  when `v = 0` or `a ≤ n`.
* `TauCeti.LaurentSeries.iSup_lattice`, `TauCeti.LaurentSeries.iInf_lattice`: the lattices
  exhaust all series and meet in `0`.
* `TauCeti.LaurentSeries.iterate_derivative_mem_lattice`: the `i`-th derivative maps `U_a(V)`
  into `U_{a - i}(V)`, and `TauCeti.LaurentSeries.derivative_mem_lattice` is the case `i = 1`.
* `TauCeti.LaurentSeries.sub_sum_single_mem_lattice`: a series in `U_a(V)` agrees with its
  truncation at the exponents `[a, b)` modulo `U_b(V)`.
* `TauCeti.LaurentSeries.linearMap_ext_single_of_lattice`,
  `TauCeti.LaurentSeries.linearMap_ext_single_one_of_lattice`: a linear map on series is determined
  by its values on a lattice and on the monomials.
* `TauCeti.LaurentSeries.truncLT_eq_zero_of_mem_lattice`,
  `TauCeti.LaurentSeries.sub_truncLT_mem_lattice`: the part of a series with exponents below `a`.
* `TauCeti.LaurentSeries.mem_lattice_iff_exists`: `U_a(R) = Xᵃ R⟦X⟧`,
  `TauCeti.LaurentSeries.mem_lattice_iff_mem_span_singleton`: over a commutative semiring it is the
  `R⟦X⟧`-span of `Xᵃ`, and
  `TauCeti.LaurentSeries.mem_image_ofPowerSeries_span_X_pow_iff`: for `N : ℕ`, `U_N(R)` is the
  image of the ideal `Xᴺ R⟦X⟧`.
* `TauCeti.LaurentSeries.mapRingHom_mem_lattice`: coefficient maps respect the lattices.
* `TauCeti.LaurentSeries.mul_mem_lattice`: `U_a U_b ⊆ U_{a + b}`, and
  `TauCeti.LaurentSeries.coeff_mul_of_mem_lattice`: the coefficient of `Xᵃ⁺ᵇ` of such a product.
* `TauCeti.LaurentSeries.mul_mem_lattice_add_one_iff`: such a product lies in `U_{a + b + 1}`
  exactly when the product of the coefficients of `Xᵃ` and `Xᵇ` vanishes.
* `TauCeti.LaurentSeries.truncLT_mul_of_truncLT_mul_truncLT_eq_zero`: `f g` and `f g₋ + f₋ g` have
  the same part below `a + b` when the truncations `f₋` below `a` and `g₋` below `b` have product
  zero.
* `TauCeti.LaurentSeries.truncLT_mul_sub_mem_coeffIdeal_inf_lattice`: for an ideal `I` of square
  zero, truncation is a derivation up to `I⟦X⟧` on the series that are positive modulo `I`.
* `TauCeti.LaurentSeries.exists_forall_apply_mem_lattice`: for `k`-algebra maps to `R⸨X⸩`,
  lattice bounds on a family of algebra generators give lattice bounds on every element,
  uniformly in the coefficient algebra `R`.
* `TauCeti.LaurentSeries.mem_lattice_iff_valuation_le`: over a field, `U_a` is a closed
  valuation ball.
* `TauCeti.LaurentSeries.hasBasis_nhds_zero_lattice`: the lattices form a neighbourhood basis
  of zero in the valuation topology.
* `TauCeti.LaurentSeries.finrank_latticeQuotient`,
  `TauCeti.HahnModule.finrank_latticeQuotient`: finite jets have `finrank` equal to
  `(b - a).toNat * Module.finrank R V`.
* `TauCeti.HahnModule.hasBasis_nhds_zero_lattice`: the lattices form a neighbourhood basis of
  zero in `HahnModule ℤ R V`.
* `TauCeti.HahnModule.dense_span_single`, `TauCeti.HahnModule.continuousLinearMap_ext_single`:
  the monomials `v tⁿ` span a dense submodule, so they determine continuous linear maps.
* `TauCeti.HahnModule.continuous_coeffLinearMap`: the coefficient maps are continuous.
* `LinearMap.continuous_iff_exists_hahnModule_lattice_le_ker`: a linear map to a discrete module
  is continuous exactly when it vanishes on some lattice.
* `HahnModule.continuous_of_symm_smul`: the product of a Laurent series and a module-valued one is
  jointly continuous.
* `TauCeti.LaurentSeries.isTopologicalRing_latticeTopology`: the lattice topology on `R⸨X⸩` is a
  ring topology.
* `TauCeti.LaurentSeries.continuousSMul_latticeTopology_iff`: joint continuity of an action of
  `R⸨X⸩` in terms of the topology of `HahnModule ℤ R R`.
* `TauCeti.LaurentSeries.hasZeroSequenceOfUnits_latticeTopology`: some sequence of units of `R⸨X⸩`
  tends to zero in the lattice topology, for example `Xⁿ`.
* `TauCeti.LaurentSeries.latticeTopology_eq`: comparison with the valuation topology over a field.
-/

public section

open HahnSeries Filter Topology
open scoped LaurentSeries PowerSeries

namespace TauCeti.LaurentSeries

section Module

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- The lattice `U_a(V) = Xᵃ V⟦X⟧` of `V`-valued Laurent series whose coefficients vanish at
every exponent below `a`, as an `R`-submodule of `HahnSeries ℤ V`. -/
def lattice (a : ℤ) : Submodule R (HahnSeries ℤ V) where
  carrier := {f | ∀ n < a, f.coeff n = 0}
  add_mem' hf hg n hn := by rw [coeff_add, hf n hn, hg n hn, add_zero]
  zero_mem' _ _ := coeff_zero
  smul_mem' r f hf n hn := by rw [coeff_smul, hf n hn, smul_zero]

variable {R V}

/-- Membership in `U_a(V)` is the vanishing of every coefficient below `a`. -/
theorem mem_lattice_iff {a : ℤ} {f : HahnSeries ℤ V} :
    f ∈ lattice R V a ↔ ∀ n < a, f.coeff n = 0 :=
  Iff.rfl

/-- Membership in `U_a(V)` is the order bound `a ≤ ord f`. -/
theorem mem_lattice_iff_le_orderTop {a : ℤ} {f : HahnSeries ℤ V} :
    f ∈ lattice R V a ↔ (a : WithTop ℤ) ≤ f.orderTop := by
  rw [mem_lattice_iff, le_orderTop_iff_forall]
  simp only [WithTop.coe_lt_coe]

/-- A finite family of Laurent series has a common lower bound on its exponents. -/
theorem exists_forall_mem_lattice (R : Type*) {V ι : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [Finite ι] (x : ι → HahnSeries ℤ V) :
    ∃ a : ℤ, ∀ i, x i ∈ lattice R V a := by
  obtain ⟨a, ha⟩ := Finite.bddBelow_range (fun i ↦ (x i).order)
  refine ⟨a, fun i ↦ mem_lattice_iff_le_orderTop.mpr ?_⟩
  have hi : a ≤ (x i).order := ha (Set.mem_range_self i)
  by_cases hx : x i = 0
  · simp [hx]
  · rwa [← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_le_coe]

/-- A series in `U_a(V)` has zero coefficient at every exponent below `a`. -/
theorem coeff_eq_zero_of_mem_lattice {a n : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a)
    (hn : n < a) : f.coeff n = 0 :=
  hf n hn

/-- The monomial `v Xⁿ` lies in `U_a(V)` once `a ≤ n`. -/
theorem single_mem_lattice {a n : ℤ} (h : a ≤ n) (v : V) : single n v ∈ lattice R V a :=
  fun _ hm ↦ coeff_single_of_ne (by omega)

/-- The monomial `v Xⁿ` lies in `U_a(V)` exactly when `v = 0` or `a ≤ n`. -/
@[simp]
theorem single_mem_lattice_iff {a n : ℤ} {v : V} : single n v ∈ lattice R V a ↔ v = 0 ∨ a ≤ n := by
  refine ⟨fun h ↦ or_iff_not_imp_right.mpr fun hn ↦ ?_, ?_⟩
  · simpa using h n (not_le.mp hn)
  · rintro (rfl | h)
    · rw [single_eq_zero]
      exact zero_mem _
    · exact single_mem_lattice h v

/-- The lattices decrease as the exponent bound increases. -/
theorem lattice_antitone : Antitone (lattice R V) :=
  fun _ _ h _ hf n hn ↦ hf n (hn.trans_le h)

/-- For a nontrivial module `V`, `U_b(V) ⊆ U_a(V)` exactly when `a ≤ b`. -/
theorem lattice_le_lattice_iff [Nontrivial V] {a b : ℤ} :
    lattice R V b ≤ lattice R V a ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ lattice_antitone h⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  simpa [hv] using h (single_mem_lattice le_rfl v)

/-- Every `V`-valued Laurent series lies in some lattice `U_a(V)`. -/
theorem iSup_lattice : ⨆ a, lattice R V a = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ Submodule.mem_iSup_of_mem f.order fun _ hn ↦
    coeff_eq_zero_of_lt_order hn

/-- Only `0` lies in every lattice `U_a(V)`. -/
theorem iInf_lattice : ⨅ a, lattice R V a = ⊥ := by
  refine eq_bot_iff.mpr fun f hf ↦ ?_
  rw [Submodule.mem_iInf] at hf
  rw [Submodule.mem_bot]
  ext n
  exact hf (n + 1) n (Int.lt_succ n)

/-- Two series of `U_a(V)` are equal once their coefficients agree at every exponent `n ≥ a`. -/
theorem eq_of_mem_lattice_of_coeff_eq {a : ℤ} {f f' : HahnSeries ℤ V} (hf : f ∈ lattice R V a)
    (hf' : f' ∈ lattice R V a) (h : ∀ n, a ≤ n → f.coeff n = f'.coeff n) : f = f' := by
  ext n
  obtain hn | hn := lt_or_ge n a
  · rw [hf n hn, hf' n hn]
  · exact h n hn

/-- A series of `U_a(V)` lies in `U_{a + 1}(V)` exactly when its coefficient of `Xᵃ` vanishes. -/
theorem mem_lattice_add_one_iff {a : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a) :
    f ∈ lattice R V (a + 1) ↔ f.coeff a = 0 := by
  refine ⟨fun h ↦ h a (Int.lt_succ a), fun h n hn ↦ ?_⟩
  obtain hn | rfl := (Int.lt_add_one_iff.1 hn).lt_or_eq
  · exact hf n hn
  · exact h

/-- The `i`-th derivative maps the lattice `U_a(V)` of `V`-valued Laurent series into
`U_(a - i)(V)`. -/
theorem iterate_derivative_mem_lattice {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    {a : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a) (i : ℕ) :
    (_root_.LaurentSeries.derivative R)^[i] f ∈ lattice R V (a - i) := by
  refine mem_lattice_iff.2 fun n hn ↦ ?_
  rw [_root_.LaurentSeries.derivative_iterate_coeff,
    coeff_eq_zero_of_mem_lattice hf (by lia), smul_zero]

/-- The derivative maps the lattice `U_a(V)` of `V`-valued Laurent series into `U_(a - 1)(V)`. -/
theorem derivative_mem_lattice {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    {a : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a) :
    _root_.LaurentSeries.derivative R f ∈ lattice R V (a - 1) := by
  simpa using iterate_derivative_mem_lattice hf 1

/-- **Truncation of a series of bounded order.** A series of order at least `a` agrees with its
finite truncation at the exponents `[a, b)` modulo `U_b(V)`. -/
theorem sub_sum_single_mem_lattice {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    {a : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a) (b : ℤ) :
    f - ∑ n ∈ Finset.Ico a b, single n (f.coeff n) ∈ lattice R V b := by
  refine mem_lattice_iff.2 fun m hm ↦ ?_
  rw [coeff_sub, coeff_sum, sub_eq_zero,
    Finset.sum_eq_single m (fun n _ hn ↦ coeff_single_of_ne hn.symm), coeff_single_same]
  intro hmem
  rw [coeff_single_same, mem_lattice_iff.1 hf m]
  rw [Finset.mem_Ico, not_and_or, not_le] at hmem
  exact hmem.resolve_right (by omega)

/-- Two linear maps on Laurent series which agree on some lattice and on all monomials are equal. No
topology is needed on the target: by subtracting finitely many monomials, every series is moved into
the lattice. -/
theorem linearMap_ext_single_of_lattice {R V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [AddCommMonoid W] [Module R W] {f g : HahnSeries ℤ V →ₗ[R] W} {a : ℤ}
    (ha : ∀ x ∈ lattice R V a, f x = g x)
    (h : ∀ (n : ℤ) (v : V), f (single n v) = g (single n v)) : f = g := by
  ext x
  obtain ⟨b, hb⟩ := exists_forall_mem_lattice R fun _ : Unit ↦ x
  rw [← sub_add_cancel x (∑ n ∈ Finset.Ico b a, single n (x.coeff n)), map_add, map_add,
    ha _ (sub_sum_single_mem_lattice (hb ()) a), map_sum, map_sum]
  simp only [h]

/-- Two linear maps on the Laurent series over `R` which agree on some lattice and on the monomials
`Xⁿ` are equal. -/
theorem linearMap_ext_single_one_of_lattice {R W : Type*} [Ring R] [AddCommMonoid W] [Module R W]
    {f g : R⸨X⸩ →ₗ[R] W} {a : ℤ} (ha : ∀ x ∈ lattice R R a, f x = g x)
    (h : ∀ n : ℤ, f (single n 1) = g (single n 1)) : f = g :=
  linearMap_ext_single_of_lattice ha fun n r ↦ by
    rw [← mul_one r, ← smul_eq_mul, hahnSeries_single_smul, map_smul, map_smul, h]

/-- The part of a series with exponents below `a` vanishes if the series has order at least `a`. -/
theorem truncLT_eq_zero_of_mem_lattice {a : ℤ} {f : HahnSeries ℤ V} (hf : f ∈ lattice R V a) :
    truncLT a f = 0 := by
  ext m
  simpa using mem_lattice_iff.1 hf m

/-- Removing the part of a series with exponents below `a` leaves a series of order at least `a`. -/
theorem sub_truncLT_mem_lattice {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (a : ℤ) (f : HahnSeries ℤ V) : f - truncLT a f ∈ lattice R V a :=
  mem_lattice_iff.2 fun m hm ↦ by simp [hm]

end Module

section Ring

variable {R : Type*} [Semiring R]

/-- The lattices multiply as `U_a U_b ⊆ U_{a + b}`. -/
theorem mul_mem_lattice {k : Type*} [Semiring k] [Module k R] {a b : ℤ} {f g : R⸨X⸩}
    (hf : f ∈ lattice k R a) (hg : g ∈ lattice k R b) : f * g ∈ lattice k R (a + b) := by
  rw [mem_lattice_iff_le_orderTop] at hf hg ⊢
  exact (WithTop.coe_add a b ▸ add_le_add hf hg).trans orderTop_add_le_mul

/-- A formal power series lies in `U_0`. -/
theorem coe_powerSeries_mem_lattice_zero (p : R⟦X⟧) : (p : R⸨X⸩) ∈ lattice R R 0 :=
  fun n hn ↦ by rw [PowerSeries.coeff_coe, ite_eq_left hn]

/-- The lattice `U_a` is `Xᵃ R⟦X⟧`: its members are the series `Xᵃ p` with `p` a power
series. -/
theorem mem_lattice_iff_exists {a : ℤ} {f : R⸨X⸩} :
    f ∈ lattice R R a ↔ ∃ p : R⟦X⟧, single a 1 * (p : R⸨X⸩) = f := by
  refine ⟨fun hf ↦ exists_single_mul_of_le_orderTop (mem_lattice_iff_le_orderTop.mp hf), ?_⟩
  rintro ⟨p, rfl⟩
  simpa using mul_mem_lattice (single_mem_lattice (R := R) (le_refl a) (1 : R))
    (coe_powerSeries_mem_lattice_zero p)

/-- The lattice `U_a` is the `R⟦X⟧`-submodule of `R⸨X⸩` generated by `Xᵃ`. -/
theorem mem_lattice_iff_mem_span_singleton {R : Type*} [CommSemiring R] {a : ℤ} {f : R⸨X⸩} :
    f ∈ lattice R R a ↔ f ∈ Submodule.span R⟦X⟧ {(single a 1 : R⸨X⸩)} := by
  simp_rw [mem_lattice_iff_exists, Submodule.mem_span_singleton, Algebra.smul_def, mul_comm,
    _root_.LaurentSeries.coe_algebraMap]

/-- Applying a ring homomorphism to all coefficients maps `U_a(R)` into `U_a(S)`. -/
theorem mapRingHom_mem_lattice {S : Type*} [Semiring S] (φ : R →+* S) {a : ℤ} {f : R⸨X⸩}
    (hf : f ∈ lattice R R a) : mapRingHom φ f ∈ lattice S S a :=
  mem_lattice_iff_le_orderTop.mpr <|
    (mem_lattice_iff_le_orderTop.mp hf).trans (orderTop_le_orderTop_mapRingHom f φ)

/-- The lattice `U_N`, for `N : ℕ`, is the image of the ideal `Xᴺ R⟦X⟧` of power series: a
Laurent series comes from a multiple of `X ^ N` exactly when its coefficients of degree below `N`
vanish. -/
theorem mem_image_ofPowerSeries_span_X_pow_iff {N : ℕ} {f : R⸨X⸩} :
    f ∈ ofPowerSeries ℤ R '' (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ N} : Set R⟦X⟧) ↔
      f ∈ lattice R R N := by
  simp_rw [mem_lattice_iff_exists, Set.mem_image, SetLike.mem_coe, Ideal.mem_span_singleton',
    ← ofPowerSeries_X_pow, ← map_mul, PowerSeries.X_pow_mul]
  exact ⟨fun ⟨_, ⟨p, hp⟩, hf⟩ ↦ ⟨p, hp ▸ hf⟩, fun ⟨p, hp⟩ ↦ ⟨_, ⟨p, rfl⟩, hp⟩⟩

/-- The lattice `U_0` consists of the formal power series. -/
theorem mem_lattice_zero_iff {f : R⸨X⸩} : f ∈ lattice R R 0 ↔ ∃ p : R⟦X⟧, (p : R⸨X⸩) = f := by
  simp only [mem_lattice_iff_exists, single_zero_one, one_mul]

/-- The coefficient of `Xᵃ⁺ᵇ` in a product of series of `U_a` and `U_b` is the product of their
coefficients of `Xᵃ` and `Xᵇ`. -/
theorem coeff_mul_of_mem_lattice {a b : ℤ} {f g : R⸨X⸩} (hf : f ∈ lattice R R a)
    (hg : g ∈ lattice R R b) : (f * g).coeff (a + b) = f.coeff a * g.coeff b :=
  coeff_mul_add_of_forall_le (fun _ hi ↦ not_lt.1 fun h ↦ hi (hf _ h))
    fun _ hj ↦ not_lt.1 fun h ↦ hj (hg _ h)

/-- A product of series of `U_a` and `U_b` lies in `U_{a + b + 1}` exactly when the product of
their coefficients of `Xᵃ` and `Xᵇ` vanishes. -/
theorem mul_mem_lattice_add_one_iff {a b : ℤ} {f g : R⸨X⸩} (hf : f ∈ lattice R R a)
    (hg : g ∈ lattice R R b) : f * g ∈ lattice R R (a + b + 1) ↔ f.coeff a * g.coeff b = 0 := by
  rw [mem_lattice_add_one_iff (mul_mem_lattice hf hg), coeff_mul_of_mem_lattice hf hg]

/-- **Truncation is a derivation modulo `U_{a+b}`.** If the part `f₋` of `f` below `a` and the part
`g₋` of `g` below `b` have product zero, then `f g` and `f g₋ + f₋ g` have the same part below
`a + b`. -/
theorem truncLT_mul_of_truncLT_mul_truncLT_eq_zero {R : Type*} [Ring R] {a b : ℤ} {f g : R⸨X⸩}
    (h : truncLT a f * truncLT b g = 0) :
    truncLT (a + b) (f * g) = truncLT (a + b) (f * truncLT b g + truncLT a f * g) := by
  have hfg : f * g = (f - truncLT a f) * (g - truncLT b g) +
      (f * truncLT b g + truncLT a f * g) := by
    rw [sub_mul, mul_sub, mul_sub, h]
    abel
  conv_lhs => rw [hfg]
  rw [truncLT_add, truncLT_eq_zero_of_mem_lattice (mul_mem_lattice (k := R)
    (sub_truncLT_mem_lattice a f) (sub_truncLT_mem_lattice b g)), zero_add]

/-- Let `I * J = ⊥`. A series of `U_a` with coefficients in `I`, times a series whose part below `b`
has coefficients in `J`, is a series of `U_{a + b}` with coefficients in `I`. -/
theorem mul_mem_coeffIdeal_inf_lattice {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    {I J : Ideal R} (hIJ : I * J = ⊥) {a b : ℤ} {f g : R⸨X⸩}
    (hf : f ∈ (coeffIdeal I).restrictScalars k ⊓ lattice k R a) (hg : truncLT b g ∈ coeffIdeal J) :
    f * g ∈ (coeffIdeal I).restrictScalars k ⊓ lattice k R (a + b) := by
  have hfI : f ∈ coeffIdeal I := (Submodule.restrictScalars_mem k _ _).1 hf.1
  refine ⟨(Submodule.restrictScalars_mem k _ _).2 (Ideal.mul_mem_right _ _ hfI), ?_⟩
  have h := mul_mem_lattice hf.2 (sub_truncLT_mem_lattice b g)
  rwa [mul_sub, mul_eq_zero_of_mem_coeffIdeal hIJ hfI hg, sub_zero] at h

/-- Let `I * I = ⊥`. On series that are positive modulo `I`, truncation is a derivation up to
positive series with coefficients in `I`. More generally, the parts may be taken below any `a` and
`b`. -/
theorem truncLT_mul_sub_mem_coeffIdeal_inf_lattice {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] {I : Ideal R} (hI : I * I = ⊥) {a b : ℤ} {f g : R⸨X⸩}
    (hf : truncLT a f ∈ coeffIdeal I) (hg : truncLT b g ∈ coeffIdeal I) :
    truncLT (a + b) (f * g) - (f * truncLT b g + truncLT a f * g) ∈
      (coeffIdeal I).restrictScalars k ⊓ lattice k R (a + b) := by
  have hz := add_mem (Ideal.mul_mem_left _ f hg) (Ideal.mul_mem_right g _ hf)
  rw [truncLT_mul_of_truncLT_mul_truncLT_eq_zero (mul_eq_zero_of_mem_coeffIdeal hI hf hg)]
  exact ⟨(Submodule.restrictScalars_mem k _ _).2 (sub_mem (truncLT_mem_coeffIdeal _ hz) hz),
    mem_lattice_iff.2 fun n hn ↦ by simp [hn]⟩

/-- Over a field, `U_a` is the closed valuation ball `{f | v f ≤ exp (-a)}`. -/
theorem mem_lattice_iff_valuation_le {K : Type*} [Field K] {a : ℤ} {f : K⸨X⸩} :
    f ∈ lattice K K a ↔ Valued.v f ≤ WithZero.exp (-a) :=
  (_root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).symm

end Ring

section Algebra

attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

variable {k : Type u} {H : Type v} [CommSemiring k] [Semiring H] [Algebra k H] {ι : Type*}
  (x : ι → H)

/-- Lattice bounds on a generating family propagate to every element, uniformly in the
coefficient algebra: for each `h : H` there is `d` such that every `k`-algebra map
`g : H → R⸨X⸩` sending all `x i` into `X^(-N) R⟦X⟧` sends `h` into `X^(-N d) R⟦X⟧`. For `N = 0`
this says that `g` then takes values in `R⟦X⟧`. -/
theorem exists_forall_apply_mem_lattice (hx : Algebra.adjoin k (Set.range x) = ⊤) (N : ℕ)
    (h : H) : ∃ d : ℕ, ∀ (R : Type w) [Semiring R] [Algebra k R] (g : H →ₐ[k] R⸨X⸩),
      (∀ i, g (x i) ∈ lattice R R (-N)) → g h ∈ lattice R R (-(N * d : ℕ)) := by
  have hh : h ∈ Algebra.adjoin k (Set.range x) := hx ▸ Algebra.mem_top
  induction hh using Algebra.adjoin_induction with
  | mem h hh =>
    obtain ⟨i, rfl⟩ := hh
    exact ⟨1, fun R _ _ g hg ↦ by simpa using hg i⟩
  | algebraMap c =>
    refine ⟨0, fun R _ _ g _ ↦ ?_⟩
    rw [AlgHom.commutes, HahnSeries.algebraMap_apply, mul_zero, Nat.cast_zero, neg_zero]
    exact single_mem_lattice le_rfl _
  | add a b _ _ ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    refine ⟨max d e, fun R _ _ g hg ↦ ?_⟩
    have hd' : N * d ≤ N * max d e := Nat.mul_le_mul_left _ (le_max_left _ _)
    have he' : N * e ≤ N * max d e := Nat.mul_le_mul_left _ (le_max_right _ _)
    rw [map_add]
    exact add_mem (lattice_antitone (by omega) (hd R g hg))
      (lattice_antitone (by omega) (he R g hg))
  | mul a b _ _ ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    refine ⟨d + e, fun R _ _ g hg ↦ ?_⟩
    rw [map_mul, Nat.mul_add, Nat.cast_add, neg_add]
    exact mul_mem_lattice (hd R g hg) (he R g hg)

end Algebra

/-- The lattices `U_a` form a neighbourhood basis of zero for the Laurent valuation topology. -/
theorem hasBasis_nhds_zero_lattice {K : Type*} [Field K] :
    (nhds (0 : K⸨X⸩)).HasBasis (fun _ : ℤ ↦ True)
      (fun a ↦ (lattice K K a : Set K⸨X⸩)) := by
  have heq : nhds (0 : K⸨X⸩) = ⨅ a : ℤ, 𝓟 (lattice K K a : Set K⸨X⸩) := by
    apply le_antisymm
    · refine le_iInf fun a ↦ le_principal_iff.mpr ?_
      filter_upwards [(tendsto_laurentSeries_iff_orderTop_sub (K := K) id 0).mp
        tendsto_id a] with f hf
      exact mem_lattice_iff_le_orderTop.mpr (by simpa using hf)
    · exact (tendsto_laurentSeries_iff_orderTop_sub id 0).mpr fun a ↦ by
        simp only [id_eq, sub_zero]
        exact mem_iInf_of_mem a (mem_principal.mpr fun _ hf ↦
          mem_lattice_iff_le_orderTop.mp hf)
  rw [heq]
  exact Filter.hasBasis_iInf_principal fun a b ↦
    ⟨max a b, lattice_antitone (le_max_left a b), lattice_antitone (le_max_right a b)⟩

/-- A family of finite tuples converges to zero if and only if it eventually lies in every
Laurent lattice in all coordinates. -/
theorem tendsto_zero_iff_eventually_mem_lattice {K ι α : Type*} [Field K] [Finite ι]
    {l : Filter α} {f : α → ι → K⸨X⸩} :
    Tendsto f l (𝓝 0) ↔ ∀ a : ℤ, ∀ᶠ n in l, ∀ i, f n i ∈ lattice K K a := by
  simp only [tendsto_pi_nhds, Pi.zero_apply, hasBasis_nhds_zero_lattice.tendsto_right_iff,
    true_implies, SetLike.mem_coe, Filter.eventually_all]
  exact forall_comm

section Coefficients

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- The coefficient map `U_a(V) → V^{[a, b)}`, whose kernel is `U_a(V) ∩ U_b(V)`. -/
private noncomputable def latticeCoeff (a b : ℤ) : lattice R V a →ₗ[R] Finset.Ico a b → V :=
  LinearMap.pi fun k ↦ (coeff.linearMap (k : ℤ)).comp (lattice R V a).subtype

private theorem latticeCoeff_apply (a b : ℤ) (f : lattice R V a) (k : Finset.Ico a b) :
    latticeCoeff R V a b f k = (f : HahnSeries ℤ V).coeff k := by
  simp [latticeCoeff]

private theorem ker_latticeCoeff (a b : ℤ) :
    LinearMap.ker (latticeCoeff R V a b) = (lattice R V b).comap (lattice R V a).subtype := by
  ext ⟨f, hf⟩
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_lattice_iff,
    funext_iff, latticeCoeff_apply, Pi.zero_apply, Subtype.forall,
    Finset.mem_Ico]
  exact ⟨fun h n hn ↦ (lt_or_ge n a).elim (coeff_eq_zero_of_mem_lattice hf) fun han ↦ h n ⟨han, hn⟩,
    fun h n hn ↦ h n hn.2⟩

private theorem latticeCoeff_surjective (a b : ℤ) : Function.Surjective (latticeCoeff R V a b) := by
  intro c
  refine ⟨⟨∑ k : Finset.Ico a b, single (k : ℤ) (c k), Submodule.sum_mem _ fun k _ ↦
    single_mem_lattice (Finset.mem_Ico.mp k.property).1 _⟩, funext fun k ↦ ?_⟩
  rw [latticeCoeff_apply, coeff_sum, Finset.sum_eq_single k
    (fun j _ hj ↦ coeff_single_of_ne (Subtype.coe_ne_coe.mpr hj.symm)) (by simp), coeff_single_same]

end Coefficients

section Quotient

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- The finite-jet module `U_a(V) / (U_a(V) ∩ U_b(V))` of classes of series in `U_a(V)`.
Two series define the same class when their difference lies in `U_b(V)`; the quotient is zero
when `b ≤ a`. -/
abbrev latticeQuotient (a b : ℤ) :=
  lattice R V a ⧸ (lattice R V b).comap (lattice R V a).subtype

/-- The coefficients at `a ≤ n < b` identify `U_a(V) / (U_a(V) ∩ U_b(V))` with functions
on these exponents. -/
noncomputable def latticeQuotientEquiv (a b : ℤ) :
    latticeQuotient R V a b ≃ₗ[R] (Finset.Ico a b → V) :=
  (Submodule.quotEquivOfEq _ _ (ker_latticeCoeff R V a b).symm).trans
    ((latticeCoeff R V a b).quotKerEquivOfSurjective (latticeCoeff_surjective R V a b))

/-- The class of `f ∈ U_a(V)` in the lattice quotient corresponds to the coefficients of `f` at the
exponents `a ≤ n < b`. -/
@[simp]
theorem latticeQuotientEquiv_mk (a b : ℤ) (f : lattice R V a) (k : Finset.Ico a b) :
    latticeQuotientEquiv R V a b (Submodule.Quotient.mk f) k = (f : HahnSeries ℤ V).coeff k := by
  rw [latticeQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, latticeCoeff_apply]

/-- The function supported at one exponent `a ≤ k < b` corresponds to the class of the monomial
`v Xᵏ` in the lattice quotient. -/
@[simp]
theorem latticeQuotientEquiv_symm_single (a b : ℤ) (k : Finset.Ico a b) (v : V) :
    (latticeQuotientEquiv R V a b).symm (Pi.single k v) =
      Submodule.Quotient.mk ⟨single (k : ℤ) v, single_mem_lattice (Finset.mem_Ico.mp k.property).1
          v⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [latticeQuotientEquiv_mk]
  obtain rfl | hjk := eq_or_ne j k
  · rw [coeff_single_same, Pi.single_eq_same]
  · rw [coeff_single_of_ne (Subtype.coe_ne_coe.mpr hjk), Pi.single_eq_of_ne hjk]

/-- The lattice quotient is free when `V` is free, via its coefficients at `a ≤ n < b`. -/
instance [Module.Free R V] (a b : ℤ) :
    Module.Free R (latticeQuotient R V a b) :=
  .of_equiv (latticeQuotientEquiv R V a b).symm

/-- The lattice quotient is finite when `V` is finite, via its coefficients at `a ≤ n < b`. -/
instance [Module.Finite R V] (a b : ℤ) :
    Module.Finite R (latticeQuotient R V a b) :=
  .equiv (latticeQuotientEquiv R V a b).symm

/-- The finite-jet quotient has `finrank` equal to the interval length times that of `V`. -/
theorem finrank_latticeQuotient [StrongRankCondition R] [Module.Free R V]
    (a b : ℤ) :
    Module.finrank R (latticeQuotient R V a b) =
      (b - a).toNat * Module.finrank R V := by
  rw [(latticeQuotientEquiv R V a b).finrank_eq]
  simp only [Module.finrank, rank_fun_eq_lift_mul, Cardinal.toNat_mul,
    Cardinal.toNat_natCast, Cardinal.toNat_lift, Fintype.card_coe, Int.card_Ico]

end Quotient

end TauCeti.LaurentSeries

namespace TauCeti.HahnModule

open _root_.HahnModule

section Lattice

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- The `R`-linear lattice of module-valued Laurent series with zero coefficients below `a`. -/
noncomputable def lattice (a : ℤ) : Submodule R (HahnModule ℤ R V) :=
  (TauCeti.LaurentSeries.lattice R V a).comap (ofLinearEquiv R).symm.toLinearMap

/-- Membership in the Hahn-module lattice is coefficientwise vanishing below its bound. -/
theorem mem_lattice_iff {a : ℤ} {f : HahnModule ℤ R V} :
    f ∈ lattice R V a ↔ ∀ n < a, ((of R).symm f).coeff n = 0 := by
  simp [lattice, TauCeti.LaurentSeries.mem_lattice_iff]

/-- Membership in the Hahn-module lattice is the order bound `a ≤ ord f`. -/
theorem mem_lattice_iff_le_orderTop {a : ℤ} {f : HahnModule ℤ R V} :
    f ∈ lattice R V a ↔ (a : WithTop ℤ) ≤ ((of R).symm f).orderTop := by
  rw [mem_lattice_iff, ← LaurentSeries.mem_lattice_iff (R := R),
    LaurentSeries.mem_lattice_iff_le_orderTop]

/-- The comparison from Hahn series to Hahn modules preserves lattice membership. -/
@[simp]
theorem of_mem_lattice_iff {a : ℤ} {f : HahnSeries ℤ V} :
    of R f ∈ lattice R V a ↔ f ∈ TauCeti.LaurentSeries.lattice R V a := by
  simp [mem_lattice_iff, TauCeti.LaurentSeries.mem_lattice_iff]

/-- The comparison from Hahn modules to Hahn series preserves lattice membership. -/
@[simp]
theorem of_symm_mem_lattice_iff {a : ℤ} {f : HahnModule ℤ R V} :
    (of R).symm f ∈ LaurentSeries.lattice R V a ↔ f ∈ lattice R V a := by
  rw [← of_mem_lattice_iff, Equiv.apply_symm_apply]

/-- The monomial `v Xⁿ` lies in the Hahn-module lattice `U_a(V)` once `a ≤ n`. -/
theorem of_single_mem_lattice {a n : ℤ} (h : a ≤ n) (v : V) : of R (single n v) ∈ lattice R V a :=
  (of_mem_lattice_iff R V).2 (LaurentSeries.single_mem_lattice h v)

/-- The coefficient-preserving comparison restricted to a lattice. -/
noncomputable def latticeEquiv (a : ℤ) :
    lattice R V a ≃ₗ[R] TauCeti.LaurentSeries.lattice R V a :=
  (ofLinearEquiv R).symm.ofSubmodule' (TauCeti.LaurentSeries.lattice R V a)

@[simp]
theorem latticeEquiv_apply (a : ℤ) (f : lattice R V a) :
    (latticeEquiv R V a f : HahnSeries ℤ V) =
      (of R).symm (f : HahnModule ℤ R V) := by
  calc
    _ = (ofLinearEquiv R).symm (f : HahnModule ℤ R V) :=
      LinearEquiv.ofSubmodule'_apply _ _ _
    _ = _ := ofLinearEquiv_symm_apply _

@[simp]
theorem latticeEquiv_symm_apply (a : ℤ) (f : TauCeti.LaurentSeries.lattice R V a) :
    ((latticeEquiv R V a).symm f : HahnModule ℤ R V) =
      of R (f : HahnSeries ℤ V) := by
  calc
    _ = ((ofLinearEquiv R).symm).symm (f : HahnSeries ℤ V) :=
      LinearEquiv.ofSubmodule'_symm_apply _ _ _
    _ = _ := by rw [LinearEquiv.symm_symm, ofLinearEquiv_apply]

/-- The Hahn-module lattices decrease as the exponent bound increases. -/
theorem lattice_antitone : Antitone (lattice R V) :=
  fun _ _ h ↦ Submodule.comap_mono (TauCeti.LaurentSeries.lattice_antitone h)

/-- Convolution by a scalar series in `U_a(R)` sends `U_b(V)` into `U_(a+b)(V)`. -/
theorem smul_mem_lattice {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    {a b : ℤ} {f : HahnSeries ℤ R} {g : HahnModule ℤ R V}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R R a) (hg : g ∈ lattice R V b) :
    f • g ∈ lattice R V (a + b) := by
  rw [mem_lattice_iff]
  intro n hn
  by_contra h
  obtain ⟨i, hi, j, hj, hij⟩ := Set.mem_vadd.mp
    (_root_.HahnModule.support_smul_subset_vadd_support h)
  have ha : a ≤ i := le_of_not_gt fun hlt ↦
    hi (TauCeti.LaurentSeries.mem_lattice_iff.mp hf i hlt)
  have hb : b ≤ j := le_of_not_gt fun hlt ↦ hj ((mem_lattice_iff R V).mp hg j hlt)
  simp only [vadd_eq_add] at hij
  omega

end Lattice

section Quotient

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- The finite-jet module `U_a(V) / (U_a(V) ∩ U_b(V))` of classes of series in `U_a(V)`.
Two series define the same class when their difference lies in `U_b(V)`; the quotient is zero
when `b ≤ a`. -/
abbrev latticeQuotient (a b : ℤ) :=
  lattice R V a ⧸ (lattice R V b).comap (lattice R V a).subtype

/-- The class of `f` in the Hahn-module lattice quotient maps to the coefficients of
`(of R).symm f` at the exponents `a ≤ n < b`. -/
noncomputable def latticeQuotientEquiv (a b : ℤ) :
    latticeQuotient R V a b ≃ₗ[R] (Finset.Ico a b → V) :=
  (Submodule.Quotient.equiv _ _ (latticeEquiv R V a) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext f
    simp [Submodule.mem_comap, mem_lattice_iff, TauCeti.LaurentSeries.mem_lattice_iff])).trans
      (TauCeti.LaurentSeries.latticeQuotientEquiv R V a b)

/-- The class of a module-valued Laurent series is identified with its coefficients. -/
@[simp]
theorem latticeQuotientEquiv_mk (a b : ℤ) (f : lattice R V a) (k : Finset.Ico a b) :
    latticeQuotientEquiv R V a b (Submodule.Quotient.mk f) k =
      ((of R).symm (f : HahnModule ℤ R V)).coeff k := by
  simp [latticeQuotientEquiv, Submodule.Quotient.equiv_apply]

/-- A function supported at one exponent corresponds to the class of that monomial. -/
@[simp]
theorem latticeQuotientEquiv_symm_single (a b : ℤ) (k : Finset.Ico a b) (v : V) :
    (latticeQuotientEquiv R V a b).symm (Pi.single k v) =
      Submodule.Quotient.mk ⟨of R (HahnSeries.single (k : ℤ) v),
        (of_mem_lattice_iff R V).mpr
          (TauCeti.LaurentSeries.single_mem_lattice (Finset.mem_Ico.mp k.property).1 v)⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  funext j
  rw [latticeQuotientEquiv_mk]
  obtain rfl | hjk := eq_or_ne j k
  · simp
  · simp [HahnSeries.coeff_single_of_ne (Subtype.coe_ne_coe.mpr hjk), Pi.single_eq_of_ne hjk]

/-- The finite-jet quotient of Hahn-module lattices is free when the coefficients are free. -/
instance [Module.Free R V] (a b : ℤ) :
    Module.Free R (latticeQuotient R V a b) :=
  .of_equiv (latticeQuotientEquiv R V a b).symm

/-- The finite-jet quotient of Hahn-module lattices is finite when the coefficients are finite. -/
instance [Module.Finite R V] (a b : ℤ) :
    Module.Finite R (latticeQuotient R V a b) :=
  .equiv (latticeQuotientEquiv R V a b).symm

/-- The `finrank` of module-valued finite jets is the interval length times the coefficient
`finrank`. -/
theorem finrank_latticeQuotient [StrongRankCondition R] [Module.Free R V]
    (a b : ℤ) :
    Module.finrank R (latticeQuotient R V a b) =
      (b - a).toNat * Module.finrank R V := by
  rw [(latticeQuotientEquiv R V a b).finrank_eq,
    ← (TauCeti.LaurentSeries.latticeQuotientEquiv R V a b).finrank_eq,
    TauCeti.LaurentSeries.finrank_latticeQuotient]

section Boundary

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- A one-degree Laurent window is its coefficient module. -/
noncomputable def latticeQuotientSingleEquiv (a : ℤ) :
    latticeQuotient R V a (a + 1) ≃ₗ[R] V := by
  letI : Unique (Finset.Ico a (a + 1)) :=
    { default := ⟨a, by simp⟩
      uniq := fun k ↦ Subtype.ext (by
        dsimp only
        have := Finset.mem_Ico.mp k.property
        omega) }
  exact (latticeQuotientEquiv R V a (a + 1)).trans (LinearEquiv.funUnique _ R V)

/-- The one-degree comparison reads the coefficient at its lower bound. -/
@[simp]
theorem latticeQuotientSingleEquiv_apply (a : ℤ) (q : latticeQuotient R V a (a + 1)) :
    latticeQuotientSingleEquiv R V a q =
      latticeQuotientEquiv R V a (a + 1) q ⟨a, by simp⟩ := (rfl)

/-- The inverse one-degree comparison inserts the monomial at the lower bound. -/
@[simp]
theorem latticeQuotientSingleEquiv_symm (a : ℤ) (v : V) :
    (latticeQuotientSingleEquiv R V a).symm v =
      Submodule.Quotient.mk ⟨of R (HahnSeries.single a v),
        of_single_mem_lattice R V le_rfl v⟩ := by
  apply (latticeQuotientSingleEquiv R V a).injective
  simp

/-- A window with no exponents is zero. -/
theorem latticeQuotient_eq_zero_of_le {a b : ℤ} (h : b ≤ a)
    (q : latticeQuotient R V a b) : q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ f =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact lattice_antitone R V h f.property

/-- Every finite Laurent window with subsingleton coefficients is subsingleton. -/
instance [Subsingleton V] (a b : ℤ) : Subsingleton (latticeQuotient R V a b) :=
  (latticeQuotientEquiv R V a b).injective.subsingleton

end Boundary

end Quotient

section RankAtStalk

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- At every prime, the rank of module-valued finite jets with free coefficients is the interval
length times the coefficient `finrank`. -/
theorem rankAtStalk_latticeQuotient [Module.Free R V] (a b : ℤ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (latticeQuotient R V a b) p = (b - a).toNat * Module.finrank R V := by
  have : Nontrivial R := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
    finrank_latticeQuotient]

end RankAtStalk

end TauCeti.HahnModule

namespace HahnModule

open TauCeti.HahnModule

/-- Every module-valued Laurent series lies in the lattice at its finite order. -/
theorem mem_lattice_order (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]
    (f : HahnModule ℤ R V) : f ∈ lattice R V ((of R).symm f).order := by
  rw [mem_lattice_iff]
  exact fun _ hn ↦ HahnSeries.coeff_eq_zero_of_lt_order hn

/-- Multiplying by a Laurent monomial translates the lattice bound. -/
theorem single_smul_mem_lattice_iff {R V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (k a : ℤ) (f : HahnModule ℤ R V) :
    HahnSeries.single k (1 : R) • f ∈ lattice R V (a + k) ↔ f ∈ lattice R V a := by
  simp only [mem_lattice_iff]
  constructor
  · intro h n hn
    have hc := coeff_single_smul_vadd (r := (1 : R)) (x := f) (b := k) (a := n)
    rw [vadd_eq_add, one_smul] at hc
    rw [← hc]
    exact h (k + n) (by omega)
  · intro h n hn
    have hc := coeff_single_smul_vadd (r := (1 : R)) (x := f) (b := k) (a := n - k)
    rw [vadd_eq_add, add_sub_cancel, one_smul] at hc
    rw [hc]
    exact h (n - k) (by omega)

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- A series agrees with its finite truncation at the exponents `[ord f, a)` modulo `U_a(V)`. -/
private theorem sub_sum_single_mem_lattice (f : HahnModule ℤ R V) (a : ℤ) :
    f - ∑ n ∈ Finset.Ico ((of R).symm f).order a, of R (single n (((of R).symm f).coeff n)) ∈
      lattice R V a := by
  set F := (of R).symm f
  have hsum : ∑ n ∈ Finset.Ico F.order a, of R (single n (F.coeff n)) =
      of R (∑ n ∈ Finset.Ico F.order a, single n (F.coeff n)) := by
    simp only [← ofLinearEquiv_apply, map_sum]
  rw [hsum, mem_lattice_iff]
  intro m hm
  rw [of_symm_sub, Equiv.symm_apply_apply]
  have hF : F ∈ TauCeti.LaurentSeries.lattice R V F.order :=
    TauCeti.LaurentSeries.mem_lattice_iff.2 fun _ hn ↦ coeff_eq_zero_of_lt_order hn
  exact TauCeti.LaurentSeries.mem_lattice_iff.1
    (TauCeti.LaurentSeries.sub_sum_single_mem_lattice hF a) m hm

end HahnModule

namespace TauCeti.HahnModule

open _root_.HahnModule

section Topology

open Topology Pointwise

variable (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]

/-- The lattices `U_a(V)`, as a filter basis of the additive group of `HahnModule ℤ R V`. -/
@[instance_reducible]
noncomputable def latticeFilterBasis : AddGroupFilterBasis (HahnModule ℤ R V) :=
  addGroupFilterBasisOfComm (Set.range fun a ↦ (lattice R V a : Set (HahnModule ℤ R V)))
    (Set.range_nonempty _)
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨_, ⟨max a b, rfl⟩, Set.subset_inter (lattice_antitone R V (le_max_left a b))
        (lattice_antitone R V (le_max_right a b))⟩)
    (by
      rintro _ ⟨a, rfl⟩
      exact zero_mem _)
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, Set.add_subset_iff.mpr fun _ hx _ hy ↦ add_mem hx hy⟩)
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, fun _ hx ↦ neg_mem hx⟩)

/-- The lattice topology on module-valued Laurent series `V((t)) = HahnModule ℤ R V`: the
lattices `U_a(V)` form a basis of neighbourhoods of zero (`hasBasis_nhds_zero_lattice`). The
coefficient module carries no topology, as for the valuation topology of a Laurent-series
field. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (HahnModule ℤ R V) :=
  (latticeFilterBasis R V).topology

instance : IsTopologicalAddGroup (HahnModule ℤ R V) :=
  (latticeFilterBasis R V).isTopologicalAddGroup

/-- The additive uniformity associated to the lattice topology. -/
noncomputable instance instUniformSpace : UniformSpace (HahnModule ℤ R V) :=
  IsTopologicalAddGroup.rightUniformSpace _

/-- The lattice uniformity makes module-valued Laurent series a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (HahnModule ℤ R V) :=
  isUniformAddGroup_of_addCommGroup

/-- The lattices `U_a(V)` form a basis of neighbourhoods of zero in `HahnModule ℤ R V`. -/
theorem hasBasis_nhds_zero_lattice :
    (𝓝 (0 : HahnModule ℤ R V)).HasBasis (fun _ : ℤ ↦ True)
      (fun a ↦ (lattice R V a : Set (HahnModule ℤ R V))) := by
  refine ((latticeFilterBasis R V).nhds_zero_hasBasis).to_hasBasis ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, trivial, subset_rfl⟩
  · exact fun a _ ↦ ⟨_, ⟨a, rfl⟩, subset_rfl⟩

/-- Every lattice `U_a(V)` is a neighbourhood of zero in `HahnModule ℤ R V`. -/
theorem lattice_mem_nhds_zero (a : ℤ) :
    (lattice R V a : Set (HahnModule ℤ R V)) ∈ 𝓝 0 :=
  (hasBasis_nhds_zero_lattice R V).mem_of_mem trivial

/-- The lattice topology is first countable at zero. -/
instance : (𝓝 (0 : HahnModule ℤ R V)).IsCountablyGenerated :=
  (hasBasis_nhds_zero_lattice R V).isCountablyGenerated

/-- A Cauchy filter eventually agrees with a fixed series below each exponent bound. -/
private theorem cauchy_exists_approx {ℱ : Filter (HahnModule ℤ R V)} (hℱ : Cauchy ℱ) :
    ∃ x : ℤ → HahnModule ℤ R V, ∀ a, ∀ᶠ y in ℱ,
      ∀ n < a, ((of R).symm y).coeff n = ((of R).symm (x a)).coeff n := by
  have := hℱ.1
  have ht := hℱ.2
  rw [uniformity_eq_comap_nhds_zero, ← tendsto_iff_comap] at ht
  have h (a : ℤ) : ∃ x : HahnModule ℤ R V, ∀ᶠ y in ℱ,
      ∀ n < a, ((of R).symm y).coeff n = ((of R).symm x).coeff n := by
    obtain ⟨x, hx⟩ := (ht.eventually (lattice_mem_nhds_zero R V a)).curry.exists
    exact ⟨x, hx.mono fun y hy ↦ by
      simpa only [of_symm_sub, coeff_sub, sub_eq_zero] using
        (TauCeti.HahnModule.mem_lattice_iff R V).mp hy⟩
  exact Classical.axiomOfChoice h

/-- Module-valued Laurent series are complete for the lattice uniformity, with no finiteness
or freeness assumption on the coefficient module. -/
instance instCompleteSpace : CompleteSpace (HahnModule ℤ R V) where
  complete {ℱ} hℱ := by
    classical
    have := hℱ.1
    obtain ⟨x, hx⟩ := cauchy_exists_approx R V hℱ
    let c (n : ℤ) := ((of R).symm (x (n + 1))).coeff n
    have hc (a n : ℤ) (hn : n < a) : c n = ((of R).symm (x a)).coeff n := by
      obtain ⟨y, hy, hya⟩ := ((hx (n + 1)).and (hx a)).exists
      exact (hy n (Int.lt_succ n)).symm.trans (hya n hn)
    -- Below zero the limit agrees with one Laurent series, so its support is bounded below.
    have hb : BddBelow (Function.support c) := by
      refine ⟨min 0 ((of R).symm (x 0)).order, fun n hn ↦ le_of_not_gt fun h ↦ ?_⟩
      exact hn ((hc 0 n (lt_of_lt_of_le h (min_le_left _ _))).trans
        (coeff_eq_zero_of_lt_order (lt_of_lt_of_le h (min_le_right _ _))))
    let z : HahnSeries ℤ V := HahnSeries.ofSuppBddBelow c hb
    refine ⟨of R z, ?_⟩
    apply (tendsto_sub_nhds_zero_iff).mp
    apply (hasBasis_nhds_zero_lattice R V).tendsto_right_iff.mpr
    intro a _
    filter_upwards [hx a] with y hy
    rw [SetLike.mem_coe, TauCeti.HahnModule.mem_lattice_iff R V]
    intro n hn
    simp only [of_symm_sub, Equiv.symm_apply_apply, coeff_sub, z, coeff_ofSuppBddBelow,
      sub_eq_zero]
    exact (hy n hn).trans (hc a n hn).symm

/-- Every lattice `U_a(V)` is open in `HahnModule ℤ R V`. -/
theorem isOpen_lattice (a : ℤ) : IsOpen (lattice R V a : Set (HahnModule ℤ R V)) :=
  (lattice R V a).toAddSubgroup.isOpen_of_mem_nhds (lattice_mem_nhds_zero R V a)

/-- The lattice topology is Hausdorff: a series with a nonzero coefficient at `n` lies outside
`U_(n + 1)(V)`. -/
instance : T2Space (HahnModule ℤ R V) :=
  IsTopologicalAddGroup.t2Space_of_zero_sep fun f hf ↦ by
    obtain ⟨n, hn⟩ : ∃ n, ((of R).symm f).coeff n ≠ 0 := by
      by_contra! h
      exact hf (HahnModule.ext _ _ (funext fun n ↦ by simpa using h n))
    exact ⟨_, lattice_mem_nhds_zero R V (n + 1),
      fun hmem ↦ hn ((mem_lattice_iff R V).mp hmem n (Int.lt_succ n))⟩

/-- The lattice topology is linear over the coefficient ring. -/
instance : IsLinearTopology R (HahnModule ℤ R V) :=
  IsLinearTopology.mk_of_hasBasis R (hasBasis_nhds_zero_lattice R V)

/-- The monomials `v tⁿ` span a dense submodule of `HahnModule ℤ R V`. -/
theorem dense_span_single :
    Dense (Submodule.span R (Set.range fun p : ℤ × V ↦ of R (single p.1 p.2)) :
      Set (HahnModule ℤ R V)) := by
  refine fun f ↦ mem_closure_iff_nhds_zero.mpr fun U hU ↦ ?_
  obtain ⟨a, -, ha⟩ := (hasBasis_nhds_zero_lattice R V).mem_iff.mp hU
  refine ⟨∑ n ∈ Finset.Ico ((of R).symm f).order a, of R (single n (((of R).symm f).coeff n)),
    Submodule.sum_mem _ fun n _ ↦ Submodule.subset_span ⟨(n, _), rfl⟩, ha ?_⟩
  rw [SetLike.mem_coe, ← neg_sub]
  exact neg_mem (f.sub_sum_single_mem_lattice a)

variable {R V} in
/-- Continuous linear maps from `HahnModule ℤ R V` to a Hausdorff module are determined by their
values on the monomials `v tⁿ`. -/
@[ext]
theorem continuousLinearMap_ext_single {M : Type*} [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] [T2Space M] {ℓ m : HahnModule ℤ R V →L[R] M}
    (h : ∀ (n : ℤ) (v : V), ℓ (of R (single n v)) = m (of R (single n v))) : ℓ = m :=
  DFunLike.ext' <| ℓ.continuous.ext_on (dense_span_single R V) m.continuous <|
    LinearMap.eqOn_span' (f := ℓ.toLinearMap) (g := m.toLinearMap) (by
      rintro _ ⟨⟨n, v⟩, rfl⟩
      exact h n v)

end Topology

end TauCeti.HahnModule

namespace LinearMap

open _root_.HahnModule TauCeti.HahnModule Topology

section Map

variable {R V W U : Type*} [Ring R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- Applying a linear map to each coefficient of a module-valued Laurent series, continuously
for the lattice topologies. -/
noncomputable def hahnModuleMap (u : V →ₗ[R] W) : HahnModule ℤ R V →L[R] HahnModule ℤ R W := by
  let f : HahnModule ℤ R V →ₗ[R] HahnModule ℤ R W :=
    { toFun := fun x ↦ of R (((of R).symm x).map u)
      map_add' := fun x y ↦ by
        apply (of R).symm.injective
        ext n
        simp [map_coeff]
      map_smul' := fun c x ↦ by
        apply (of R).symm.injective
        ext n
        simp [map_coeff] }
  refine ⟨f, continuous_of_continuousAt_zero f ?_⟩
  rw [ContinuousAt, map_zero]
  refine ((hasBasis_nhds_zero_lattice R V).tendsto_iff
    (hasBasis_nhds_zero_lattice R W)).mpr fun a _ ↦
      ⟨a, trivial, fun x hx ↦ (mem_lattice_iff R W).mpr fun n hn ↦ by
        simp [f, map_coeff, (mem_lattice_iff R V).mp hx n hn]⟩

/-- The coefficientwise map agrees with `HahnSeries.map` through `HahnModule.of`. -/
theorem hahnModuleMap_apply (u : V →ₗ[R] W) (f : HahnModule ℤ R V) :
    u.hahnModuleMap f = of R (((of R).symm f).map u) :=
  (rfl)

/-- Coefficientwise linear maps preserve every lattice. -/
theorem hahnModuleMap_mem_lattice (u : V →ₗ[R] W) {a : ℤ} {f : HahnModule ℤ R V}
    (hf : f ∈ lattice R V a) : u.hahnModuleMap f ∈ lattice R W a :=
  (mem_lattice_iff R W).mpr fun n hn ↦ by
    simp [hahnModuleMap_apply, map_coeff, (mem_lattice_iff R V).mp hf n hn]

/-- The coefficients of `hahnModuleMap u f` are the images under `u` of the coefficients of `f`. -/
@[simp]
theorem coeff_hahnModuleMap (u : V →ₗ[R] W) (f : HahnModule ℤ R V) (n : ℤ) :
    ((of R).symm (u.hahnModuleMap f)).coeff n = u (((of R).symm f).coeff n) :=
  (rfl)

@[simp]
theorem hahnModuleMap_single (u : V →ₗ[R] W) (n : ℤ) (v : V) :
    u.hahnModuleMap (of R (HahnSeries.single n v)) = of R (HahnSeries.single n (u v)) := by
  rw [hahnModuleMap_apply, Equiv.symm_apply_apply]
  exact congrArg (of R) (HahnSeries.map_single u.toAddMonoidHom.toZeroHom)

@[simp]
theorem hahnModuleMap_id : (LinearMap.id : V →ₗ[R] V).hahnModuleMap = .id R _ := by
  ext f n : 3
  simp

@[simp]
theorem hahnModuleMap_comp (v : W →ₗ[R] U) (u : V →ₗ[R] W) :
    (v.comp u).hahnModuleMap = v.hahnModuleMap.comp u.hahnModuleMap := by
  ext f n : 3
  simp

/-- Coefficientwise linear maps commute with Laurent series multiplication. -/
@[simp]
theorem hahnModuleMap_smul (u : V →ₗ[R] W) (p : LaurentSeries R) (x : HahnModule ℤ R V) :
    u.hahnModuleMap (p • x) = p • u.hahnModuleMap x := by
  rw [hahnModuleMap_apply, hahnModuleMap_apply]
  exact HahnModule.map_smul_linearMap u p x

end Map

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- A linear map from `HahnModule ℤ R V` which vanishes on some lattice `U_a(V)` is locally
constant, hence continuous for every topology on its target. -/
theorem continuous_of_hahnModule_lattice_le_ker {M : Type*} [AddCommMonoid M] [Module R M]
    [TopologicalSpace M] {ℓ : HahnModule ℤ R V →ₗ[R] M} {a : ℤ}
    (ha : lattice R V a ≤ LinearMap.ker ℓ) : Continuous ℓ :=
  (ℓ.toAddMonoidHom.isLocallyConstant_of_isOpen_ker <|
    AddSubgroup.isOpen_mono (H₁ := (lattice R V a).toAddSubgroup) ha
      (isOpen_lattice R V a)).continuous

/-- A linear map from `HahnModule ℤ R V` to a discrete module is continuous exactly when it
vanishes on some lattice `U_a(V)`. -/
theorem continuous_iff_exists_hahnModule_lattice_le_ker {M : Type*} [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ℓ : HahnModule ℤ R V →ₗ[R] M) :
    Continuous ℓ ↔ ∃ a : ℤ, lattice R V a ≤ LinearMap.ker ℓ := by
  refine ⟨fun hℓ ↦ ?_, fun ⟨_, ha⟩ ↦ continuous_of_hahnModule_lattice_le_ker ha⟩
  have hzero : ∀ᶠ f in 𝓝 (0 : HahnModule ℤ R V), ℓ f = 0 :=
    hℓ.continuousAt.preimage_mem_nhds ((isOpen_discrete {0}).mem_nhds (by simp))
  obtain ⟨a, -, ha⟩ := (hasBasis_nhds_zero_lattice R V).eventually_iff.mp hzero
  exact ⟨a, fun f hf ↦ LinearMap.mem_ker.mpr (ha hf)⟩

end LinearMap

namespace TauCeti.HahnModule

open _root_.HahnModule

/-- The coefficients of a series in `V((t))` depend continuously on the series, for the discrete
topology on `V` and hence for every other one. -/
theorem continuous_coeffLinearMap (R V : Type*) [Ring R] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] (n : ℤ) : Continuous (coeffLinearMap R V n) :=
  LinearMap.continuous_of_hahnModule_lattice_le_ker (a := n + 1) fun x hx ↦ by
    rw [LinearMap.mem_ker, coeffLinearMap_apply]
    exact (mem_lattice_iff R V).mp hx n (lt_add_one n)

end TauCeti.HahnModule

namespace HahnModule

open Topology TauCeti.HahnModule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Multiplication by a Laurent series is continuous on module-valued Laurent series. -/
instance : ContinuousConstSMul R⸨X⸩ (HahnModule ℤ R V) where
  continuous_const_smul f := by
    refine continuous_of_continuousAt_zero (DistribSMul.toAddMonoidHom (HahnModule ℤ R V) f) ?_
    have hb := hasBasis_nhds_zero_lattice R V
    rw [ContinuousAt, map_zero]
    exact (hb.tendsto_iff hb).mpr fun a _ ↦ ⟨a - f.order, trivial, fun g hg ↦ by
      simpa using smul_mem_lattice (f := f) (TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ ↦
        HahnSeries.coeff_eq_zero_of_lt_order) hg⟩

/-- The product `f • g` of a Laurent series `f` and a module-valued Laurent series `g` is jointly
continuous. The topology on `R⸨X⸩` is that of `HahnModule ℤ R R`. -/
theorem continuous_of_symm_smul :
    Continuous fun p : HahnModule ℤ R R × HahnModule ℤ R V ↦ (of R).symm p.1 • p.2 := by
  have hb := hasBasis_nhds_zero_lattice R V
  refine (continuous_of_continuousAt_zero₂ (G := HahnModule ℤ R R) (H := HahnModule ℤ R V)
    ((smulAddHom R⸨X⸩ (HahnModule ℤ R V)).comp
      (ofLinearEquiv R).symm.toLinearMap.toAddMonoidHom) ?_
    (fun f ↦ ((continuous_const_smul ((of R).symm f)).congr fun _ ↦ by simp).continuousAt)
    fun g ↦ ?_).congr fun p ↦ by simp
  · have h : Tendsto (fun p : HahnModule ℤ R R × HahnModule ℤ R V ↦ (of R).symm p.1 • p.2)
        (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := ?_
    · simpa [ContinuousAt, nhds_prod_eq] using h
    refine hb.tendsto_right_iff.mpr fun a _ ↦ ?_
    filter_upwards [prod_mem_prod (lattice_mem_nhds_zero R R 0) (lattice_mem_nhds_zero R V a)]
      with p hp
    simpa using smul_mem_lattice ((of_symm_mem_lattice_iff R R).mpr hp.1) hp.2
  · have h : Tendsto (fun f : HahnModule ℤ R R ↦ (of R).symm f • g) (𝓝 0) (𝓝 0) := ?_
    · simpa [ContinuousAt] using h
    refine hb.tendsto_right_iff.mpr fun a _ ↦ ?_
    filter_upwards [lattice_mem_nhds_zero R R (a - ((of R).symm g).order)] with f hf
    simpa using smul_mem_lattice ((of_symm_mem_lattice_iff R R).mpr hf) (mem_lattice_order R V g)

end HahnModule

namespace TauCeti.LaurentSeries

/-! ### The lattice topology on scalar Laurent series -/

open _root_.HahnModule

section Ring

variable (R : Type*) [Ring R]

/-- The topology on `R⸨X⸩` for which the submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of
zero. The coefficient ring carries no topology. This is not an instance, because for a field `R` the
type `R⸨X⸩` already carries the valuation topology, which is equal to this one by
`TauCeti.LaurentSeries.latticeTopology_eq`. -/
@[instance_reducible]
noncomputable def latticeTopology : TopologicalSpace R⸨X⸩ :=
  .induced (HahnModule.of R) inferInstance

/-- The identification of `R⸨X⸩` with `HahnModule ℤ R R` is a homeomorphism. -/
theorem isHomeomorph_hahnModuleOf :
    letI := latticeTopology R
    IsHomeomorph (HahnModule.of R : R⸨X⸩ → HahnModule ℤ R R) :=
  letI := latticeTopology R
  (HahnModule.of R).isHomeomorph_iff_isInducing.mpr ⟨rfl⟩

/-- The submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero in `R⸨X⸩`. -/
theorem hasBasis_nhds_zero_latticeTopology :
    letI := latticeTopology R
    (𝓝 (0 : R⸨X⸩)).HasBasis (fun _ : ℤ ↦ True) (fun a ↦ (lattice R R a : Set R⸨X⸩)) := by
  let _ := latticeTopology R
  rw [(isHomeomorph_hahnModuleOf R).isInducing.nhds_eq_comap, of_zero]
  refine ((TauCeti.HahnModule.hasBasis_nhds_zero_lattice R R).comap _).congr (fun _ ↦ .rfl)
    fun a _ ↦ ?_
  ext f
  exact TauCeti.HahnModule.of_mem_lattice_iff R R

variable {R} in
/-- An action of `R⸨X⸩` on a topological space is jointly continuous, for the topology on `R⸨X⸩` in
which the submodules `Xᵃ R⟦X⟧` form a basis of neighbourhoods of zero, exactly when it is so after
the identification of `R⸨X⸩` with `HahnModule ℤ R R`. -/
theorem continuousSMul_latticeTopology_iff {M : Type*} [SMul R⸨X⸩ M] [TopologicalSpace M] :
    letI := latticeTopology R
    ContinuousSMul R⸨X⸩ M ↔
      Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2 := by
  let _ := latticeTopology R
  let e := (isHomeomorph_hahnModuleOf R).homeomorph.prodCongr (.refl M)
  rw [← e.comp_continuous_iff']
  exact ⟨fun h ↦ h.continuous_smul.congr fun p ↦ by simp [e], fun h ↦ ⟨h.congr fun p ↦ by simp [e]⟩⟩

/-- The submodules `Xᵃ R⟦X⟧` define a ring topology on `R⸨X⸩`. -/
theorem isTopologicalRing_latticeTopology :
    letI := latticeTopology R
    IsTopologicalRing R⸨X⸩ := by
  let _ := latticeTopology R
  have hof := isHomeomorph_hahnModuleOf R
  have hcoe : ⇑(HahnModule.ofLinearEquiv R (Γ := ℤ) (V := R)) = HahnModule.of R :=
    funext HahnModule.ofLinearEquiv_apply
  have : IsTopologicalAddGroup R⸨X⸩ :=
    IsInducing.isTopologicalAddGroup (HahnModule.ofLinearEquiv R) (hcoe ▸ hof.isInducing)
  have : ContinuousMul R⸨X⸩ := ⟨hof.isInducing.continuous_iff.mpr <|
    (HahnModule.continuous_of_symm_smul.comp (hof.continuous.prodMap hof.continuous)).congr
      fun p ↦ (HahnModule.of R).symm.injective (by simp [HahnSeries.of_symm_smul_of_eq_mul])⟩
  exact {}

/-- There is a sequence of units of `R⸨X⸩` which tends to zero, for example `Xⁿ`. So open linear
maps between topological `R⸨X⸩`-modules are surjective, and the open mapping theorem for complete
modules applies. -/
theorem hasZeroSequenceOfUnits_latticeTopology :
    letI := latticeTopology R
    HasZeroSequenceOfUnits R⸨X⸩ := by
  let _ := latticeTopology R
  refine ⟨fun n ↦ unitX ^ (n : ℤ),
    (hasBasis_nhds_zero_latticeTopology R).tendsto_right_iff.mpr fun a _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop a.toNat] with n hn
  rw [val_unitX_zpow]
  exact single_mem_lattice (by omega) 1

end Ring

/-- Over a field, the topology with basis `Xᵃ K⟦X⟧` is the valuation topology. -/
theorem latticeTopology_eq (K : Type*) [Field K] :
    latticeTopology K = (inferInstance : TopologicalSpace K⸨X⸩) :=
  IsTopologicalAddGroup.ext
    (@IsTopologicalRing.isTopologicalAddGroup _ _ (latticeTopology K)
      (isTopologicalRing_latticeTopology K)) inferInstance
    ((hasBasis_nhds_zero_latticeTopology K).eq_of_same_basis hasBasis_nhds_zero_lattice)

end TauCeti.LaurentSeries
