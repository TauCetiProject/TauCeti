/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Weight
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis

/-!
# Weighted restricted power series `A⟨X⟩_T`

For a commutative nonarchimedean ring `A` and a family `T` of subsets of `A` indexed by the
variables, Wedhorn defines the *weighted* restricted power series ring

```text
A⟨X⟩_T := { ∑ aν Xν ∈ A[[X]] | aν ∈ Tν · U for every open subgroup U of A and almost all ν },
```

with the subgroups `U⟨X⟩ := { ∑ aν Xν ∈ A⟨X⟩_T | aν ∈ Tν · U for all ν }` as a fundamental system of
neighbourhoods of zero. Here `Tν := T₁^ν₁ ⋯ Tₖ^νₖ`. Taking every `Tᵢ = {1}` recovers the ordinary
restricted series `A⟨X⟩`.

**Both claims require Wedhorn's standing hypothesis** `TauCeti.Huber.IsWeightFamily T`, fixed
at the start of §5.6: otherwise multiplicative closure and the neighbourhood claim can fail.
The subring, `weightedNhd`, topology and maps into them take this hypothesis; `weightPow`,
`weightMul`, and `IsWeightFamily` are defined in
`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Weight`, and `IsWeightedRestricted` is defined
for any family. The counterexample in `IsWeightFamily`'s docstring shows that the hypothesis is not
automatic.

Polynomials and their density in `A⟨X⟩_T` (including the discrete-base polynomial isomorphism)
live in `TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Polynomial`, and coefficient-ring
functoriality (`weightedMap`) lives in `TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Map`.

## Main definitions

* `TauCeti.Huber.IsWeightedRestricted`: the coefficient condition in Wedhorn (5.6.1).
* `TauCeti.Huber.weightedRestrictedSubring`: `A⟨X⟩_T`, under the standing weight-family hypothesis.
* `TauCeti.Huber.weightedNhd` and `weightedTopology`: the subgroups `U⟨X⟩` and their ring topology.
  Its group uniformity, `IsUniformAddGroup` and `UniformContinuousConstSMul` permit completion.
* `TauCeti.Huber.weightedSubring`: series whose coefficients meet a subring `R` bound, giving
  both the ring of definition `A₀⟨X⟩_T` and the plus-ring generators `A⁺⟨X⟩_T`.
* `TauCeti.Huber.weightedC` and `weightedX`: constants and variables. `weightedC_injective`,
  `weightedC_inj` and the algebra-map injectivity lemmas recover constants from degree zero.

## Main results

* `TauCeti.Huber.IsWeightedRestricted.mul` gives multiplicative closure; `finite_coeff_notMem`
  identifies the exceptional finite set, and `exists_coeff_mem_weightMul` corrects it.
* `TauCeti.Huber.weightedNhd_subgroups_basis` gives the ring topology through
  `hasBasis_nhds_zero_weightedTopology`, `isTopologicalRing_weightedTopology`,
  `nonarchimedeanRing_weightedTopology` and `continuous_weightedC`.
* `TauCeti.Huber.weightedC_mem_weightedNhd` tests constants; `isOpen_weightedNhd` and
  `isClosed_weightedNhd` give openness and closedness;
  `discreteTopology_weightedRestrictedSubring` gives discreteness over a discrete ring.
* `TauCeti.Huber.weightedRestrictedSubring_one_weight` recovers ordinary restricted series
  (Wedhorn Example 5.54); the `subringCongr_one_weight_weightedX` and `_weightedC` lemmas identify
  the variables and constants.
* `TauCeti.Huber.weightedRestrictedSubring_fin_zero`, `weightedRestrictedSubringFinZeroEquiv`
  and its continuity lemmas identify zero-variable series with `A`. Arbitrary empty families
  are allowed, since `isWeightFamily_fin_zero` supplies the vacuous standing hypothesis.

## Scope

Wedhorn's (5.6.1) allows any `I`; here `I = Fin k`, with the weight product over all variables.

## Implementation notes

The predicate needs no nonarchimedean hypothesis, but expresses coefficient convergence only when
open additive subgroups form a neighbourhood basis of zero, as in Wedhorn's §5.6. Over `ℝ` only the
whole ring is an open additive subgroup, so trivial-weight restrictedness is vacuous. Thus
`isWeightedRestricted_one_weight_iff` assumes `NonarchimedeanAddGroup`, not ring continuity. If `Tᵢ`
is empty and `νᵢ > 0`, then `Tν · U = ⊥`: almost all such coefficients must vanish; the closure
lemmas need no nonemptiness assumption.

Mathlib's `MvPowerSeries.IsRestricted` instead requires `‖coeff ν f‖ * ∏ i, c i ^ ν i → 0` along the
cofinite filter for a polyradius `c : σ → ℝ` over a normed ring. Huber rings need not carry a norm;
here subsets act on neighbourhood subgroups rather than reals on coefficient norms. At trivial
weight the conditions agree for ultrametric norms: balls are additive subgroups and form a
neighbourhood basis. For general norms they differ, as the vacuous condition over `ℝ` shows; neither
is a special case of the other. The unweighted predicate in
`TauCeti/RingTheory/Huber/Restricted/PowerSeries.lean` is a topological limit; that file discusses
this comparison without a proved declaration.

The weight-independent finite-family absorption lives in
`TauCeti/Topology/Algebra/Nonarchimedean/Absorption.lean`.

## Provenance

Unlike AINTLIB's `TateAlgebraWedhorn`, which retopologises ordinary `A⟨X⟩` along `X ↦ f X`,
this construction varies the carrier with `T`: weights multiply neighbourhoods, not coefficients.
Proofs follow the AINTLIB-derived `TauCeti/RingTheory/Huber/Restricted/PowerSeries.lean`
(TauCetiProject/TauCeti#2348). In particular, `IsWeightedRestricted.mul` follows `IsRestricted.mul`:
choose `W · W ⊆ U`, collect the finitely many bad coefficients, absorb them with one open subgroup,
exclude `(F + G_Z) ∪ (F_Z + G)`, then split antidiagonal terms by which factors are bad.
Here targets vary with the index: `IsWeightFamily` and
`NonarchimedeanAddGroup.exists_openAddSubgroup_forall_mul_mem` supply the required common
absorbing subgroup, and `mul_mem_weightMul_add` recombines the separate `Tα · U` and `Tβ · U`
bounds. The unweighted proof needs neither modification. The API layout follows the same file.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Remark and Definition 5.48, equation (5.6.1), and
  Example 5.54 for the case `Tᵢ = {1}`.
-/

open Filter Pointwise Topology

namespace TauCeti.Huber

public section

section WeightMul

variable {k : ℕ} {A : Type*} [CommRing A]

/-- If *every* coefficient of `f` meets the `V` bound and every coefficient of `g` meets the `W`
bound, then every coefficient of `f * g` meets the `V · W` bound. Unlike
`TauCeti.Huber.IsWeightedRestricted.mul` there are no exceptional coefficients. -/
theorem coeff_mul_mem_weightMul {T : Fin k → Set A} {V W : AddSubgroup A}
    {f g : MvPowerSeries (Fin k) A}
    (hf : ∀ α, MvPowerSeries.coeff α f ∈ weightMul T α V)
    (hg : ∀ β, MvPowerSeries.coeff β g ∈ weightMul T β W) (ν : Fin k →₀ ℕ) :
    MvPowerSeries.coeff ν (f * g)
      ∈ weightMul T ν (AddSubgroup.closure ((V : Set A) * (W : Set A))) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  have hsum : p.1 + p.2 = ν := Finset.mem_antidiagonal.mp hp
  exact hsum ▸ mul_mem_weightMul_add (hf p.1) (hg p.2)

section Topological

variable [TopologicalSpace A]

/-! ### The weighted restrictedness predicate -/

/-- Wedhorn (5.6.1): a power series is *`T`-restricted* if, for every open subgroup `U` of `A`,
all but finitely many of its coefficients lie in `Tν · U`. -/
def IsWeightedRestricted (T : Fin k → Set A) (f : MvPowerSeries (Fin k) A) : Prop :=
  ∀ U : OpenAddSubgroup A,
    ∀ᶠ ν in cofinite, MvPowerSeries.coeff ν f ∈ weightMul T ν U.toAddSubgroup

/-- Unfolding lemma for `TauCeti.Huber.IsWeightedRestricted`. -/
theorem isWeightedRestricted_iff {T : Fin k → Set A} {f : MvPowerSeries (Fin k) A} :
    IsWeightedRestricted T f ↔ ∀ U : OpenAddSubgroup A,
      ∀ᶠ ν in cofinite, MvPowerSeries.coeff ν f ∈ weightMul T ν U.toAddSubgroup := (Iff.rfl)

/-- The zero series is `T`-restricted. -/
@[simp]
theorem isWeightedRestricted_zero (T : Fin k → Set A) :
    IsWeightedRestricted T (0 : MvPowerSeries (Fin k) A) := by
  intro U
  filter_upwards with ν
  simp

/-- The one series is `T`-restricted: every coefficient but the constant one vanishes. -/
@[simp]
theorem isWeightedRestricted_one (T : Fin k → Set A) :
    IsWeightedRestricted T (1 : MvPowerSeries (Fin k) A) := by
  intro U
  filter_upwards [(Set.finite_singleton (0 : Fin k →₀ ℕ)).compl_mem_cofinite] with ν hν
  rw [MvPowerSeries.coeff_one, ite_eq_right (by simpa using hν)]
  exact (weightMul T ν U.toAddSubgroup).zero_mem

/-- **Wedhorn Example 5.54**: for the trivial weight `Tᵢ = {1}` the condition is the ordinary
restrictedness of `A⟨X⟩`, that the coefficients tend to zero along the cofinite filter. This is
the nontrivial witness that `TauCeti.Huber.IsWeightedRestricted` is not vacuous. -/
theorem isWeightedRestricted_one_weight_iff [NonarchimedeanAddGroup A]
    {f : MvPowerSeries (Fin k) A} :
    IsWeightedRestricted (fun _ : Fin k ↦ ({1} : Set A)) f ↔
      Tendsto (fun ν ↦ MvPowerSeries.coeff ν f) cofinite (nhds 0) := by
  simp [isWeightedRestricted_iff,
    (NonarchimedeanAddGroup.nhds_zero_hasBasis_openAddSubgroup A).tendsto_right_iff]

/-- Anything with only finitely many nonzero coefficients is `T`-restricted, whatever the weight:
the zero coefficients meet every bound. This is the source of all the polynomial constructors
below. -/
theorem isWeightedRestricted_of_finite_support (T : Fin k → Set A)
    {f : MvPowerSeries (Fin k) A} (h : {ν | MvPowerSeries.coeff ν f ≠ 0}.Finite) :
    IsWeightedRestricted T f := by
  intro U
  rw [Filter.eventually_cofinite]
  refine h.subset fun ν hν ↦ ?_
  simp only [Set.mem_ofPred_eq] at hν ⊢
  exact fun hz ↦ hν (hz ▸ (weightMul T ν U.toAddSubgroup).zero_mem)

/-- A monomial is `T`-restricted. -/
@[simp]
theorem isWeightedRestricted_monomial (T : Fin k → Set A) (μ : Fin k →₀ ℕ) (a : A) :
    IsWeightedRestricted T (MvPowerSeries.monomial μ a) := by
  refine isWeightedRestricted_of_finite_support T ((Set.finite_singleton μ).subset fun ν hν ↦ ?_)
  simp only [Set.mem_ofPred_eq, MvPowerSeries.coeff_monomial] at hν
  by_contra hne
  simp only [Set.mem_singleton_iff] at hne
  exact hν (ite_eq_right hne)

/-- A constant series is `T`-restricted. -/
@[simp]
theorem isWeightedRestricted_C (T : Fin k → Set A) (a : A) :
    IsWeightedRestricted T (MvPowerSeries.C a) := by
  simpa using isWeightedRestricted_monomial T 0 a

/-- Each variable is `T`-restricted. -/
@[simp]
theorem isWeightedRestricted_X (T : Fin k → Set A) (i : Fin k) :
    IsWeightedRestricted T (MvPowerSeries.X i : MvPowerSeries (Fin k) A) := by
  exact isWeightedRestricted_monomial T (Finsupp.single i 1) (1 : A)

/-- A sum of `T`-restricted series is `T`-restricted. -/
theorem IsWeightedRestricted.add {T : Fin k → Set A} {f g : MvPowerSeries (Fin k) A}
    (hf : IsWeightedRestricted T f) (hg : IsWeightedRestricted T g) :
    IsWeightedRestricted T (f + g) := by
  intro U
  filter_upwards [hf U, hg U] with ν hfν hgν
  simpa using (weightMul T ν U.toAddSubgroup).add_mem hfν hgν

/-- Weighted restrictedness, restated: for every open additive subgroup `U`, only finitely many
coefficients fail to lie in `Tν · U`. -/
theorem IsWeightedRestricted.finite_coeff_notMem {T : Fin k → Set A}
    {f : MvPowerSeries (Fin k) A} (hf : IsWeightedRestricted T f) (U : OpenAddSubgroup A) :
    {ν | MvPowerSeries.coeff ν f ∉ weightMul T ν U.toAddSubgroup}.Finite :=
  Filter.eventually_cofinite.mp (hf U)

open scoped Classical in
/-- Replace the coefficients of a restricted series that fail one open weighted bound by
coefficients satisfying that bound. Only finitely many coefficients change, so the resulting
series remains restricted. The coefficient equation retains every coefficient already in the
bound. Openness of `U` ensures that the exceptional set is finite. -/
theorem IsWeightedRestricted.exists_coeff_mem_weightMul {T : Fin k → Set A}
    {f : MvPowerSeries (Fin k) A} (hf : IsWeightedRestricted T f) (U : OpenAddSubgroup A)
    (u : (Fin k →₀ ℕ) → A) (hu : ∀ ν, u ν ∈ weightMul T ν U.toAddSubgroup) :
    ∃ g : MvPowerSeries (Fin k) A, IsWeightedRestricted T g ∧
      (∀ ν, MvPowerSeries.coeff ν g ∈ weightMul T ν U.toAddSubgroup) ∧
      ∀ ν, MvPowerSeries.coeff ν g =
        if MvPowerSeries.coeff ν f ∈ weightMul T ν U.toAddSubgroup
        then MvPowerSeries.coeff ν f else u ν := by
  let g : MvPowerSeries (Fin k) A := fun ν ↦
    if MvPowerSeries.coeff ν f ∈ weightMul T ν U.toAddSubgroup
    then MvPowerSeries.coeff ν f else u ν
  have hcoeff (ν) : MvPowerSeries.coeff ν g =
      if MvPowerSeries.coeff ν f ∈ weightMul T ν U.toAddSubgroup
      then MvPowerSeries.coeff ν f else u ν := MvPowerSeries.coeff_apply g ν
  refine ⟨g, ?_, ?_, hcoeff⟩
  · rw [isWeightedRestricted_iff]
    intro W
    filter_upwards [isWeightedRestricted_iff.mp hf U,
      isWeightedRestricted_iff.mp hf W] with ν hU hW
    rwa [hcoeff, ite_eq_left hU]
  · intro ν
    rw [hcoeff]
    split_ifs with h
    · exact h
    · exact hu ν

/-- One open additive subgroup absorbing exceptional coefficients of two series at once: `Z` sends
`coeff α f * z` into `Tα · U` for every `α ∈ F`, and `coeff β g * z` into `Tβ · U` for every
`β ∈ G`. -/
private theorem exists_openAddSubgroup_forall_pair_weightMul_mem [NonarchimedeanRing A]
    {T : Fin k → Set A} (hT : IsWeightFamily T) (U : OpenAddSubgroup A)
    (F G : Finset (Fin k →₀ ℕ)) (f g : MvPowerSeries (Fin k) A) :
    ∃ Z : OpenAddSubgroup A,
      (∀ α ∈ F, ∀ z ∈ Z, MvPowerSeries.coeff α f * z ∈ weightMul T α U.toAddSubgroup) ∧
        ∀ β ∈ G, ∀ z ∈ Z, MvPowerSeries.coeff β g * z ∈ weightMul T β U.toAddSubgroup := by
  have hU : (U : Set A) ∈ nhds (0 : A) := U.isOpen.mem_nhds U.zero_mem
  obtain ⟨Z, hZ⟩ := NonarchimedeanAddGroup.exists_openAddSubgroup_forall_mul_mem (F.disjSum G)
    (Sum.elim (fun α ↦ MvPowerSeries.coeff α f) fun β ↦ MvPowerSeries.coeff β g)
    (Sum.elim (fun α ↦ weightMul T α U.toAddSubgroup) fun β ↦ weightMul T β U.toAddSubgroup)
    (by rintro (α | β) _ <;> exact hT.weightMul_mem_nhds _ hU)
  exact ⟨Z, fun α hα z hz ↦ hZ (Sum.inl α) (Finset.inl_mem_disjSum.mpr hα) z hz,
    fun β hβ z hz ↦ hZ (Sum.inr β) (Finset.inr_mem_disjSum.mpr hβ) z hz⟩

/-- **`A⟨X⟩_T` is closed under multiplication** (Wedhorn 5.48, the point he flags as "not
entirely clear").

This is the substantive use of the standing hypothesis `TauCeti.Huber.IsWeightFamily` — the
neighbourhood half, `TauCeti.Huber.exists_weightedNhd_mul_mem`, uses it too — and the docstring
of that definition records what goes wrong without it. -/
theorem IsWeightedRestricted.mul [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) {f g : MvPowerSeries (Fin k) A}
    (hf : IsWeightedRestricted T f) (hg : IsWeightedRestricted T g) :
    IsWeightedRestricted T (f * g) := by
  -- Fix an open subgroup `U` and choose `W` with `W · W ⊆ U`.  The coefficients of `f` and `g`
  -- that fail the `W` bound form finite sets `F` and `G`.  The standing hypothesis makes each
  -- `Tα · U` a neighbourhood of zero, so one open subgroup `Z` absorbs every bad coefficient
  -- into its own `Tα · U`.  Writing `F_Z`, `G_Z` for the bad sets against `Z`, the exceptional
  -- set is `E = (F + G_Z) ∪ (F_Z + G)`, which is finite; for `ν ∉ E` every splitting
  -- `α + β = ν` has `α` bad, `β` bad, or neither, and each case lands in `Tν · U`.
  intro U
  obtain ⟨W, hWU⟩ := NonarchimedeanRing.mul_subset U
  have hF := hf.finite_coeff_notMem W
  have hG := hg.finite_coeff_notMem W
  obtain ⟨Z, hZf, hZg⟩ := exists_openAddSubgroup_forall_pair_weightMul_mem hT U
    hF.toFinset hG.toFinset f g
  have hFZ := hf.finite_coeff_notMem Z
  have hGZ := hg.finite_coeff_notMem Z
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset ((hF.add hGZ).union (hFZ.add hG)) ?_
  intro ν hν
  by_contra hνE
  refine hν ?_
  rw [MvPowerSeries.coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  have hsum : p.1 + p.2 = ν := Finset.mem_antidiagonal.mp hp
  by_cases hp1 : MvPowerSeries.coeff p.1 f ∈ weightMul T p.1 W.toAddSubgroup
  · by_cases hp2 : MvPowerSeries.coeff p.2 g ∈ weightMul T p.2 W.toAddSubgroup
    · -- both coefficients meet the `W` bound
      exact mul_mem_weightMul_of_mul_subset hsum hWU hp1 hp2
    · -- `p.2` is bad: absorb it, after commuting
      have hgood : MvPowerSeries.coeff p.1 f ∈ weightMul T p.1 Z.toAddSubgroup := by
        by_contra hbad
        exact hνE (Or.inr ⟨p.1, hbad, p.2, hp2, hsum⟩)
      rw [mul_comm, ← hsum, add_comm]
      exact mul_mem_weightMul_of_forall_mul_mem
        (fun z hz ↦ hZg p.2 (hG.mem_toFinset.mpr hp2) z hz) hgood
  · -- `p.1` is bad: absorb it
    have hgood : MvPowerSeries.coeff p.2 g ∈ weightMul T p.2 Z.toAddSubgroup := by
      by_contra hbad
      exact hνE (Or.inl ⟨p.1, hp1, p.2, hbad, hsum⟩)
    rw [← hsum]
    exact mul_mem_weightMul_of_forall_mul_mem
      (fun z hz ↦ hZf p.1 (hF.mem_toFinset.mpr hp1) z hz) hgood

/-- The negation of a `T`-restricted series is `T`-restricted. -/
theorem IsWeightedRestricted.neg {T : Fin k → Set A} {f : MvPowerSeries (Fin k) A}
    (hf : IsWeightedRestricted T f) : IsWeightedRestricted T (-f) := by
  intro U
  filter_upwards [hf U] with ν hfν
  simpa using (weightMul T ν U.toAddSubgroup).neg_mem hfν

/-! ### The ring `A⟨X⟩_T` -/

/-- **Wedhorn's `A⟨X⟩_T`**: the weighted restricted power series form a subring of `A[[X]]`.

The weight family must satisfy Wedhorn's standing hypothesis
(`TauCeti.Huber.IsWeightFamily`); without it the carrier need not be closed under multiplication,
and the docstring of that definition records the counterexample. -/
def weightedRestrictedSubring [NonarchimedeanRing A] (T : Fin k → Set A) (hT : IsWeightFamily T) :
    Subring (MvPowerSeries (Fin k) A) where
  carrier := {f | IsWeightedRestricted T f}
  mul_mem' := IsWeightedRestricted.mul hT
  one_mem' := isWeightedRestricted_one T
  add_mem' := IsWeightedRestricted.add
  zero_mem' := isWeightedRestricted_zero T
  neg_mem' := IsWeightedRestricted.neg

/-- Membership in `A⟨X⟩_T` is `T`-restrictedness. -/
@[simp]
theorem mem_weightedRestrictedSubring [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} {f : MvPowerSeries (Fin k) A} :
    f ∈ weightedRestrictedSubring T hT ↔ IsWeightedRestricted T f := (Iff.rfl)

/-- The constant-series embedding `A → A⟨X⟩_T`. -/
noncomputable def weightedC [NonarchimedeanRing A] (T : Fin k → Set A) (hT : IsWeightFamily T) :
    A →+* weightedRestrictedSubring T hT :=
  (MvPowerSeries.C : A →+* MvPowerSeries (Fin k) A).codRestrict _ (isWeightedRestricted_C T)

/-- The constant series `weightedC a` is the constant series `C a` of `A[[X]]`. -/
@[simp]
theorem coe_weightedC [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T} (a : A) :
    (weightedC T hT a : MvPowerSeries (Fin k) A) = MvPowerSeries.C a := (rfl)

/-- **The constant-series embedding is injective**: a constant series is read off as its
coefficient in degree `0`. -/
theorem weightedC_injective [NonarchimedeanRing A] (T : Fin k → Set A) (hT : IsWeightFamily T) :
    Function.Injective (weightedC T hT) := fun _ _ h ↦ by
  simpa using congrArg Subtype.val h

/-- **Equality of constant series is equality of constants**: the `iff` form of
`TauCeti.Huber.weightedC_injective`. -/
@[simp]
theorem weightedC_inj [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T}
    {a b : A} : weightedC T hT a = weightedC T hT b ↔ a = b :=
  (weightedC_injective T hT).eq_iff

/-- The variable `Xᵢ`, as an element of `A⟨X⟩_T`. -/
noncomputable def weightedX [NonarchimedeanRing A] (T : Fin k → Set A) (hT : IsWeightFamily T)
    (i : Fin k) :
    weightedRestrictedSubring T hT :=
  ⟨MvPowerSeries.X i, isWeightedRestricted_X T i⟩

/-- The variable `weightedX i` is the variable `X i` of `A[[X]]`. -/
@[simp]
theorem coe_weightedX [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T}
    (i : Fin k) :
    (weightedX T hT i : MvPowerSeries (Fin k) A) = MvPowerSeries.X i := (rfl)

/-- `A⟨X⟩_T` is an `A`-algebra, via the constant series. -/
noncomputable instance weightedRestrictedSubring.instAlgebra [NonarchimedeanRing A]
    (T : Fin k → Set A) (hT : IsWeightFamily T) : Algebra A (weightedRestrictedSubring T hT) :=
  (weightedC T hT).toAlgebra

/-- The structure map of the `A`-algebra `A⟨X⟩_T` is the constant-series embedding. -/
@[simp]
theorem algebraMap_weightedRestrictedSubring [NonarchimedeanRing A] (T : Fin k → Set A)
    (hT : IsWeightFamily T) : algebraMap A (weightedRestrictedSubring T hT) = weightedC T hT :=
  (rfl)

/-- **The structure map into a weighted restricted-series ring is injective**, since it is the
constant-series embedding. -/
theorem algebraMap_weightedRestrictedSubring_injective [NonarchimedeanRing A]
    (T : Fin k → Set A) (hT : IsWeightFamily T) :
    Function.Injective (algebraMap A (weightedRestrictedSubring T hT)) := by
  rw [algebraMap_weightedRestrictedSubring]
  exact weightedC_injective T hT

/-- **The diagonal structure map into a product of weighted restricted-series rings is
injective.** -/
theorem algebraMap_prod_weightedRestrictedSubring_injective [NonarchimedeanRing A] {m : ℕ}
    (T : Fin k → Set A) (S : Fin m → Set A) (hT : IsWeightFamily T) (hS : IsWeightFamily S) :
    Function.Injective (algebraMap A
      (weightedRestrictedSubring T hT × weightedRestrictedSubring S hS)) :=
  fun _ _ h ↦ algebraMap_weightedRestrictedSubring_injective T hT (by
    simpa using congrArg Prod.fst h)

/-- **Wedhorn's neighbourhood subgroups** `U⟨X⟩`: the series all of whose coefficients — not
merely almost all — satisfy the `U` bound. These are the fundamental system of neighbourhoods of
zero for the topology on `A⟨X⟩_T`. -/
def weightedNhd [NonarchimedeanRing A] (T : Fin k → Set A) (hT : IsWeightFamily T)
    (U : AddSubgroup A) : AddSubgroup (weightedRestrictedSubring T hT) where
  carrier := {f | ∀ ν, MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A) ∈ weightMul T ν U}
  add_mem' hf hg ν := by simpa using (weightMul T ν U).add_mem (hf ν) (hg ν)
  zero_mem' ν := by simp
  neg_mem' hf ν := by simpa using (weightMul T ν U).neg_mem (hf ν)

/-- Membership in `U⟨X⟩` is the `U` bound on every coefficient. -/
@[simp]
theorem mem_weightedNhd [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T}
    {U : AddSubgroup A} {f : weightedRestrictedSubring T hT} :
    f ∈ weightedNhd T hT U ↔
      ∀ ν, MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A) ∈ weightMul T ν U := (Iff.rfl)

/-- The zero subgroup bounds exactly the zero series. -/
@[simp]
theorem weightedNhd_bot [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T} :
    weightedNhd T hT ⊥ = ⊥ := by
  ext f
  simp only [mem_weightedNhd, weightMul_bot, AddSubgroup.mem_bot]
  exact ⟨fun h ↦ Subtype.ext (MvPowerSeries.ext fun ν ↦ by simpa using h ν),
    fun h ν ↦ by simp [h]⟩

/-- **Wedhorn Example 5.54, bundled**: for the trivial weight, `A⟨X⟩_T` *is* the ordinary ring of
restricted power series, not merely a predicate-level equivalent. -/
theorem weightedRestrictedSubring_one_weight [NonarchimedeanRing A] :
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight
      = restrictedMvPowerSeriesSubring k A := by
  ext f
  rw [mem_weightedRestrictedSubring, mem_restrictedMvPowerSeriesSubring,
    isWeightedRestricted_one_weight_iff, isRestricted_iff_coeff]

/-- **The weighted variable is the restricted variable.** Transporting `weightedX` along the
identification above gives `restrictedX`.

`weightedRestrictedSubring_one_weight` is an equality of subrings, so it transports elements along
`RingEquiv.subringCongr`; what it does not say is where the generators go. This and the companion
below say it, so that a generator-level statement proved over one of the two subrings can be read
over the other instead of being re-transported at each use site. -/
@[simp]
theorem subringCongr_one_weight_weightedX [NonarchimedeanRing A] (i : Fin k) :
    RingEquiv.subringCongr (weightedRestrictedSubring_one_weight (k := k) (A := A))
        (weightedX _ isWeightFamily_one_weight i)
      = restrictedX i :=
  Subtype.ext (by simp)

/-- **The weighted constant is the algebra map.** Transporting `weightedC a` along the same
identification gives the image of `a` under the structure map of the restricted subring. -/
@[simp]
theorem subringCongr_one_weight_weightedC [NonarchimedeanRing A] (a : A) :
    RingEquiv.subringCongr (weightedRestrictedSubring_one_weight (k := k) (A := A))
        (weightedC _ isWeightFamily_one_weight a)
      = algebraMap A (restrictedMvPowerSeriesSubring k A) a :=
  Subtype.ext (by simp [MvPowerSeries.algebraMap_apply])

/-- The neighbourhood subgroups are monotone in `U`. -/
theorem weightedNhd_mono [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T}
    {U V : AddSubgroup A} (h : U ≤ V) : weightedNhd T hT U ≤ weightedNhd T hT V :=
  fun _ hf ν ↦ weightMul_mono T ν h (hf ν)

/-- **The multiplicative half of the neighbourhood basis**: if `W · W ⊆ U` then the product of two
elements of `W⟨X⟩` lies in `U⟨X⟩`. This is the condition
`RingSubgroupsBasis` calls `mul`, and unlike multiplicative closure of the ring it needs no
finiteness argument. -/
theorem mul_mem_weightedNhd [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} {W U : AddSubgroup A} (hWU : (W : Set A) * (W : Set A) ⊆ (U : Set A))
    {f g : weightedRestrictedSubring T hT} (hf : f ∈ weightedNhd T hT W)
    (hg : g ∈ weightedNhd T hT W) : f * g ∈ weightedNhd T hT U := by
  intro ν
  have := coeff_mul_mem_weightMul (T := T) (V := W) (W := W) hf hg ν
  exact weightMul_mono T ν ((AddSubgroup.closure_le _).mpr hWU) this

/-- A constant series lies in `U⟨X⟩` exactly when its value lies in `U`: the constant coefficient is
unweighted, since `T⁰ · U` is `U`, and every other coefficient vanishes. -/
-- Apply before `mem_weightedNhd`, which expands the bound on every coefficient.
@[simp 1100]
theorem weightedC_mem_weightedNhd [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) {U : AddSubgroup A} {a : A} :
    weightedC T hT a ∈ weightedNhd T hT U ↔ a ∈ U := by
  classical
  refine ⟨fun h ↦ ?_, fun ha ν ↦ ?_⟩
  · simpa using mem_weightedNhd.mp h 0
  · rw [coe_weightedC, MvPowerSeries.coeff_C]
    split_ifs with h
    · rw [h, weightMul_zero]
      exact ha
    · exact (weightMul T ν U).zero_mem

/-- `R⟨X⟩_T` for a subring `R` of `A`: the series all of whose coefficients meet the `R` bound,
`aν ∈ Tν · R` for every `ν`. Its carrier is the subgroup `TauCeti.Huber.weightedNhd` of `R`; that
it is a subring is coefficientwise multiplicativity of `R`.

For a ring of definition `A₀` this is the ring of definition `A₀⟨X⟩_T`
(`TauCeti.Huber.PairOfDefinition.weightedRingOfDefinition`); for a ring of integral elements `A⁺`
it is the subring whose integral closure is the plus ring of `A⟨X⟩_T`
(`TauCeti.Huber.Pair.weighted`). -/
def weightedSubring [NonarchimedeanRing A] (T : Fin k → Set A) (hT : IsWeightFamily T)
    (R : Subring A) : Subring (weightedRestrictedSubring T hT) where
  __ := weightedNhd T hT R.toAddSubgroup
  one_mem' := by simpa using (weightedC_mem_weightedNhd hT (U := R.toAddSubgroup)).mpr R.one_mem
  mul_mem' hf hg := mul_mem_weightedNhd
    (Set.mul_subset_iff.mpr fun _ ha _ hb ↦ R.mul_mem ha hb) hf hg

/-- Membership in `R⟨X⟩_T` is the `R` bound on every coefficient. -/
@[simp]
theorem mem_weightedSubring [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T}
    {R : Subring A} {f : weightedRestrictedSubring T hT} :
    f ∈ weightedSubring T hT R ↔ f ∈ weightedNhd T hT R.toAddSubgroup := (Iff.rfl)

/-- The additive subgroup of `R⟨X⟩_T` consists of the series with the `R` bound on every
coefficient. -/
@[simp]
theorem toAddSubgroup_weightedSubring [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} {R : Subring A} :
    (weightedSubring T hT R).toAddSubgroup = weightedNhd T hT R.toAddSubgroup := (rfl)

/-- `R⟨X⟩_T` is monotone in `R`. -/
theorem weightedSubring_mono [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T}
    {R S : Subring A} (h : R ≤ S) : weightedSubring T hT R ≤ weightedSubring T hT S :=
  fun _ hf ↦ weightedNhd_mono (U := R.toAddSubgroup) (V := S.toAddSubgroup) h hf

/-- A constant series lies in `R⟨X⟩_T` exactly when its value lies in `R`. -/
-- Apply before `mem_weightedSubring`, which expands the bound on every coefficient.
@[simp 1100]
theorem weightedC_mem_weightedSubring [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) {R : Subring A} {a : A} :
    weightedC T hT a ∈ weightedSubring T hT R ↔ a ∈ R :=
  weightedC_mem_weightedNhd hT

/-- **The left-multiplication half of the neighbourhood basis**: for a fixed `x ∈ A⟨X⟩_T` and an
open subgroup `U`, some `V⟨X⟩` is carried into `U⟨X⟩` by multiplication by `x`. This is the
condition `RingSubgroupsBasis` calls `leftMul`.

Unlike `TauCeti.Huber.mul_mem_weightedNhd` this does need the bad coefficients of `x` handled,
since `x` is only restricted rather than uniformly bounded — but no exceptional set of `ν`
survives, because the absorbing subgroup works for every `β` at once. -/
theorem exists_weightedNhd_mul_mem [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T)
    (x : weightedRestrictedSubring T hT) (U : OpenAddSubgroup A) :
    ∃ V : OpenAddSubgroup A, ∀ g : weightedRestrictedSubring T hT,
      g ∈ weightedNhd T hT V.toAddSubgroup → x * g ∈ weightedNhd T hT U.toAddSubgroup := by
  classical
  have hUnhds : (U : Set A) ∈ nhds (0 : A) := U.isOpen.mem_nhds U.zero_mem
  obtain ⟨W, hWU⟩ := NonarchimedeanRing.mul_subset U
  have hx : IsWeightedRestricted T (x : MvPowerSeries (Fin k) A) := x.property
  have hF := hx.finite_coeff_notMem W
  obtain ⟨Zx, hZx⟩ := NonarchimedeanAddGroup.exists_openAddSubgroup_forall_mul_mem hF.toFinset
    (fun α ↦ MvPowerSeries.coeff α (x : MvPowerSeries (Fin k) A))
    (fun α ↦ weightMul T α U.toAddSubgroup) (fun α _ ↦ hT.weightMul_mem_nhds α hUnhds)
  refine ⟨W ⊓ Zx, fun g hg ν ↦ ?_⟩
  have hZleW : (W ⊓ Zx : OpenAddSubgroup A) ≤ W := inf_le_left
  have hZleZx : (W ⊓ Zx : OpenAddSubgroup A) ≤ Zx := inf_le_right
  rw [Subring.coe_mul, MvPowerSeries.coeff_mul]
  refine sum_mem fun p hp ↦ ?_
  have hsum : p.1 + p.2 = ν := Finset.mem_antidiagonal.mp hp
  by_cases hp1 : MvPowerSeries.coeff p.1 (x : MvPowerSeries (Fin k) A)
      ∈ weightMul T p.1 W.toAddSubgroup
  · -- `p.1` meets the `W` bound, and every coefficient of `g` meets the `W ⊓ Zx` bound
    exact mul_mem_weightMul_of_mul_subset hsum hWU hp1 (weightMul_mono T p.2 hZleW (hg p.2))
  · -- `p.1` is one of the finitely many bad coefficients: absorb it
    rw [← hsum]
    exact mul_mem_weightMul_of_forall_mul_mem
      (fun z hz ↦ hZx p.1 (hF.mem_toFinset.mpr hp1) z (hZleZx hz)) (hg p.2)

/-- **The neighbourhood basis of `A⟨X⟩_T`**: the subgroups `U⟨X⟩`, as `U` ranges over the open
subgroups of `A`, are a `RingSubgroupsBasis`. This is Wedhorn's assertion that they form a
fundamental system of neighbourhoods of zero for a ring topology. -/
theorem weightedNhd_subgroups_basis [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) :
    RingSubgroupsBasis fun U : OpenAddSubgroup A ↦ weightedNhd T hT U.toAddSubgroup :=
  .of_comm _
    (fun U V ↦ ⟨U ⊓ V, le_inf (weightedNhd_mono inf_le_left) (weightedNhd_mono inf_le_right)⟩)
    (fun U ↦ by
      obtain ⟨W, hWU⟩ := NonarchimedeanRing.mul_subset U
      exact ⟨W, by
        rintro _ ⟨f, hf, g, hg, rfl⟩
        exact mul_mem_weightedNhd hWU hf hg⟩)
    (fun x U ↦ by
      obtain ⟨V, hV⟩ := exists_weightedNhd_mul_mem hT x U
      exact ⟨V, fun g hg ↦ hV g hg⟩)

/-- **Wedhorn's topology on `A⟨X⟩_T`** (Remark and Definition 5.48): the ring topology whose
neighbourhoods of zero are the `U⟨X⟩`.

Consumers should go through the contract lemmas below rather than unfolding this: the basis is
`hasBasis_nhds_zero_weightedTopology`, and `isTopologicalRing_weightedTopology` /
`nonarchimedeanRing_weightedTopology` give the structure.

It is an `instance` rather than a plain `def` so that a consumer of `A⟨X⟩_T` gets the topology,
and the `IsTopologicalRing` and `NonarchimedeanRing` structures below, by inference. Both `T` and
the standing hypothesis are implicit because they are read off the carrier's own type.

**On diamonds.** Mathlib does register a topology on `MvPowerSeries σ R`, but as a *scoped*
instance in `MvPowerSeries.WithPiTopology` (`Mathlib/RingTheory/MvPowerSeries/PiTopology.lean`).
It is therefore invisible here. A downstream file that opened the scope would not be asked which
topology is meant: instance search silently returns `weightedTopology` (not defeq to the induced
subtype topology on the carrier). -/
noncomputable instance weightedTopology [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} : TopologicalSpace (weightedRestrictedSubring T hT) :=
  (weightedNhd_subgroups_basis hT).topology

/-- The `U⟨X⟩` are a basis of neighbourhoods of zero for `weightedTopology`. -/
theorem hasBasis_nhds_zero_weightedTopology [NonarchimedeanRing A] {T : Fin k → Set A}
    (hT : IsWeightFamily T) :
    (nhds (0 : weightedRestrictedSubring T hT)).HasBasis (fun _ : OpenAddSubgroup A ↦ True)
      fun U ↦ (weightedNhd T hT U.toAddSubgroup : Set (weightedRestrictedSubring T hT)) :=
  (weightedNhd_subgroups_basis hT).hasBasis_nhds_zero

/-- `A⟨X⟩_T` is a topological ring. -/
instance isTopologicalRing_weightedTopology [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} : IsTopologicalRing (weightedRestrictedSubring T hT) :=
  (weightedNhd_subgroups_basis hT).toRingFilterBasis.isTopologicalRing

/-- `A⟨X⟩_T` is nonarchimedean: it inherits a basis of open additive subgroups at zero, as every
ring built from a `RingSubgroupsBasis` does. -/
instance nonarchimedeanRing_weightedTopology [NonarchimedeanRing A] {T : Fin k → Set A}
    {hT : IsWeightFamily T} : NonarchimedeanRing (weightedRestrictedSubring T hT) :=
  (weightedNhd_subgroups_basis hT).nonarchimedean

/-- `U⟨X⟩` is open in `A⟨X⟩_T` when `U` is open in `A`: it is one of the basic neighbourhoods of
zero, and an additive subgroup that is a neighbourhood of zero is open. -/
theorem isOpen_weightedNhd [NonarchimedeanRing A] {T : Fin k → Set A} (hT : IsWeightFamily T)
    {U : AddSubgroup A} (hU : IsOpen (U : Set A)) :
    IsOpen (weightedNhd T hT U : Set (weightedRestrictedSubring T hT)) :=
  ((weightedNhd_subgroups_basis hT).openAddSubgroup ⟨U, hU⟩).isOpen'

/-- `U⟨X⟩_T` is closed in `A⟨X⟩_T` when `U` is open in `A`, being an open subgroup. -/
theorem isClosed_weightedNhd [NonarchimedeanRing A] {T : Fin k → Set A} (hT : IsWeightFamily T)
    {U : AddSubgroup A} (hU : IsOpen (U : Set A)) :
    IsClosed (weightedNhd T hT U : Set (weightedRestrictedSubring T hT)) :=
  AddSubgroup.isClosed_of_isOpen _ (isOpen_weightedNhd hT hU)

/-- `R⟨X⟩_T` is open in `A⟨X⟩_T` when `R` is open in `A`. -/
theorem isOpen_weightedSubring [NonarchimedeanRing A] {T : Fin k → Set A} (hT : IsWeightFamily T)
    {R : Subring A} (hR : IsOpen (R : Set A)) :
    IsOpen (weightedSubring T hT R : Set (weightedRestrictedSubring T hT)) :=
  isOpen_weightedNhd hT (U := R.toAddSubgroup) hR

/-- A weighted restricted power series is the sum of its monomials. -/
theorem weightedRestrictedSubring.hasSum_of_monomials_self [NonarchimedeanRing A]
    {T : Fin k → Set A} {hT : IsWeightFamily T} (f : weightedRestrictedSubring T hT) :
    HasSum (fun ν ↦ algebraMap A (weightedRestrictedSubring T hT)
      (MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A)) * ∏ i, weightedX T hT i ^ ν i) f := by
  set a := fun ν ↦ MvPowerSeries.coeff ν (f : MvPowerSeries (Fin k) A) with ha
  set t := fun ν ↦ algebraMap A (weightedRestrictedSubring T hT) (a ν) *
    ∏ i, weightedX T hT i ^ ν i with ht
  have hcoe (ν) : (t ν : MvPowerSeries (Fin k) A) = MvPowerSeries.monomial ν (a ν) := by
    rw [← MvPolynomial.coe_monomial, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
      ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_mul, map_prod]
    simp [ht, algebraMap_weightedRestrictedSubring]
  rw [HasSum, SummationFilter.unconditional_filter, ← tendsto_sub_nhds_zero_iff]
  refine (hasBasis_nhds_zero_weightedTopology hT).tendsto_right_iff.mpr fun U _ ↦ ?_
  have hfin := Filter.eventually_cofinite.mp
    (isWeightedRestricted_iff.mp (mem_weightedRestrictedSubring.mp f.property) U)
  filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with S hS
  refine mem_weightedNhd.mpr fun μ ↦ ?_
  have hsum : MvPowerSeries.coeff μ ((∑ ν ∈ S, t ν - f : weightedRestrictedSubring T hT) :
      MvPowerSeries (Fin k) A) = (if μ ∈ S then a μ else 0) - a μ := by
    classical
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, map_sub, map_sum]
    simp [hcoe, MvPowerSeries.coeff_monomial, ha]
  rw [hsum]
  split_ifs with hμ
  · simp
  · rw [zero_sub]
    refine neg_mem ?_
    by_contra h
    exact hμ (hS (hfin.mem_toFinset.mpr h))

/-- The constant-series embedding `A → A⟨X⟩_T` is continuous.

A constant series has its only nonzero coefficient at `ν = 0`, where `T⁰ · U` is `U` itself, so
the open subgroup `U` already witnesses continuity at zero. -/
theorem continuous_weightedC [NonarchimedeanRing A] {T : Fin k → Set A} (hT : IsWeightFamily T) :
    Continuous (weightedC T hT) := by
  refine continuous_of_continuousAt_zero (weightedC T hT) ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_weightedTopology hT).tendsto_right_iff]
  intro U _
  filter_upwards [U.isOpen.mem_nhds U.zero_mem] with a ha
  exact (weightedC_mem_weightedNhd hT).mpr ha

/-- Over a discrete ring every weighted topology is discrete: `⊥⟨X⟩ = {0}` is open. -/
instance discreteTopology_weightedRestrictedSubring [NonarchimedeanRing A] [DiscreteTopology A]
    {T : Fin k → Set A} {hT : IsWeightFamily T} :
    DiscreteTopology (weightedRestrictedSubring T hT) := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  simpa only [weightedNhd_bot, AddSubgroup.coe_bot] using
    (isOpen_weightedNhd hT (U := ⊥) (isOpen_discrete _))

/-! ### Zero variables

At `k = 0` the coefficient index `Fin 0 →₀ ℕ` is a singleton: a series is its constant coefficient
and nothing else. So restrictedness is vacuous, and the basic neighbourhood cut out by a subgroup
`U` is exactly the series whose one coefficient lies in `U`, which is `U`.

Neither fact mentions the weight, so the whole section is stated for an arbitrary
`T : Fin 0 → Set A` — at `Fin 0` the only multi-index is `0`, and `weightMul T 0 U` is `U` for
every `T`. The weight-family hypothesis is not carried either: it quantifies over the index, so
`isWeightFamily_fin_zero` discharges it outright. -/

section ZeroVariables

variable (T : Fin 0 → Set A)

/-- **At zero variables every power series is restricted, whatever the weight.** There is only one
monomial, so every series has finite support. -/
@[simp]
theorem weightedRestrictedSubring_fin_zero [NonarchimedeanRing A] :
    weightedRestrictedSubring T (isWeightFamily_fin_zero T) = ⊤ := by
  ext f
  simpa using isWeightedRestricted_of_finite_support T (Set.toFinite _)

/-- **`A⟨⟩ = A`**: the restricted power series in no variables are `A` itself, as a ring. -/
noncomputable def weightedRestrictedSubringFinZeroEquiv [NonarchimedeanRing A] :
    weightedRestrictedSubring T (isWeightFamily_fin_zero T) ≃+* A :=
  (RingEquiv.subringCongr (weightedRestrictedSubring_fin_zero T)).trans <|
    Subring.topEquiv.trans (MvPowerSeries.isEmptyEquiv (Fin 0) A).toRingEquiv

/-- The zero-variable comparison is the constant coefficient. -/
@[simp]
theorem weightedRestrictedSubringFinZeroEquiv_apply [NonarchimedeanRing A]
    (f : weightedRestrictedSubring T (isWeightFamily_fin_zero T)) :
    weightedRestrictedSubringFinZeroEquiv T f =
      MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 0) A) := by
  simp [weightedRestrictedSubringFinZeroEquiv, RingEquiv.trans_apply,
    MvPowerSeries.isEmptyEquiv_apply]

/-- The zero-variable comparison is continuous. -/
theorem continuous_weightedRestrictedSubringFinZeroEquiv [NonarchimedeanRing A] :
    Continuous (weightedRestrictedSubringFinZeroEquiv T) := by
  refine continuous_of_continuousAt_zero
    (weightedRestrictedSubringFinZeroEquiv T).toAddMonoidHom ?_
  rw [ContinuousAt, map_zero,
    (hasBasis_nhds_zero_weightedTopology (isWeightFamily_fin_zero T)).tendsto_left_iff]
  intro V hV
  obtain ⟨U, hUV⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
  refine ⟨U, trivial, fun f hf ↦ hUV ?_⟩
  have h := mem_weightedNhd.mp hf 0
  rw [weightMul_zero] at h
  simpa using h

/-- The inverse comparison sends `a` to the constant series. -/
@[simp]
theorem coe_weightedRestrictedSubringFinZeroEquiv_symm_apply [NonarchimedeanRing A] (a : A) :
    (((weightedRestrictedSubringFinZeroEquiv T).symm a :
        weightedRestrictedSubring T (isWeightFamily_fin_zero T)) :
      MvPowerSeries (Fin 0) A) = MvPowerSeries.C a := by
  simp [weightedRestrictedSubringFinZeroEquiv, RingEquiv.symm_trans_apply,
    MvPowerSeries.isEmptyEquiv_symm_apply]

/-- The inverse of the zero-variable comparison is continuous: it *is* the constant-series map
`weightedC`, whose continuity is already known. -/
theorem continuous_weightedRestrictedSubringFinZeroEquiv_symm [NonarchimedeanRing A] :
    Continuous (weightedRestrictedSubringFinZeroEquiv T).symm :=
  (continuous_weightedC (isWeightFamily_fin_zero T)).congr fun a ↦ Subtype.ext (by simp)

end ZeroVariables

/-! ### The uniform structure

`A⟨X⟩_T` carries the group uniformity of its additive topological group, so that its separated
completion can be formed. As with `weightedTopology` there is no diamond to fear: Mathlib's
uniformity on `MvPowerSeries` (like its topology) lives in the scoped
`MvPowerSeries.WithPiTopology`, so nothing else registers a `UniformSpace` on this carrier. -/

noncomputable instance [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T} :
    UniformSpace (weightedRestrictedSubring T hT) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T} :
    IsUniformAddGroup (weightedRestrictedSubring T hT) :=
  isUniformAddGroup_of_addCommGroup

instance [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T} :
    ContinuousSMul A (weightedRestrictedSubring T hT) :=
  continuousSMul_of_algebraMap _ _ (continuous_weightedC hT)

instance [NonarchimedeanRing A] {T : Fin k → Set A} {hT : IsWeightFamily T} :
    UniformContinuousConstSMul A (weightedRestrictedSubring T hT) :=
  uniformContinuousConstSMul_of_continuousConstSMul _ _

end Topological

end WeightMul

end

end TauCeti.Huber
