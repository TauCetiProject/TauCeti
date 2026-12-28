/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Algebra.Ring.GeomSum
public import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.FrobeniusElement
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Decomposition groups, inertia groups and Frobenius elements at a place of a fixed closure

Let `Ω` be a field and `Γ` a group acting on `Ω` by ring automorphisms, for instance the
absolute Galois group `Gal(Ω/K)` of a fixed algebraic closure `Ω` of a number field `K`.
A finite place of `Ω` is read here as its valuation subring `A` of `Ω`, and this file sets up
the vocabulary of such places for a general acting group `Γ`:

* the *decomposition group* `A.decompositionGroup Γ` of `A`, the stabiliser of `A` in `Γ`;
* the predicate `A.IsFrob q σ`, saying that `σ` is a *Frobenius element for `q` at `A`*:
  `σ` lies in the decomposition group and `σ(x) - x ^ q` lies in the maximal ideal
  `A.nonunits` of `A` for every `x ∈ A`;
* the *inertia group* `A.inertiaGroup Γ`, the subgroup of Frobenius elements for `q = 1`.

The calculus of Frobenius elements is proved: conjugation
(`ValuationSubring.IsFrob.conj`), the product law and its converse
(`ValuationSubring.IsFrob.mul`, `ValuationSubring.IsFrob.mul_iff`), and that two Frobenius
elements for the same `q` differ by inertia
(`ValuationSubring.IsFrob.inv_mul_mem_inertiaGroup`). In particular the inertia group is
normal in the decomposition group
(`ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup`), in fact a normal
subgroup of it
(`ValuationSubring.normal_inertiaGroup_subgroupOf_decompositionGroup`), and both
groups conjugate under translation of the place
(`ValuationSubring.decompositionGroup_smul`,
`ValuationSubring.inertiaGroup_smul`). If a ring map `f : Ω →+* Ω'` intertwines `σ ∈ Γ` with
`τ ∈ Γ'` and `τ` is a Frobenius element for `q` at a place `A'` of `Ω'`, then `σ` is one at the
pulled-back place `A'.comap f` (`ValuationSubring.IsFrob.comap`,
`ValuationSubring.mem_decompositionGroup_comap`); for `f` equivariant along a group homomorphism
`φ : Γ →* Γ'` this gives the subgroup inclusions `ValuationSubring.comap_decompositionGroup_le`
and `ValuationSubring.comap_inertiaGroup_le`. A Frobenius element for `q` raises every `N`-th
root of unity to its `q`-th power when `N` is a unit at `A`
(`ValuationSubring.IsFrob.smul_eq_pow_of_pow_eq_one`), so inertia fixes these roots of unity
(`ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_eq_one`); it also fixes every unit `y` of
`A` whose `N`-th power it fixes (`ValuationSubring.smul_eq_of_mem_inertiaGroup_of_smul_pow_eq`),
and the `(m a)`-th roots of unity if it fixes the `m`-th ones and `a` is a unit at `A`
(`ValuationSubring.smul_eq_of_mem_inertiaGroup_of_pow_mul_eq_one`).
At a place above a prime `q` the decomposition group fixes the roots of unity of order dividing
`q - 1` (`ValuationSubring.smul_eq_of_mem_decompositionGroup_of_pow_eq_one`).
The conjugates of a valuation with trivial decomposition group are pairwise inequivalent
(`Valuation.eq_of_decompositionGroup_eq_bot_of_isEquiv_comap`).
Closedness of these groups for a topological `Γ` is in
`TauCeti/RingTheory/Valuation/Ramification/DecompositionGroup/Topology.lean`.

Mathlib's `ValuationSubring.decompositionSubgroup` and `ValuationSubring.inertiaSubgroup`
are stated only for the automorphism group `L ≃ₐ[K] L` of a single field extension; the
present definitions are the form read at a fixed algebraic closure, where `Γ` is an
arbitrary (for instance profinite) group acting on `Ω`.

Tau Ceti's absolute-value API (`TauCeti/Analysis/AbsoluteValue/Frobenius.lean` and
`TauCeti/Analysis/AbsoluteValue/Inertia.lean`) proves the analogous calculus for the
congruence `w (σ • x - x ^ q) < 1` attached to a single nonarchimedean absolute value
`w`, relative to the centre of `w`; the bridge lemma
`AbsoluteValue.forall_mem_valuationSubring_smul_sub_pow_mem_nonunits_iff` translates
the congruence condition between the two forms when `A = w.valuationSubring`. The
present file is the valuation-subring form for an arbitrary `A` and an arbitrary
acting group `Γ`, with the decomposition-group membership carried throughout.

## Provenance

The definitions and statements follow `New.decompGroup`, `New.inertiaGroup`, `New.IsFrob`,
`New.mem_decompGroup_iff`, `New.decompGroup.map`, `New.IsFrob.conj`, `New.IsFrob.mul_iff`,
`New.IsFrob.inv_mul_mem_inertiaGroup` and `New.IsFrob.map` in
`grh/src/Lib/ClassField/Places/GaloisDefs.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
`ValuationSubring.smul_eq_of_mem_decompositionGroup_of_pow_eq_one` is adapted from
`New.decompGroup_le_cycloGalGroup` in `src/Lib/ClassField/GreenbergWiles/SelmerModules.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from grh-lean), stated for any valuation subring and any acting group.
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {Ω : Type*} [Field Ω] (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω)

/-- **The decomposition group of a place of `Ω`.** For a valuation subring `A` of `Ω`
(the valuation subring of a finite place of a fixed algebraic closure `Ω`) and a group
`Γ` acting on `Ω` by ring automorphisms, `A.decompositionGroup Γ` is the stabiliser of `A`
in `Γ`. -/
def decompositionGroup : Subgroup Γ :=
  MulAction.stabilizer Γ A

@[simp]
theorem mem_decompositionGroup_iff {σ : Γ} : σ ∈ A.decompositionGroup Γ ↔ σ • A = A :=
  MulAction.mem_stabilizer_iff

/-- An element of the decomposition group preserves the valuation subring. -/
theorem smul_mem_of_mem_decompositionGroup {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ) {x : Ω}
    (hx : x ∈ A) : σ • x ∈ A := by
  have h := A.smul_mem_pointwise_smul σ x hx
  rwa [(A.mem_decompositionGroup_iff Γ).mp hσ] at h

/-- An element of the decomposition group preserves the maximal ideal of `A`. -/
theorem smul_mem_nonunits_of_mem_decompositionGroup {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ)
    {y : Ω} (hy : y ∈ A.nonunits) : σ • y ∈ A.nonunits := by
  have h := (smul_mem_nonunits_pointwise_smul_iff (g := σ)).mpr hy
  rwa [(A.mem_decompositionGroup_iff Γ).mp hσ] at h

/-- **Conjugation of decomposition groups.** The decomposition group of the translated
place `g • A` is the conjugate of the decomposition group of `A` by `g`. -/
theorem decompositionGroup_smul (g : Γ) :
    (g • A).decompositionGroup Γ
      = (A.decompositionGroup Γ).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g A

/-- **Frobenius elements at a place of `Ω`.** An element `σ` of `Γ` is a *Frobenius
element for `q` at `A`* if `σ` lies in the decomposition group of `A` and
`σ(x) - x ^ q` lies in the maximal ideal `A.nonunits` of `A` for every `x ∈ A`.
An *arithmetic Frobenius* at `A` over a place `v` of the base field is a Frobenius
element for `q = q_v`, the cardinality of the residue field of `v`. -/
def IsFrob (q : ℕ) (σ : Γ) : Prop :=
  σ ∈ A.decompositionGroup Γ ∧ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits

/-- Unfolding lemma for `IsFrob`: membership in the decomposition group together with the
congruence `σ • x ≡ x ^ q` modulo the maximal ideal on `A`. -/
theorem isFrob_iff {q : ℕ} {σ : Γ} :
    A.IsFrob Γ q σ ↔ σ ∈ A.decompositionGroup Γ ∧ ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits :=
  Iff.rfl

/-- **Introduction rule for Frobenius elements.** An element of the decomposition
group whose translates differ from the `q`-th powers by elements of the maximal ideal
is a Frobenius element for `q`. -/
theorem IsFrob.intro {q : ℕ} {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ)
    (h : ∀ x : Ω, x ∈ A → σ • x - x ^ q ∈ A.nonunits) : A.IsFrob Γ q σ :=
  ⟨hσ, h⟩

theorem IsFrob.mem_decompositionGroup {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) :
    σ ∈ A.decompositionGroup Γ :=
  h.1

theorem IsFrob.sub_pow_mem_nonunits {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) {x : Ω}
    (hx : x ∈ A) : σ • x - x ^ q ∈ A.nonunits :=
  h.2 x hx

/-- **The valuation congruence of a Frobenius element.** A Frobenius element `σ` for `q` at `A`
satisfies `v (σ • x - x ^ q) < 1` for every `x` with `v x ≤ 1`, where `v` is the valuation of
`A`. -/
theorem IsFrob.valuation_smul_sub_pow_lt_one {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) (x : Ω)
    (hx : A.valuation x ≤ 1) : A.valuation (σ • x - x ^ q) < 1 :=
  A.mem_nonunits_iff.1 (IsFrob.sub_pow_mem_nonunits Γ A h ((A.valuation_le_one_iff x).1 hx))

/-- The difference `(σ • x) ^ q' - (x ^ q) ^ q'` of a Frobenius element lies in the
maximal ideal: it is `(σ • x - x ^ q)` times an element of `A`, by the geometric sum
identity. -/
private theorem IsFrob.sub_pow_pow_mem_nonunits {q q' : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ)
    {x : Ω} (hx : x ∈ A) : (σ • x) ^ q' - (x ^ q) ^ q' ∈ A.nonunits := by
  have hxσ : σ • x ∈ A := A.smul_mem_of_mem_decompositionGroup Γ h.1 hx
  have htA : (∑ i ∈ Finset.range q', (σ • x) ^ i * (x ^ q) ^ (q' - 1 - i)) ∈ A :=
    sum_mem fun i _ => mul_mem A _ _ (pow_mem hxσ i) (pow_mem (pow_mem hx q) _)
  have hgeo : (σ • x) ^ q' - (x ^ q) ^ q'
      = (∑ i ∈ Finset.range q', (σ • x) ^ i * (x ^ q) ^ (q' - 1 - i))
        * (σ • x - x ^ q) :=
    (geom_sum₂_mul (σ • x) (x ^ q) q').symm
  rw [hgeo]
  exact A.mul_mem_nonunits_left htA (h.2 x hx)

/-- **Conjugation of Frobenius elements.** If `σ` is a Frobenius element for `q` at `A`,
then `g * σ * g⁻¹` is a Frobenius element for `q` at the translated place `g • A`. -/
theorem IsFrob.conj {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) (g : Γ) :
    (g • A).IsFrob Γ q (g * σ * g⁻¹) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [mem_decompositionGroup_iff]
    calc (g * σ * g⁻¹) • (g • A) = g • (σ • A) := by
          rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g • A := by rw [(A.mem_decompositionGroup_iff Γ).mp h.1]
  · obtain ⟨y, hy, rfl⟩ := (ValuationSubring.mem_smul_pointwise_iff_exists g x A).mp hx
    have e1 : (g * σ * g⁻¹) • (g • y) = g • (σ • y) := by
      rw [mul_smul, mul_smul, inv_smul_smul]
    rw [e1, ← smul_pow', ← smul_sub]
    exact smul_mem_nonunits_pointwise_smul_iff.mpr (h.2 y hy)

/-- **The product law for Frobenius elements.** If `σ` is a Frobenius element for `q`
at `A` and `τ` is a Frobenius element for `q'` at `A`, then `σ * τ` is a Frobenius
element for `q * q'` at `A`. -/
theorem IsFrob.mul {q q' : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ) (hτ : A.IsFrob Γ q' τ) :
    A.IsFrob Γ (q * q') (σ * τ) := by
  refine ⟨Subgroup.mul_mem _ hσ.1 hτ.1, fun x hx => ?_⟩
  have key : (σ * τ) • x - x ^ (q * q')
      = σ • (τ • x - x ^ q') + ((σ • x) ^ q' - (x ^ q) ^ q') := by
    rw [mul_smul, smul_sub, smul_pow', pow_mul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [key]
  exact A.nonunits.add_mem
    (A.smul_mem_nonunits_of_mem_decompositionGroup Γ hσ.1 (hτ.2 x hx))
    (ValuationSubring.IsFrob.sub_pow_pow_mem_nonunits Γ A hσ hx)

/-- **The product law, converse form.** Given `σ` a Frobenius element for `q` at `A`,
the product `σ * τ` is a Frobenius element for `q * q'` at `A` if and only if `τ` is
a Frobenius element for `q'` at `A`. -/
theorem IsFrob.mul_iff {q q' : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ) :
    A.IsFrob Γ (q * q') (σ * τ) ↔ A.IsFrob Γ q' τ := by
  constructor
  · intro h
    have hτd : τ ∈ A.decompositionGroup Γ := by
      have e : τ = σ⁻¹ * (σ * τ) := (inv_mul_cancel_left σ τ).symm
      rw [e]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ.1) h.1
    refine ⟨hτd, fun x hx => ?_⟩
    have h1 : σ • (τ • x - x ^ q') ∈ A.nonunits := by
      have e : σ • (τ • x - x ^ q')
          = ((σ * τ) • x - x ^ (q * q')) - ((σ • x) ^ q' - (x ^ q) ^ q') := by
        rw [smul_sub, smul_pow', mul_smul, pow_mul]
        abel
      rw [e]
      exact A.nonunits.sub_mem (h.2 x hx)
        (ValuationSubring.IsFrob.sub_pow_pow_mem_nonunits Γ A hσ hx)
    have h2 : τ • x - x ^ q' = σ⁻¹ • (σ • (τ • x - x ^ q')) := by
      rw [inv_smul_smul]
    rw [h2]
    exact A.smul_mem_nonunits_of_mem_decompositionGroup Γ (Subgroup.inv_mem _ hσ.1) h1
  · intro h
    exact ValuationSubring.IsFrob.mul Γ A hσ h

/-- **The power law for Frobenius elements.** If `σ` is a Frobenius element for `q` at `A`,
then `σ ^ k` is a Frobenius element for `q ^ k` at `A` for every `k : ℕ`. -/
theorem IsFrob.pow {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    {q : ℕ} {σ : Γ} (hσ : A.IsFrob Γ q σ) (k : ℕ) :
    A.IsFrob Γ (q ^ k) (σ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨Subgroup.one_mem _, fun x _ ↦ ?_⟩
    rw [one_smul, pow_one, sub_self]
    exact A.nonunits.zero_mem
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ValuationSubring.IsFrob.mul Γ A ih hσ

/-- Restricting scalars of a field automorphism preserves the Frobenius property at `A`. -/
theorem IsFrob.restrictScalars {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra S Ω] [Algebra R Ω] [IsScalarTower R S Ω]
    {A : ValuationSubring Ω} {q : ℕ} {σ : Ω ≃ₐ[S] Ω}
    (hσ : A.IsFrob (Ω ≃ₐ[S] Ω) q σ) :
    A.IsFrob (Ω ≃ₐ[R] Ω) q (σ.restrictScalars R) := by
  refine ⟨?_, fun x hx ↦ by
    simpa only [AlgEquiv.smul_def, AlgEquiv.restrictScalars_apply] using hσ.2 x hx⟩
  rw [mem_decompositionGroup_iff]
  have hdecomp := (mem_decompositionGroup_iff (Γ := Ω ≃ₐ[S] Ω) A (σ := σ)).mp hσ.1
  ext x
  simpa [mem_pointwise_smul_iff_inv_smul_mem] using SetLike.ext_iff.mp hdecomp x

/-- Restricting the scalars of a field automorphism does not change its action on valuation
subrings. -/
@[simp]
theorem restrictScalars_smul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra S Ω]
    [Algebra R Ω] [IsScalarTower R S Ω] (σ : Ω ≃ₐ[S] Ω) (B : ValuationSubring Ω) :
    σ.restrictScalars R • B = σ • B := by
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem,
    ← AlgEquiv.restrictScalarsHom_apply, ← map_inv, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.smul_def, AlgEquiv.smul_def, AlgEquiv.restrictScalars_apply]

/-- A field automorphism lies in the decomposition group of `A` exactly when its restriction of
scalars does. This is not tagged `simp`, as `simp` proves it from `mem_decompositionGroup_iff` and
`restrictScalars_smul`. -/
theorem restrictScalars_mem_decompositionGroup_iff {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra S Ω] [Algebra R Ω] [IsScalarTower R S Ω] {A : ValuationSubring Ω}
    {σ : Ω ≃ₐ[S] Ω} :
    σ.restrictScalars R ∈ A.decompositionGroup (Ω ≃ₐ[R] Ω) ↔
      σ ∈ A.decompositionGroup (Ω ≃ₐ[S] Ω) := by
  rw [mem_decompositionGroup_iff, restrictScalars_smul, mem_decompositionGroup_iff]

/-- **The inertia group of a place of `Ω`.** The inertia group `A.inertiaGroup Γ` is
the subgroup of `Γ` formed by the Frobenius elements for `q = 1` at `A`: the elements
of the decomposition group acting trivially on the residue field of `A`. -/
def inertiaGroup : Subgroup Γ where
  carrier := {σ | A.IsFrob Γ 1 σ}
  one_mem' := by
    refine ⟨?_, fun x _ => ?_⟩
    · exact Subgroup.one_mem _
    · rw [one_smul, pow_one, sub_self]
      exact A.nonunits.zero_mem
  mul_mem' := fun {σ τ} hσ hτ => by
    have h := ValuationSubring.IsFrob.mul Γ A hσ hτ
    rwa [mul_one] at h
  inv_mem' := fun {σ} hσ => by
    refine ⟨Subgroup.inv_mem _ hσ.1, fun x hx => ?_⟩
    have hy : σ⁻¹ • x ∈ A :=
      A.smul_mem_of_mem_decompositionGroup Γ (Subgroup.inv_mem _ hσ.1) hx
    have h := hσ.2 (σ⁻¹ • x) hy
    rw [smul_inv_smul, pow_one] at h
    rw [pow_one, ← neg_sub]
    exact A.nonunits.neg_mem h

@[simp]
theorem mem_inertiaGroup_iff {σ : Γ} : σ ∈ A.inertiaGroup Γ ↔ A.IsFrob Γ 1 σ :=
  Iff.rfl

/-- The inertia group is contained in the decomposition group. -/
theorem inertiaGroup_le_decompositionGroup : A.inertiaGroup Γ ≤ A.decompositionGroup Γ :=
  fun _σ hσ => ((A.mem_inertiaGroup_iff Γ).mp hσ).1

/-- Restricting the scalars of a field automorphism preserves membership in the inertia group of
`A`. -/
theorem restrictScalars_mem_inertiaGroup {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra S Ω] [Algebra R Ω] [IsScalarTower R S Ω] {A : ValuationSubring Ω}
    {σ : Ω ≃ₐ[S] Ω} (hσ : σ ∈ A.inertiaGroup (Ω ≃ₐ[S] Ω)) :
    σ.restrictScalars R ∈ A.inertiaGroup (Ω ≃ₐ[R] Ω) :=
  (mem_inertiaGroup_iff _ A).mpr (((mem_inertiaGroup_iff _ A).mp hσ).restrictScalars (R := R))

/-- Two Frobenius elements for the same `q` at `A` differ by an element of the inertia
group: if `σ` and `τ` are both Frobenius elements for `q` at `A`, then `σ⁻¹ * τ` lies
in the inertia group of `A`. -/
theorem IsFrob.inv_mul_mem_inertiaGroup {q : ℕ} {σ τ : Γ} (hσ : A.IsFrob Γ q σ)
    (hτ : A.IsFrob Γ q τ) : σ⁻¹ * τ ∈ A.inertiaGroup Γ := by
  rw [A.mem_inertiaGroup_iff Γ]
  have h := (ValuationSubring.IsFrob.mul_iff Γ A hσ (q' := 1)).mp (by
    have e : σ * (σ⁻¹ * τ) = τ := mul_inv_cancel_left σ τ
    rw [e]
    simpa using hτ)
  exact h

/-- **The inertia group is normal in the decomposition group.** Conjugating an element
of the inertia group of `A` by an element of the decomposition group of `A` stays in
the inertia group. -/
theorem inertiaGroup.conj_mem_of_mem_decompositionGroup {σ g : Γ}
    (hσ : σ ∈ A.inertiaGroup Γ) (hg : g ∈ A.decompositionGroup Γ) :
    g * σ * g⁻¹ ∈ A.inertiaGroup Γ := by
  rw [A.mem_inertiaGroup_iff Γ] at hσ ⊢
  have h := ValuationSubring.IsFrob.conj Γ A hσ g
  rwa [(A.mem_decompositionGroup_iff Γ).mp hg] at h

/-- **The inertia group is a normal subgroup of the decomposition group.** -/
instance normal_inertiaGroup_subgroupOf_decompositionGroup :
    ((A.inertiaGroup Γ).subgroupOf (A.decompositionGroup Γ)).Normal :=
  (Subgroup.normal_subgroupOf_iff (A.inertiaGroup_le_decompositionGroup Γ)).mpr
    fun _ _ hσ hg =>
      ValuationSubring.inertiaGroup.conj_mem_of_mem_decompositionGroup Γ A hσ hg

/-- **Conjugation of inertia groups.** The inertia group of the translated place
`g • A` is the conjugate of the inertia group of `A` by `g`. -/
theorem inertiaGroup_smul (g : Γ) :
    (g • A).inertiaGroup Γ
      = (A.inertiaGroup Γ).map (MulAut.conj g).toMonoidHom := by
  ext σ
  rw [mem_inertiaGroup_iff, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨g⁻¹ * σ * g, ?_, ?_⟩
    · rw [mem_inertiaGroup_iff]
      have h' := ValuationSubring.IsFrob.conj Γ (g • A) h g⁻¹
      simpa only [inv_smul_smul, inv_inv] using h'
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
  · rintro ⟨τ, hτ, hστ⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hστ
    have hσ : σ = g * τ * g⁻¹ := hστ.symm
    rw [mem_inertiaGroup_iff] at hτ
    rw [hσ]
    exact ValuationSubring.IsFrob.conj Γ A hτ g

/-- **A Frobenius element on roots of unity.** If `σ` is a Frobenius element for `q` at `A` and
`N` is a unit at `A` (`v N = 1`), then `σ • ζ = ζ ^ q` for every `N`-th root of unity `ζ`. -/
theorem IsFrob.smul_eq_pow_of_pow_eq_one {q : ℕ} {σ : Γ} (h : A.IsFrob Γ q σ) {N : ℕ}
    (hN : A.valuation N = 1) {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ ^ q := by
  simpa using A.valuation.eq_pow_of_sub_pow_lt_one
    (σ := MulSemiringAction.toRingEquiv Γ Ω σ) hN hζ fun x hx ↦ by
      simpa only [MulSemiringAction.toRingEquiv_apply_apply] using
        IsFrob.valuation_smul_sub_pow_lt_one Γ A h x hx

/-- **Inertia fixes roots of unity of order prime to the residue characteristic.** An element of
the inertia group of `A` fixes every `N`-th root of unity, if `v N = 1`. -/
theorem smul_eq_of_mem_inertiaGroup_of_pow_eq_one {σ : Γ} (h : σ ∈ A.inertiaGroup Γ) {N : ℕ}
    (hN : A.valuation N = 1) {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ := by
  simpa using IsFrob.smul_eq_pow_of_pow_eq_one Γ A ((A.mem_inertiaGroup_iff Γ).1 h) hN hζ

/-- **Inertia fixes Kummer roots.** Let `σ` lie in the inertia group of `A` and `N` be a unit at
`A`. If `y` has valuation `1` and `σ` fixes `y ^ N`, then `σ` fixes `y`: `σ y / y` is an `N`-th
root of unity congruent to `1` modulo the maximal ideal of `A`. -/
theorem smul_eq_of_mem_inertiaGroup_of_smul_pow_eq {σ : Γ} (h : σ ∈ A.inertiaGroup Γ) {N : ℕ}
    (hN : A.valuation N = 1) {y : Ω} (hy : A.valuation y = 1) (hyN : σ • y ^ N = y ^ N) :
    σ • y = y := by
  have h1 := IsFrob.valuation_smul_sub_pow_lt_one Γ A ((A.mem_inertiaGroup_iff Γ).1 h) y hy.le
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hζN : (σ • y / y) ^ N = 1 := by
    rw [div_pow, ← smul_pow', hyN, div_self (pow_ne_zero _ hy0)]
  have hζ1 : A.valuation (σ • y / y - 1) < 1 := by
    rw [div_sub_one hy0, map_div₀, hy, div_one]
    simpa using h1
  have := A.valuation.eq_one_of_pow_eq_one_of_sub_one_lt_one hζN hN hζ1
  rwa [div_eq_one_iff_eq hy0] at this

/-- **Inertia and roots of unity of composite order.** Let `σ` lie in the inertia group of `A` and
fix the `m`-th roots of unity, and let `a` be a unit at `A`. Then `σ` fixes the `(m a)`-th roots of
unity. -/
theorem smul_eq_of_mem_inertiaGroup_of_pow_mul_eq_one {σ : Γ} (h : σ ∈ A.inertiaGroup Γ) {m a : ℕ}
    (hma : m * a ≠ 0) (ha : A.valuation a = 1) (hm : ∀ ζ : Ω, ζ ^ m = 1 → σ • ζ = ζ) {ζ : Ω}
    (hζ : ζ ^ (m * a) = 1) : σ • ζ = ζ :=
  smul_eq_of_mem_inertiaGroup_of_smul_pow_eq Γ A h ha
    (A.valuation.map_eq_one_of_pow_eq_one hma hζ) (hm _ (by rw [← pow_mul, mul_comm, hζ]))

/-- **The decomposition group fixes the roots of unity of order dividing `q - 1`.** If the prime
`q` lies in the maximal ideal of `A` and `N ∣ q - 1`, every element of the decomposition group of
`A` fixes every `N`-th root of unity. -/
theorem smul_eq_of_mem_decompositionGroup_of_pow_eq_one {q : ℕ} (hq : q.Prime)
    (hqA : A.valuation q < 1) {N : ℕ} (hN : N ∣ q - 1) {σ : Γ} (hσ : σ ∈ A.decompositionGroup Γ)
    {ζ : Ω} (hζ : ζ ^ N = 1) : σ • ζ = ζ := by
  have hmod : q ≡ 1 [MOD N] := ((Nat.modEq_iff_dvd' hq.one_le).2 hN).symm
  -- the residue of `ζ` is a root of `X ^ q - X`, so `ζ` is congruent to an integer `n`
  have hζq : ζ ^ q = ζ := by simpa only [pow_one] using pow_eq_pow_of_modEq hmod hζ
  obtain ⟨n, hn⟩ := A.exists_valuation_sub_intCast_lt_one_of_pow_eq_self hq hqA hζq
  -- `σ ζ - n = σ (ζ - n)` lies in the maximal ideal, as `ζ - n` does
  have hσn : A.valuation (σ • ζ - n) < 1 := by
    have h := smul_mem_nonunits_of_mem_decompositionGroup Γ A hσ (A.mem_nonunits_iff.2 hn)
    have hn' : σ • (n : Ω) = n := by
      simpa only [MulSemiringAction.toRingHom_apply] using
        map_intCast (MulSemiringAction.toRingHom Γ Ω σ) n
    rwa [smul_sub, hn', A.mem_nonunits_iff] at h
  have hsub : A.valuation (σ • ζ - ζ) < 1 := by
    rw [show σ • ζ - ζ = (σ • ζ - n) - (ζ - n) by ring]
    exact (A.valuation.map_sub _ _).trans_lt (max_lt hσn hn)
  -- `N` is prime to `q`, so congruent `N`-th roots of unity are equal
  have hNA : A.valuation N = 1 := by
    rw [A.valuation_natCast_eq_one_iff, (A.ringChar_residueField_eq_iff_valuation_lt_one hq).2 hqA]
    exact fun h ↦ hq.not_dvd_one ((hmod.dvd_iff h).mp dvd_rfl)
  exact A.valuation.eq_of_pow_eq_one_of_sub_lt_one (by rw [← smul_pow', hζ, smul_one]) hζ hNA hsub

/-! ### Frobenius elements along equivariant ring maps -/

/-- The decomposition group of `A` is the stabilizer of the set `A`: the coercion of valuation
subrings to sets is injective and equivariant. -/
theorem decompositionGroup_eq_stabilizer_coe :
    A.decompositionGroup Γ = MulAction.stabilizer Γ (A : Set Ω) := by
  have h := TauCeti.MulAction.stabilizer_eq_of_injective (G := Γ)
    (fun B : ValuationSubring Ω ↦ (B : Set Ω)) SetLike.coe_injective fun g ↦ coe_pointwise_smul g A
  beta_reduce at h
  -- `decompositionGroup` is by definition the stabilizer of `A`.
  rw [h, decompositionGroup]

/-- An element lies in the decomposition group of `A` exactly when its action preserves
membership in `A` in both directions. -/
theorem mem_decompositionGroup_iff_forall {σ : Γ} :
    σ ∈ A.decompositionGroup Γ ↔ ∀ x : Ω, σ • x ∈ A ↔ x ∈ A := by
  rw [decompositionGroup_eq_stabilizer_coe, MulAction.mem_stabilizer_set]
  simp only [SetLike.mem_coe]

section Comap

variable {Γ} {Ω' Γ' : Type*} [Field Ω'] [Group Γ'] [MulSemiringAction Γ' Ω'] {f : Ω →+* Ω'}

/-- **Decomposition groups along an intertwining pair.** If `f : Ω →+* Ω'` intertwines `σ ∈ Γ`
with `τ ∈ Γ'`, that is `f (σ • x) = τ • f x` for all `x`, and `τ` lies in the decomposition group
of a place `A'` of `Ω'`, then `σ` lies in the decomposition group of the pulled-back place
`A'.comap f`. -/
theorem mem_decompositionGroup_comap {σ : Γ} {τ : Γ'} (hf : ∀ x : Ω, f (σ • x) = τ • f x)
    {A' : ValuationSubring Ω'} (h : τ ∈ A'.decompositionGroup Γ') :
    σ ∈ (A'.comap f).decompositionGroup Γ :=
  (mem_decompositionGroup_iff_forall Γ _).2 fun x ↦ by
    rw [mem_comap, mem_comap, hf]
    exact (mem_decompositionGroup_iff_forall Γ' A').1 h (f x)

/-- **Frobenius elements along an intertwining pair.** If `f : Ω →+* Ω'` intertwines `σ ∈ Γ`
with `τ ∈ Γ'` and `τ` is a Frobenius element for `q` at a place `A'` of `Ω'`, then `σ` is a
Frobenius element for `q` at the pulled-back place `A'.comap f`. -/
theorem IsFrob.comap {σ : Γ} {τ : Γ'} (hf : ∀ x : Ω, f (σ • x) = τ • f x)
    {A' : ValuationSubring Ω'} {q : ℕ} (h : A'.IsFrob Γ' q τ) : (A'.comap f).IsFrob Γ q σ := by
  refine ⟨mem_decompositionGroup_comap hf h.1, fun x hx ↦ ?_⟩
  rw [mem_nonunits_comap, map_sub, hf, map_pow]
  exact h.2 _ (mem_comap.1 hx)

/-- Decomposition groups along equivariant ring maps: if `f : Ω →+* Ω'` is equivariant along a
group homomorphism `φ : Γ →* Γ'`, the preimage under `φ` of the decomposition group of a place
`A'` of `Ω'` lies in the decomposition group of the pulled-back place `A'.comap f`. -/
theorem comap_decompositionGroup_le {φ : Γ →* Γ'} (hf : ∀ (σ : Γ) (x : Ω), f (σ • x) = φ σ • f x)
    (A' : ValuationSubring Ω') :
    (A'.decompositionGroup Γ').comap φ ≤ (A'.comap f).decompositionGroup Γ :=
  fun σ h ↦ mem_decompositionGroup_comap (hf σ) (Subgroup.mem_comap.1 h)

/-- Inertia groups along equivariant ring maps: if `f : Ω →+* Ω'` is equivariant along a group
homomorphism `φ : Γ →* Γ'`, the preimage under `φ` of the inertia group of a place `A'` of `Ω'`
lies in the inertia group of the pulled-back place `A'.comap f`. -/
theorem comap_inertiaGroup_le {φ : Γ →* Γ'} (hf : ∀ (σ : Γ) (x : Ω), f (σ • x) = φ σ • f x)
    (A' : ValuationSubring Ω') : (A'.inertiaGroup Γ').comap φ ≤ (A'.comap f).inertiaGroup Γ :=
  fun σ h ↦ (mem_inertiaGroup_iff Γ _).2
    (IsFrob.comap (hf σ) ((mem_inertiaGroup_iff Γ' A').1 (Subgroup.mem_comap.1 h)))

end Comap

end ValuationSubring

namespace Valuation

/-- If the valuation ring of `w` has trivial decomposition group in `Γ`, then the conjugates
`w ∘ σ` for `σ ∈ Γ` are pairwise inequivalent. -/
theorem eq_of_decompositionGroup_eq_bot_of_isEquiv_comap {Ω Γ Γ₀ : Type*} [Field Ω] [Group Γ]
    [MulSemiringAction Γ Ω] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation Ω Γ₀}
    (h : w.valuationSubring.decompositionGroup Γ = ⊥) {σ τ : Γ}
    (he : (w.comap (MulSemiringAction.toRingHom Γ Ω σ)).IsEquiv
      (w.comap (MulSemiringAction.toRingHom Γ Ω τ))) : σ = τ := by
  have hmem : τ * σ⁻¹ ∈ w.valuationSubring.decompositionGroup Γ :=
    (ValuationSubring.mem_decompositionGroup_iff_forall ..).2 fun y ↦ by
      simpa [mul_smul] using (he.le_one_iff_le_one (x := σ⁻¹ • y)).symm
  rw [h, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem.symm

end Valuation
