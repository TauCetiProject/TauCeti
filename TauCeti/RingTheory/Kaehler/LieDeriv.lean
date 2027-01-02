/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Derivation.PPow
public import TauCeti.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Kaehler.MapSemilinear

/-!
# Lie derivatives on Kähler differentials

Let `R` and `S` be commutative rings with `[Algebra R S]`, and let `δ : Derivation k S S` be a
`k`-derivation of `S` over any commutative ring `k` with `[Algebra k S]` (without requiring `δ` to
vanish on `R`, covering lifted base/total derivations in a ring tower `k → R → S` as well as
relative derivations `Derivation R S S`).

A `k`-linear endomorphism `L` of `Ω[S⁄R]` satisfying `L (D R S s) = D R S (δ s)` exists **if and
only if** `∀ r : R, D R S (δ (algebraMap R S r)) = 0` (`Derivation.exists_apply_D_eq_iff`).
This condition holds automatically for relative derivations `δ : Derivation R S S`
(`Derivation.D_apply_algebraMap_eq_zero`), for compatible derivation pairs in
`Derivation.couple k R S` (`Derivation.Compatible.D_apply_algebraMap_eq_zero`), passes from `P` to
`Q` when `P - Q` is an `R`-derivation (`Derivation.D_algebraMap_eq_zero_of_sub_eq`), and is closed
under
addition, negation, subtraction, finite sums, `k`-scalar multiplication in a tower `k → R → S`,
`R`-scalar multiplication via `algebraMap R S`, Lie brackets
(`Derivation.D_commutator_algebraMap_eq_zero`), and `p`-th powers in exponential characteristic `p`
(`Derivation.D_pPow_algebraMap_eq_zero`).

Whenever the condition holds, `δ.kaehlerLieDeriv hδ : Module.End k Ω[S⁄R]` is constructed by
descending `single x c ↦ δ c • D R S x + c • D R S (δ x)` through
`TauCeti.KaehlerDifferential.liftOfKerTotal`, obeys the module Leibniz rule
`L (s • ω) = δ s • ω + s • L ω`, is uniquely characterized by these two properties, respects
linearity, commutators (`Derivation.kaehlerLieDeriv_commutator`), `p`-th powers in exponential
characteristic `p` (`Derivation.kaehlerLieDeriv_pPow`), and pullback along `R`-algebra
homomorphisms (`Derivation.mapSemilinear_kaehlerLieDeriv`).

A Lie–Rinehart algebra `L` over `(R, S)` acts on `S` by `R`-derivations, and hence on `Ω[S⁄R]` by
Lie derivatives. This is a representation of the Lie algebra `L`
(`TauCeti.LieRinehartAlgebra.kaehlerLieDeriv`); it is not `S`-linear in `L`.

## Main definitions

* `Derivation.kaehlerLieDeriv`: Lie derivative on `Ω[S⁄R]` along `δ : Derivation k S S` satisfying
  `∀ r : R, D R S (δ (algebraMap R S r)) = 0`.
* `TauCeti.LieRinehartAlgebra.kaehlerLieDeriv`: the representation of a Lie–Rinehart algebra on
  `Ω[S⁄R]`.

## Main results

* `Derivation.kaehlerLieDeriv_D`, `Derivation.kaehlerLieDeriv_smul`: action on exact differentials
  and `S`-scalar Leibniz rule.
* `Derivation.exists_apply_D_eq_iff`: exact criterion for a `k`-linear endomorphism `L` of
  `Ω[S⁄R]` to satisfy `L (D R S s) = D R S (δ s)`.
* `Derivation.kaehlerLieDeriv_unique`: uniqueness of `δ.kaehlerLieDeriv hδ`.
* `Derivation.kaehlerLieDeriv_mem_span_range_D`: `δ.kaehlerLieDeriv hδ` preserves the span of
  differentials `D R S (x j)` whenever each `D R S (δ (x j))` lies in it.
* `Derivation.kaehlerLieDeriv_congr`, `Derivation.kaehlerLieDeriv_zero`,
  `Derivation.kaehlerLieDeriv_add`, `Derivation.kaehlerLieDeriv_neg`,
  `Derivation.kaehlerLieDeriv_sub`, `Derivation.kaehlerLieDeriv_sum`,
  `Derivation.smul_kaehlerLieDeriv`: congruence and linearity in the derivation.
* `Derivation.kaehlerLieDeriv_smul_derivation_apply`: `L_{f δ} ω = f • L_δ ω + ω(δ) • df` for
  `f : S` and an `R`-derivation `δ`.
* `Derivation.kaehlerLieDeriv_commutator`: `(⁅δ₁, δ₂⁆).kaehlerLieDeriv` is the commutator of
  `δ₁.kaehlerLieDeriv` and `δ₂.kaehlerLieDeriv`.
* `Derivation.kaehlerLieDeriv_pPow`: in exponential characteristic `p`, the Lie derivative along
  `δ.pPow p` is the `p`-th power of the Lie derivative along `δ`.
* `Derivation.mapSemilinear_kaehlerLieDeriv`: naturality with `KaehlerDifferential.mapSemilinear`.

The evaluation criterion `Derivation.liftKaehlerDifferential_kaehlerLieDeriv_iff`
allows a covariant operator on arbitrary module coefficients.

## References

* N. Bourbaki, *Algebra*, Chapter III, §10.
* I. M. Anderson, *The Variational Bicomplex*, Chapter 1.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, (3.4.2.3).
-/

public section

namespace Derivation

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- Auxiliary `k`-linear map `(S →₀ S) →ₗ[k] Ω[S⁄R]` sending `single x c` to
`δ c • D R S x + c • D R S (δ x)`. -/
private noncomputable def preKaehlerLieDeriv (R : Type*) [CommRing R] [Algebra R S]
    (δ : Derivation k S S) : (S →₀ S) →ₗ[k] Ω[S⁄R] :=
  Finsupp.lsum k fun x : S ↦
    ((LinearMap.lsmul S Ω[S⁄R]).restrictScalars k).flip (KaehlerDifferential.D R S x) ∘ₗ
      δ.toLinearMap +
      ((LinearMap.lsmul S Ω[S⁄R]).restrictScalars k).flip (KaehlerDifferential.D R S (δ x))

private theorem preKaehlerLieDeriv_single (δ : Derivation k S S) (x c : S) :
    preKaehlerLieDeriv R δ (Finsupp.single x c) =
      δ c • KaehlerDifferential.D R S x + c • KaehlerDifferential.D R S (δ x) := by
  simp [preKaehlerLieDeriv]

private theorem preKaehlerLieDeriv_smul (δ : Derivation k S S) (s : S) (v : S →₀ S) :
    preKaehlerLieDeriv R δ (s • v) =
      s • preKaehlerLieDeriv R δ v +
        δ s • Finsupp.linearCombination S (KaehlerDifferential.D R S) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ =>
    simp only [smul_add, map_add, ih₁, ih₂]
    abel
  | single x c =>
    simp only [Finsupp.smul_single, smul_eq_mul, preKaehlerLieDeriv_single,
      Finsupp.linearCombination_single, δ.leibniz, add_smul, smul_add, smul_smul, mul_comm c (δ s)]
    abel

private theorem preKaehlerLieDeriv_eq_zero_of_mem_kerTotal (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {v : S →₀ S} (hv : v ∈ KaehlerDifferential.kerTotal R S) :
    preKaehlerLieDeriv R δ v = 0 :=
  TauCeti.KaehlerDifferential.map_eq_zero_of_mem_kerTotal (preKaehlerLieDeriv R δ)
    (fun _ _ ↦ by
      simp only [map_sub, map_add, preKaehlerLieDeriv_single, Derivation.map_one_eq_zero,
        zero_smul, zero_add, one_smul]
      abel)
    (fun _ _ ↦ by
      simp only [map_sub, map_add, preKaehlerLieDeriv_single, Derivation.map_one_eq_zero,
        zero_smul, zero_add, one_smul, δ.leibniz, smul_eq_mul, Derivation.leibniz]
      abel)
    (fun r ↦ by simp [preKaehlerLieDeriv_single, hδ r])
    (fun s v hker ih ↦ by simp [preKaehlerLieDeriv_smul, ih, hker])
    hv

/-- **Lie derivative on Kähler differentials**: for a `k`-derivation `δ : Derivation k S S` such
that `D R S (δ (algebraMap R S r)) = 0` for all `r : R`, `δ.kaehlerLieDeriv hδ` is the unique
`k`-linear endomorphism of `Ω[S⁄R]` sending `D R S s` to `D R S (δ s)` and obeying the `S`-module
Leibniz rule `L (s • ω) = δ s • ω + s • L ω`. -/
noncomputable def kaehlerLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    Module.End k Ω[S⁄R] :=
  TauCeti.KaehlerDifferential.liftOfKerTotal R (preKaehlerLieDeriv R δ)
    fun _ hv ↦ preKaehlerLieDeriv_eq_zero_of_mem_kerTotal δ hδ hv

/-- On exact Kähler differentials `D R S s`, `δ.kaehlerLieDeriv hδ` acts by `D R S (δ s)`. -/
@[simp]
theorem kaehlerLieDeriv_D (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (s : S) :
    δ.kaehlerLieDeriv hδ (KaehlerDifferential.D R S s) = KaehlerDifferential.D R S (δ s) := by
  simp [kaehlerLieDeriv, preKaehlerLieDeriv_single]

/-- **Leibniz rule for scalar multiplication on `Ω[S⁄R]`**:
`δ.kaehlerLieDeriv hδ (s • ω) = δ s • ω + s • δ.kaehlerLieDeriv hδ ω`. -/
@[simp]
theorem kaehlerLieDeriv_smul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (s : S) (ω : Ω[S⁄R]) :
    δ.kaehlerLieDeriv hδ (s • ω) = δ s • ω + s • δ.kaehlerLieDeriv hδ ω := by
  obtain ⟨v, rfl⟩ := KaehlerDifferential.linearCombination_surjective R S ω
  rw [← LinearMap.map_smul, kaehlerLieDeriv,
    TauCeti.KaehlerDifferential.liftOfKerTotal_linearCombination,
    TauCeti.KaehlerDifferential.liftOfKerTotal_linearCombination, preKaehlerLieDeriv_smul, add_comm]

/-- **Necessary and sufficient condition for lifting a `k`-derivation of `S` to `Ω[S⁄R]`**:
there exists a `k`-linear endomorphism `L` of `Ω[S⁄R]` satisfying `L (D R S s) = D R S (δ s)` for
all `s : S` if and only if `D R S (δ (algebraMap R S r)) = 0` for all `r : R`. -/
theorem exists_apply_D_eq_iff (δ : Derivation k S S) :
    (∃ L : Module.End k Ω[S⁄R],
      ∀ s : S, L (KaehlerDifferential.D R S s) = KaehlerDifferential.D R S (δ s)) ↔
      ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0 :=
  ⟨fun ⟨L, hL⟩ r ↦ by rw [← hL, Derivation.map_algebraMap, map_zero],
    fun hδ ↦ ⟨δ.kaehlerLieDeriv hδ, δ.kaehlerLieDeriv_D hδ⟩⟩

/-- Uniqueness of `δ.kaehlerLieDeriv hδ` from its action on `D R S s` and the `S`-module Leibniz
rule. -/
theorem kaehlerLieDeriv_unique (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {L : Module.End k Ω[S⁄R]}
    (hD : ∀ s : S, L (KaehlerDifferential.D R S s) = KaehlerDifferential.D R S (δ s))
    (hsmul : ∀ (s : S) (ω : Ω[S⁄R]), L (s • ω) = δ s • ω + s • L ω) :
    L = δ.kaehlerLieDeriv hδ := by
  refine LinearMap.ext fun ω ↦ ?_
  induction ω using KaehlerDifferential.inductionOn with
  | D s => rw [hD, kaehlerLieDeriv_D]
  | smul s ω ih => rw [hsmul, kaehlerLieDeriv_smul, ih]
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- `kaehlerLieDeriv` depends only on the derivation, not on the lift-condition proof. -/
theorem kaehlerLieDeriv_congr {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (h : δ₁ = δ₂) :
    δ₁.kaehlerLieDeriv h₁ = δ₂.kaehlerLieDeriv h₂ := by
  subst h
  rfl

/-- **The Lie derivative preserves spans of exact differentials** when it maps each generator
back into the span: if `D R S (δ (x j))` lies in the span of the `D R S (x j)` for every `j`, then
`δ.kaehlerLieDeriv hδ` maps that span into itself. -/
theorem kaehlerLieDeriv_mem_span_range_D {ι : Type*} (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) {x : ι → S}
    (hx : ∀ j, KaehlerDifferential.D R S (δ (x j)) ∈
      Submodule.span S (Set.range (KaehlerDifferential.D R S ∘ x)))
    {ω : Ω[S⁄R]} (hω : ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S ∘ x))) :
    δ.kaehlerLieDeriv hδ ω ∈ Submodule.span S (Set.range (KaehlerDifferential.D R S ∘ x)) := by
  induction hω using Submodule.span_induction with
  | mem ω hω =>
    obtain ⟨j, rfl⟩ := hω
    simpa using hx j
  | zero => simp
  | add ω₁ ω₂ _ _ h₁ h₂ => simpa using add_mem h₁ h₂
  | smul s ω hω h =>
    rw [kaehlerLieDeriv_smul]
    exact add_mem (Submodule.smul_mem _ _ hω) (Submodule.smul_mem _ _ h)

/-- Every `R`-linear derivation `δ : Derivation R S S` automatically satisfies the lift condition
`D R S (δ (algebraMap R S r)) = 0`. -/
theorem D_apply_algebraMap_eq_zero (δ : Derivation R S S) (r : R) :
    KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0 := by
  rw [Derivation.map_algebraMap, map_zero]

/-- If `δ₁, δ₂ : Derivation k S S` satisfy the lift condition for `Ω[S⁄R]`, so does `δ₁ + δ₂`. -/
theorem D_add_algebraMap_eq_zero {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S ((δ₁ + δ₂) (algebraMap R S r)) = 0 := by
  simp [h₁ r, h₂ r]

/-- If `δ : Derivation k S S` satisfies the lift condition for `Ω[S⁄R]`, so does `-δ`. -/
theorem D_neg_algebraMap_eq_zero {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S ((-δ) (algebraMap R S r)) = 0 := by
  simp [hδ r]

/-- If `δ₁, δ₂ : Derivation k S S` satisfy the lift condition for `Ω[S⁄R]`, so does `δ₁ - δ₂`. -/
theorem D_sub_algebraMap_eq_zero {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S ((δ₁ - δ₂) (algebraMap R S r)) = 0 := by
  simp [h₁ r, h₂ r]

/-- If `P : Derivation k S S` satisfies the lift condition for `Ω[S⁄R]` and `P - Q` agrees
pointwise with an `R`-derivation `ε`, then `Q` satisfies the lift condition too. -/
theorem D_algebraMap_eq_zero_of_sub_eq {P Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (r : R) :
    KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0 := by
  rw [← sub_sub_cancel (P _) (Q _), hε, ε.map_algebraMap, sub_zero]
  exact hP r

/-- If each `δ i : Derivation k S S` for `i ∈ t` satisfies the lift condition for `Ω[S⁄R]`, so
does `∑ i ∈ t, δ i`. -/
theorem D_sum_algebraMap_eq_zero {ι : Type*} (t : Finset ι) (δ : ι → Derivation k S S)
    (hδ : ∀ i ∈ t, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S ((∑ i ∈ t, δ i) (algebraMap R S r)) = 0 := by
  simp [Finset.sum_eq_zero fun i hi ↦ hδ i hi r]

/-- In a scalar tower `k → R → S`, if `δ : Derivation k S S` satisfies the lift condition for
`Ω[S⁄R]`, so does `c • δ` for any `c : k`. -/
theorem D_smul_algebraMap_eq_zero [Algebra k R] [IsScalarTower k R S] (c : k)
    {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S ((c • δ) (algebraMap R S r)) = 0 := by
  rw [_root_.smul_apply, ← IsScalarTower.algebraMap_smul R c, map_smul, hδ, smul_zero]

/-- Scaling a derivation satisfying the Kähler lift condition by an element of `R` preserves the
Kähler lift condition. -/
theorem D_algebraMap_smul_algebraMap_eq_zero (r : R) {δ : Derivation k S S}
    (hδ : ∀ x : R, KaehlerDifferential.D R S (δ (algebraMap R S x)) = 0) (x : R) :
    KaehlerDifferential.D R S ((algebraMap R S r • δ) (algebraMap R S x)) = 0 := by
  rw [_root_.smul_apply, smul_eq_mul, Derivation.leibniz, hδ x, Derivation.map_algebraMap,
    smul_zero, smul_zero, add_zero]

/-- If `δ₁, δ₂ : Derivation k S S` satisfy the lift condition for `Ω[S⁄R]`, so does their
commutator `⁅δ₁, δ₂⁆`. -/
theorem D_commutator_algebraMap_eq_zero {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S (⁅δ₁, δ₂⁆ (algebraMap R S r)) = 0 := by
  rw [Derivation.commutator_apply, map_sub, ← δ₁.kaehlerLieDeriv_D h₁ (δ₂ _),
    ← δ₂.kaehlerLieDeriv_D h₂ (δ₁ _), h₂ r, h₁ r, map_zero, map_zero, sub_self]

/-- Two derivations that agree on `R` and one of which sends `R` into the kernel of `d_{S/R}` have
the same iterates on `R`. -/
theorem iterate_apply_algebraMap_eq {P Q : Derivation k S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hPQ : ∀ r : R, P (algebraMap R S r) = Q (algebraMap R S r)) (n : ℕ) (r : R) :
    P^[n] (algebraMap R S r) = Q^[n] (algebraMap R S r) := by
  -- `P` preserves the kernel of `d_{S/R}`, and `P - Q` vanishes on it.
  have key (s : S) (hs : KaehlerDifferential.D R S s = 0) :
      KaehlerDifferential.D R S (P s) = 0 ∧ P s = Q s := by
    refine ⟨by rw [← P.kaehlerLieDeriv_D hP, hs, map_zero], ?_⟩
    rw [← sub_eq_zero, ← subRelative_apply P Q hPQ, ← liftKaehlerDifferential_comp_D, hs, map_zero]
  have hD (n : ℕ) : KaehlerDifferential.D R S (P^[n] (algebraMap R S r)) = 0 := by
    induction n with
    | zero => exact (KaehlerDifferential.D R S).map_algebraMap r
    | succ n ih => rw [Function.iterate_succ_apply']; exact (key _ ih).1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, (key _ (hD n)).2]

/-- Two derivations that agree on `R` and one of which sends `R` into the kernel of `d_{S/R}` have
`p`-th powers that agree on `R`. -/
theorem pPow_apply_algebraMap_eq (p : ℕ) [ExpChar S p] {P Q : Derivation k S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hPQ : ∀ r : R, P (algebraMap R S r) = Q (algebraMap R S r)) (r : R) :
    P.pPow p (algebraMap R S r) = Q.pPow p (algebraMap R S r) := by
  rw [pPow_apply, pPow_apply, iterate_apply_algebraMap_eq hP hPQ]

/-- In exponential characteristic `p`, if `δ : Derivation k S S` satisfies the lift condition for
`Ω[S⁄R]`, so does its `p`-th power `δ.pPow p`. -/
theorem D_pPow_algebraMap_eq_zero (p : ℕ) [ExpChar S p] {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (r : R) :
    KaehlerDifferential.D R S (δ.pPow p (algebraMap R S r)) = 0 := by
  suffices h : ∀ n : ℕ, KaehlerDifferential.D R S (δ^[n] (algebraMap R S r)) = 0 by
    simpa using h p
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ← δ.kaehlerLieDeriv_D hδ, ih, map_zero]

/-- `kaehlerLieDeriv` maps the zero derivation to zero. -/
@[simp]
theorem kaehlerLieDeriv_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).kaehlerLieDeriv h₀ = 0 :=
  ((0 : Derivation k S S).kaehlerLieDeriv_unique h₀ (fun _ ↦ by simp) (fun _ _ ↦ by simp)).symm

/-- `kaehlerLieDeriv` is additive in the derivation `δ`. -/
theorem kaehlerLieDeriv_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).kaehlerLieDeriv (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.kaehlerLieDeriv h₁ + δ₂.kaehlerLieDeriv h₂ := by
  refine ((δ₁ + δ₂).kaehlerLieDeriv_unique _ (fun s ↦ by simp) fun s ω ↦ ?_).symm
  simp only [LinearMap.add_apply, kaehlerLieDeriv_smul, _root_.add_apply, add_smul, smul_add]
  abel

/-- `kaehlerLieDeriv` respects negation of the derivation `δ`. -/
theorem kaehlerLieDeriv_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).kaehlerLieDeriv (D_neg_algebraMap_eq_zero hδ) = -δ.kaehlerLieDeriv hδ := by
  refine ((-δ).kaehlerLieDeriv_unique _ (fun s ↦ by simp) fun s ω ↦ ?_).symm
  simp only [LinearMap.neg_apply, kaehlerLieDeriv_smul, _root_.neg_apply, neg_smul, smul_neg,
    neg_add_rev]
  abel

/-- `kaehlerLieDeriv` respects subtraction of derivations. -/
theorem kaehlerLieDeriv_sub {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ - δ₂).kaehlerLieDeriv (D_sub_algebraMap_eq_zero h₁ h₂) =
      δ₁.kaehlerLieDeriv h₁ - δ₂.kaehlerLieDeriv h₂ := by
  rw [kaehlerLieDeriv_congr _ (D_add_algebraMap_eq_zero h₁ (D_neg_algebraMap_eq_zero h₂))
    (sub_eq_add_neg δ₁ δ₂), kaehlerLieDeriv_add h₁ (D_neg_algebraMap_eq_zero h₂),
    kaehlerLieDeriv_neg h₂, ← sub_eq_add_neg]

/-- `kaehlerLieDeriv` respects finite sums of derivations. -/
theorem kaehlerLieDeriv_sum {ι : Type*} (t : Finset ι) (δ : ι → Derivation k S S)
    (hδ : ∀ i ∈ t, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0) :
    (∑ i ∈ t, δ i).kaehlerLieDeriv (D_sum_algebraMap_eq_zero t δ hδ) =
      ∑ i ∈ t.attach, (δ i.val).kaehlerLieDeriv (hδ i.val i.property) := by
  refine ((∑ i ∈ t, δ i).kaehlerLieDeriv_unique _ (fun s ↦ ?_) fun s ω ↦ ?_).symm
  · simp [Finset.sum_attach t (fun i ↦ KaehlerDifferential.D R S (δ i s))]
  · simp [LinearMap.sum_apply, kaehlerLieDeriv_smul, Finset.sum_add_distrib, Finset.sum_smul,
      Finset.smul_sum, Finset.sum_attach t (fun i ↦ δ i s • ω)]

/-- In a scalar tower `k → R → S`, `kaehlerLieDeriv` is `k`-linear in the derivation `δ`. -/
theorem smul_kaehlerLieDeriv [Algebra k R] [IsScalarTower k R S] (c : k) {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (c • δ).kaehlerLieDeriv (D_smul_algebraMap_eq_zero c hδ) = c • δ.kaehlerLieDeriv hδ := by
  refine ((c • δ).kaehlerLieDeriv_unique _ (fun s ↦ ?_) fun s ω ↦ ?_).symm
  · rw [LinearMap.smul_apply, kaehlerLieDeriv_D, _root_.smul_apply,
      ← IsScalarTower.algebraMap_smul R c (δ s), map_smul, IsScalarTower.algebraMap_smul]
  · simp [smul_add, smul_comm c s]

/-- **The Lie derivative along a multiple of a derivation**: for an `R`-derivation `δ` of `S` and
`f : S`, `L_{f δ} ω = f • L_δ ω + ω(δ) • df`, where `ω(δ) = δ.liftKaehlerDifferential ω` is the
contraction of `ω` with `δ`. -/
theorem kaehlerLieDeriv_smul_derivation_apply (f : S) (δ : Derivation R S S) (ω : Ω[S⁄R]) :
    (f • δ).kaehlerLieDeriv (f • δ).D_apply_algebraMap_eq_zero ω =
      f • δ.kaehlerLieDeriv δ.D_apply_algebraMap_eq_zero ω +
        δ.liftKaehlerDifferential ω • KaehlerDifferential.D R S f := by
  induction ω using KaehlerDifferential.inductionOn with
  | D s => simp
  | smul s ω ih =>
    simp only [kaehlerLieDeriv_smul, ih, _root_.smul_apply, LinearMap.map_smul, smul_add, smul_smul,
      smul_eq_mul, mul_comm f s, add_assoc]
  | add _ _ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, smul_add, add_smul]
    abel

/-- On `Ω[S⁄R]`, the Lie derivative of `⁅δ₁, δ₂⁆` is the commutator of the degree-one Lie
derivatives. -/
theorem kaehlerLieDeriv_commutator {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (⁅δ₁, δ₂⁆).kaehlerLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂) =
      (δ₁.kaehlerLieDeriv h₁).comp (δ₂.kaehlerLieDeriv h₂) -
        (δ₂.kaehlerLieDeriv h₂).comp (δ₁.kaehlerLieDeriv h₁) := by
  refine (kaehlerLieDeriv_unique ⁅δ₁, δ₂⁆ _ (fun s ↦ ?_) (fun s ω ↦ ?_)).symm
  · simp [Derivation.commutator_apply]
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, kaehlerLieDeriv_smul, map_add,
      Derivation.commutator_apply, sub_smul, smul_sub]
    abel

/-- **The `p`-th power identity `(L_δ)^p = L_{δ^p}` on `Ω[S⁄R]`.** In exponential characteristic
`p`, the Lie derivative on `Ω[S⁄R]` along the `p`-th power `δ.pPow p` of `δ` is the `p`-th power of
the Lie derivative along `δ` (Katz, (3.4.2.3)). The module Leibniz rule for `L ^ p` is
`Derivation.pow_expChar_apply_smul_of_leibniz`. -/
theorem kaehlerLieDeriv_pPow (p : ℕ) [ExpChar S p] (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (δ.pPow p).kaehlerLieDeriv (D_pPow_algebraMap_eq_zero p hδ) = δ.kaehlerLieDeriv hδ ^ p := by
  refine (kaehlerLieDeriv_unique _ _ (fun s ↦ ?_) (fun s ω ↦ ?_)).symm
  · rw [pow_apply_eq_iterate, pPow_apply]
    exact (Function.Semiconj.iterate_right
      (fun s ↦ (δ.kaehlerLieDeriv_D hδ s).symm) p s).symm
  · rw [δ.pow_expChar_apply_smul_of_leibniz p
      (fun t ω ↦ (δ.kaehlerLieDeriv_smul hδ t ω).trans (add_comm _ _)), add_comm]

/-- **Naturality of `kaehlerLieDeriv` along an `R`-algebra homomorphism**: if `f : A →ₐ[R] B`
intertwines derivations `δA` and `δB`, then `KaehlerDifferential.mapSemilinear f` intertwines
their Kähler Lie derivatives. -/
theorem mapSemilinear_kaehlerLieDeriv {kA kB R A B : Type*}
    [CommRing kA] [CommRing kB] [CommRing R] [CommRing A] [CommRing B]
    [Algebra kA A] [Algebra kB B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) {δA : Derivation kA A A} {δB : Derivation kB B B}
    (hA : ∀ r : R, KaehlerDifferential.D R A (δA (algebraMap R A r)) = 0)
    (hB : ∀ r : R, KaehlerDifferential.D R B (δB (algebraMap R B r)) = 0)
    (hf : ∀ a : A, f (δA a) = δB (f a)) (ω : Ω[A⁄R]) :
    KaehlerDifferential.mapSemilinear f (δA.kaehlerLieDeriv hA ω) =
      δB.kaehlerLieDeriv hB (KaehlerDifferential.mapSemilinear f ω) := by
  induction ω using KaehlerDifferential.inductionOn with
  | D a => simp only [kaehlerLieDeriv_D, KaehlerDifferential.mapSemilinear_D, hf]
  | smul a ω ih =>
    simp only [kaehlerLieDeriv_smul, map_add, KaehlerDifferential.mapSemilinear_smul, hf, ih]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

/-- Any compatible derivation couple `c : Derivation.couple k R S` satisfies the lift condition for
`Ω[S⁄R]` because `c.1.1` preserves the image of `algebraMap R S`. -/
theorem Compatible.D_apply_algebraMap_eq_zero [Algebra k R] [IsScalarTower k R S]
    (c : Derivation.couple k R S) (r : R) :
    KaehlerDifferential.D R S (c.val.1 (algebraMap R S r)) = 0 := by
  have hc : c.val.1 (algebraMap R S r) = algebraMap R S (c.val.2 r) := Compatible.apply c r
  rw [hc, Derivation.map_algebraMap]

/-- The covariant commutator with evaluation on a module-valued vector field
is evaluation on a second field exactly when this holds on functions. -/
theorem liftKaehlerDifferential_kaehlerLieDeriv_iff {N : Type*} [AddCommGroup N] [Module S N]
    [Module R N] [IsScalarTower R S N] (P : Derivation k S S)
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (c : N →+ N) (hc : ∀ s n, c (s • n) = P s • n + s • c n)
    (ε η : Derivation R S N) :
    (∀ ω, c (ε.liftKaehlerDifferential ω) =
      ε.liftKaehlerDifferential (P.kaehlerLieDeriv hP ω) + η.liftKaehlerDifferential ω) ↔
      ∀ s, c (ε s) = ε (P s) + η s := by
  refine ⟨fun h s ↦ ?_, fun h ω ↦ ?_⟩
  · simpa only [kaehlerLieDeriv_D, liftKaehlerDifferential_comp_D] using
      h (KaehlerDifferential.D R S s)
  · induction ω using KaehlerDifferential.inductionOn with
    | D s => rw [kaehlerLieDeriv_D, liftKaehlerDifferential_comp_D,
        liftKaehlerDifferential_comp_D, liftKaehlerDifferential_comp_D, h]
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      exact add_add_add_comm _ _ _ _
    | smul s x hx =>
      simp only [kaehlerLieDeriv_smul, _root_.map_smul, hc, hx, smul_add, map_add, add_assoc]

/-- The contraction of a Lie derivative: `ι_E (L_D ω) = D (ι_E ω) - ι_[D, E] ω`. -/
theorem liftKaehlerDifferential_kaehlerLieDeriv (D E : Derivation R S S) (ω : Ω[S⁄R]) :
    E.liftKaehlerDifferential (D.kaehlerLieDeriv D.D_apply_algebraMap_eq_zero ω) =
      D (E.liftKaehlerDifferential ω) - ⁅D, E⁆.liftKaehlerDifferential ω :=
  eq_sub_of_add_eq <| Eq.symm <|
    (D.liftKaehlerDifferential_kaehlerLieDeriv_iff D.D_apply_algebraMap_eq_zero (D : S →+ S)
      (fun s n ↦ by simp [add_comm, mul_comm]) E ⁅D, E⁆).mpr
        (fun s ↦ by simp [commutator_apply]) ω

end Derivation

namespace TauCeti.LieRinehartAlgebra

open _root_.LieRinehartAlgebra (anchor)

variable (R S L : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L] [Module S L]
  [LieRingModule L S] [LieRinehartRing S L] [LieAlgebra R L] [LieRinehartAlgebra R S L]

-- the commutator bracket on `Module.End R Ω[S⁄R]`
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Lie derivatives of a Lie–Rinehart algebra on differentials**: `L` acts on `Ω[S⁄R]` by the
Lie derivatives along its anchor, so that `x` sends `ds` to `d⁅x, s⁆`. -/
noncomputable def kaehlerLieDeriv : L →ₗ⁅R⁆ Module.End R Ω[S⁄R] where
  toFun x := (anchor R S L x).kaehlerLieDeriv (anchor R S L x).D_apply_algebraMap_eq_zero
  map_add' x y := by
    simp only [map_add]
    exact Derivation.kaehlerLieDeriv_add _ _
  map_smul' r x := by
    simp only [map_smul]
    exact Derivation.smul_kaehlerLieDeriv r _
  map_lie' {x y} := by
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp]
    exact Derivation.kaehlerLieDeriv_commutator _ _

variable {R S L}

/-- The action on differentials is the Lie derivative along the anchor. -/
theorem kaehlerLieDeriv_apply (x : L) :
    kaehlerLieDeriv R S L x =
      (anchor R S L x).kaehlerLieDeriv (anchor R S L x).D_apply_algebraMap_eq_zero := (rfl)

/-- The action on exact differentials. -/
@[simp]
theorem kaehlerLieDeriv_D (x : L) (s : S) :
    kaehlerLieDeriv R S L x (KaehlerDifferential.D R S s) = KaehlerDifferential.D R S ⁅x, s⁆ := by
  simp [kaehlerLieDeriv_apply]

/-- The Leibniz rule for the action on differentials. -/
@[simp]
theorem kaehlerLieDeriv_smul (x : L) (s : S) (ω : Ω[S⁄R]) :
    kaehlerLieDeriv R S L x (s • ω) = ⁅x, s⁆ • ω + s • kaehlerLieDeriv R S L x ω := by
  simp [kaehlerLieDeriv_apply]

/-- The action on differentials of a multiple of an element: it differs from the multiple of the
action by the contraction with the anchor. -/
theorem kaehlerLieDeriv_smul_left (s : S) (x : L) (ω : Ω[S⁄R]) :
    kaehlerLieDeriv R S L (s • x) ω = s • kaehlerLieDeriv R S L x ω +
      (anchor R S L x).liftKaehlerDifferential ω • KaehlerDifferential.D R S s := by
  rw [kaehlerLieDeriv_apply, Derivation.kaehlerLieDeriv_congr _
    (s • anchor R S L x).D_apply_algebraMap_eq_zero ((anchor R S L).map_smul_apply s x),
    Derivation.kaehlerLieDeriv_smul_derivation_apply, kaehlerLieDeriv_apply]

end TauCeti.LieRinehartAlgebra
