/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Multiplicative functions along a composition series

Let `A` be a ring, `a : A`, `ℓ : ℕ`, and let `φ` assign to every
`A`-module a value in a commutative monoid `β`, multiplicative in the short exact
sequences whose middle term is finite, killed by `ℓ`, and on which
`a` fixes no nonzero vector. The motivating special case is the group algebra:
for a group `Δ`, a ring `R` and `z : Δ`, take `A := R[Δ]` (the monoid algebra
`MonoidAlgebra R Δ`) and `a := MonoidAlgebra.of R Δ z`; the predicate below is
then exactly the multiplicativity hypothesis of
`TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman`, there with `β = ℚ≥0`,
whose `h_mul` hypothesis is this predicate at that instantiation, passed
directly with no transport step. Together with the
normalization `φ 0 = 1`, for such a module `M`, `φ` is the product of its values
on the composition factors:
`φ M = ∏ i, φ (S i) ^ [M : S i]`, the product over any family `S` of pairwise
nonisomorphic modules that exhausts the simple modules of the class; the members of `S`
that occur as composition factors inherit the class properties along the exhaustiveness
isomorphism, so neither simplicity nor the class properties of the family itself are
hypotheses.

## Main results

* `TauCeti.eq_of_linearEquiv_of_multiplicative`: a multiplicative `φ` takes
  the same value on isomorphic modules, when the target lies in the class; no
  normalization `φ 0 = 1` is needed.
* `TauCeti.eq_prod_pow_jordanHolderMultiplicity_of_multiplicative`: the product formula
  `φ M = ∏ i, φ (S i) ^ [M : S i]` along a composition series.
* `TauCeti.prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact`: multiplicativity of
  `M ↦ ∏ i, c i ^ [M : S i]` in short exact sequences of modules of finite length.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject

universe u v w w'

/-! ### Multiplicative functions along a composition series -/

section Multiplicative

variable {A : Type u} [Ring A] {a : A} {ℓ : ℕ}
variable {β : Type*} [CommMonoid β] {φ : ModuleCat.{v} A → β}

/-- The multiplicativity hypothesis on `φ`, in the form in which it is consumed here: `φ`
is multiplicative in the short exact sequences of `A`-modules whose middle term is
finite, killed by `ℓ`, and on which `a` fixes no nonzero vector.
The values lie in a commutative monoid `β`; the case of interest downstream is
`β = ℚ≥0`. -/
abbrev MultiplicativeInClass (a : A) (ℓ : ℕ) {β : Type*} [CommMonoid β]
    (φ : ModuleCat.{v} A → β) : Prop :=
  ∀ S : ShortComplex (ModuleCat.{v} A), S.ShortExact → Finite S.X₂ →
    (∀ m : S.X₂, ℓ • m = 0) →
    (∀ m : S.X₂, a • m = m → m = 0) →
    φ S.X₂ = φ S.X₁ * φ S.X₃

/-- **A multiplicative function is invariant under isomorphism**, at modules of the class:
if `φ` is multiplicative in short exact sequences with middle term in the class, then
isomorphic modules `X ≃ₗ[A] Y` with `Y` in the class have the same value. No
normalization `φ 0 = 1` is assumed: `X` inherits the class conditions of `Y` along `e`,
so `h_mul` applied to `0 → 0 → X → X → 0` gives `φ X = φ 0 * φ X`, and combined with
`φ Y = φ X * φ 0` from the short exact sequence `0 → X → Y → 0 → 0`, whose first map is
the isomorphism, the conclusion follows. -/
theorem eq_of_linearEquiv_of_multiplicative (h_mul : MultiplicativeInClass a ℓ φ)
    {X Y : Type v} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (e : X ≃ₗ[A] Y) (hfinY : Finite Y) (hℓY : ∀ m : Y, ℓ • m = 0)
    (hzY : ∀ m : Y, a • m = m → m = 0) :
    φ (ModuleCat.of A X) = φ (ModuleCat.of A Y) := by
  let S : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk e.toModuleIso.hom
      (0 : ModuleCat.of A Y ⟶ 0) (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero (S := S) inferInstance (isZero_zero _)).shortExact
  have hfinX : Finite X := Finite.of_equiv Y e.symm.toEquiv
  have hℓX : ∀ m : X, ℓ • m = 0 := fun m ↦
    e.injective (by rw [map_nsmul, hℓY, map_zero])
  have hzX : ∀ m : X, a • m = m → m = 0 := fun m hm ↦ by
    have h1 : a • e m = e m := by
      rw [← map_smul, hm]
    have h2 := hzY _ h1
    exact e.injective (show e m = e 0 by rw [h2, map_zero])
  let W : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk (0 : (0 : ModuleCat.{v} A) ⟶ ModuleCat.of A X)
      (𝟙 (ModuleCat.of A X)) (by simp)
  have hA : W.ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso (S := W) (isZero_zero _) inferInstance).shortExact
  have hAX : φ (ModuleCat.of A X) = φ 0 * φ (ModuleCat.of A X) :=
    h_mul W hA hfinX hℓX hzX
  have h : φ (ModuleCat.of A Y) = φ (ModuleCat.of A X) * φ 0 :=
    h_mul S hS hfinY hℓY hzY
  have hX0 : φ (ModuleCat.of A X) * φ 0 = φ (ModuleCat.of A X) := by
    rw [mul_comm]
    exact hAX.symm
  exact hX0.symm.trans h.symm

/-- **A multiplicative function is `1` on the zero module of the class**: a module with a
single element, finite, killed by `ℓ` and fixing no nonzero vector under
`a`, has value `1`, provided `φ 0 = 1` — the short exact sequence
`0 → 0 → M → 0 → 0` is exact because every element of `M` is `0`. No class hypotheses are
needed: a one-element module is finite, is killed by every `ℓ`, and the fixed-point
condition is vacuous. -/
theorem eq_one_of_subsingleton_of_multiplicative (h_mul : MultiplicativeInClass a ℓ φ)
    (hφ0 : φ 0 = 1) {M : Type v} [AddCommGroup M] [Module A M] [Subsingleton M] :
    φ (ModuleCat.of A M) = 1 := by
  let S : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk (0 : (0 : ModuleCat.{v} A) ⟶ ModuleCat.of A M)
      (0 : ModuleCat.of A M ⟶ 0) (by simp)
  have hiso : IsIso S.f :=
    isIso_of_source_target_iso_zero _ (Iso.refl _)
      ((ModuleCat.isZero_of_subsingleton _).iso (isZero_zero _))
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ hiso (isZero_zero _)).shortExact
  have h : φ (ModuleCat.of A M) = φ 0 * φ 0 :=
    h_mul S hS inferInstance (fun m ↦ by simp [Subsingleton.elim m 0])
      (fun m _ ↦ Subsingleton.elim m 0)
  rw [hφ0, one_mul] at h
  exact h

end Multiplicative

section Step

variable {A : Type u} [Ring A] {a : A} {ℓ : ℕ}
variable {β : Type*} [CommMonoid β] {φ : ModuleCat.{v} A → β}
variable {I : Type w} [Fintype I] (S : I → Type v)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]

/-- The induction step for `TauCeti.eq_prod_pow_jordanHolderMultiplicity_of_multiplicative`:
if the product formula holds for a submodule `N` of `M` with simple quotient, and the
modules `S i` of the class exhaust the simple modules of the class, then it holds
for `M`. The short exact sequence `0 → N → M → M ⧸ N → 0` has both ends in the class, by
`ShortComplex.ShortExact.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self`. -/
private theorem eq_prod_pow_jordanHolderMultiplicity_of_step (h_mul : MultiplicativeInClass a ℓ φ)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[A] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module A T], IsSimpleModule A T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, a • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[A] S i))
    {M : Type v} [AddCommGroup M] [Module A M] [Finite M] (N : Submodule A M)
    [IsSimpleModule A (M ⧸ N)] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, a • m = m → m = 0)
    (ih : (∀ m : N, ℓ • m = 0) →
      (∀ m : N, a • m = m → m = 0) →
      φ (ModuleCat.of A N) =
        ∏ i, φ (ModuleCat.of A (S i)) ^ jordanHolderMultiplicity A N (S i)) :
    φ (ModuleCat.of A M) =
      ∏ i, φ (ModuleCat.of A (S i)) ^ jordanHolderMultiplicity A M (S i) := by
  classical
  have hT : N.quotientShortComplex.ShortExact := N.shortExact_quotientShortComplex
  have : Finite N.quotientShortComplex.X₂ := inferInstance
  have hclass := hT.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self
    (a := a) hℓM hzM
  obtain ⟨⟨_hfinN, hℓN, hzN⟩, ⟨hfinQ, hℓQ, hzQ⟩⟩ := hclass
  have ih' := ih hℓN hzN
  have hφ : φ (ModuleCat.of A M) =
      φ (ModuleCat.of A N) * φ (ModuleCat.of A (M ⧸ N)) :=
    h_mul N.quotientShortComplex hT inferInstance hℓM hzM
  obtain ⟨i₀, ⟨e⟩⟩ := hexhaustive (M ⧸ N) inferInstance hfinQ hℓQ hzQ
  have hφQ : φ (ModuleCat.of A (M ⧸ N)) = φ (ModuleCat.of A (S i₀)) :=
    (eq_of_linearEquiv_of_multiplicative h_mul e.symm hfinQ hℓQ hzQ).symm
  have hprodQ : (∏ i, φ (ModuleCat.of A (S i)) ^
      jordanHolderMultiplicity A (M ⧸ N) (S i)) = φ (ModuleCat.of A (S i₀)) :=
    prod_pow_jordanHolderMultiplicity_eq_of_isSimpleModule_of_linearEquiv
      (fun i ↦ φ (ModuleCat.of A (S i))) S hnoniso e
  calc φ (ModuleCat.of A M) = φ (ModuleCat.of A N) * φ (ModuleCat.of A (M ⧸ N)) := hφ
    _ = (∏ i, φ (ModuleCat.of A (S i)) ^ jordanHolderMultiplicity A N (S i)) *
        φ (ModuleCat.of A (S i₀)) := by rw [ih', hφQ]
    _ = ∏ i, φ (ModuleCat.of A (S i)) ^ jordanHolderMultiplicity A M (S i) := by
        rw [← hprodQ, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_add]
        exact congrArg _ (jordanHolderMultiplicity_eq_submodule_add_quotient N).symm

end Step

section ProdPow

variable {A : Type u} [Ring A]

/-- **Multiplicativity of a product of powers of multiplicities.** For constants `c i` in a
commutative monoid, the function `M ↦ ∏ i, c i ^ [M : S i]` is multiplicative in short
exact sequences of `A`-modules of finite length, over a general ring `A`: its value on the
middle term is the product of its values on the two ends. This is the `ModuleCat` form of
the type-level additivity `TauCeti.jordanHolderMultiplicity_eq_add_of_exact`; the
Noetherian and Artinian hypotheses on the three terms are exactly the finite-length
hypotheses that additivity rests on. -/
theorem prod_pow_jordanHolderMultiplicity_eq_mul_of_shortExact {β : Type w} [CommMonoid β]
    {I : Type w'} [Fintype I] (c : I → β) (S' : I → Type v)
    [∀ i, AddCommGroup (S' i)] [∀ i, Module A (S' i)]
    {T : ShortComplex (ModuleCat.{v} A)} (hT : T.ShortExact)
    [IsNoetherian A T.X₁] [IsArtinian A T.X₁]
    [IsNoetherian A T.X₂] [IsArtinian A T.X₂]
    [IsNoetherian A T.X₃] [IsArtinian A T.X₃] :
    (∏ i, c i ^ jordanHolderMultiplicity A T.X₂ (S' i)) =
      (∏ i, c i ^ jordanHolderMultiplicity A T.X₁ (S' i)) *
        ∏ i, c i ^ jordanHolderMultiplicity A T.X₃ (S' i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add, jordanHolderMultiplicity_eq_add_of_exact (S := S' i) T.f.hom T.g.hom
    hT.moduleCat_injective_f hT.moduleCat_surjective_g
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hT.exact)]

end ProdPow

section Main

variable {A : Type u} [Ring A] {a : A} {ℓ : ℕ}
variable {β : Type*} [CommMonoid β] {φ : ModuleCat.{v} A → β}
variable {I : Type w} [Fintype I] (S : I → Type v)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module A (S i)]

private theorem eq_prod_pow_jordanHolderMultiplicity_aux (h_mul : MultiplicativeInClass a ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[A] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module A T], IsSimpleModule A T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, a • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[A] S i)) :
    ∀ (M : Type v) [AddCommGroup M] [Module A M], IsFiniteLength A M →
      ∀ (_hfin : Finite M) (_hℓ : ∀ m : M, ℓ • m = 0)
        (_hz : ∀ m : M, a • m = m → m = 0),
        φ (ModuleCat.of A M) =
          ∏ i, φ (ModuleCat.of A (S i)) ^ jordanHolderMultiplicity A M (S i) := by
  intro M _ _ h
  induction h with
  | of_subsingleton =>
      intro _hfin _hℓ _hz
      rw [eq_one_of_subsingleton_of_multiplicative h_mul hφ0]
      simp [jordanHolderMultiplicity_eq_zero_of_subsingleton]
  | @of_simple_quotient M _ _ N _ _ ih =>
      intro hfin hℓ hz
      exact eq_prod_pow_jordanHolderMultiplicity_of_step S h_mul hnoniso
        hexhaustive N hℓ hz (fun hℓN hzN ↦ ih inferInstance hℓN hzN)

/-- **The product formula for a multiplicative function along a composition series.** Let
`φ` assign to every `A`-module a value in a commutative monoid `β` (the case of
interest downstream is `β = ℚ≥0`), multiplicative in the
short exact sequences whose middle term is finite, killed by `ℓ`, and on which
`a` fixes no nonzero vector, and with `φ 0 = 1`. Let `S` be a family
of pairwise nonisomorphic `A`-modules exhausting the simple modules with those three
properties: every simple module that is finite, killed by `ℓ` and on which
`a` fixes no nonzero vector is isomorphic to some `S i` (which then
inherits the three properties along the isomorphism, so no hypotheses on the family
itself are needed). Then every finite `A`-module `M` killed by `ℓ` and on which
`a` fixes no nonzero vector satisfies
`φ M = ∏ i, φ (S i) ^ [M : S i]`: the value of `φ` on `M` is the product of its values on
the composition factors of `M`, each repeated with its Jordan–Hölder multiplicity. -/
theorem eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (h_mul : MultiplicativeInClass a ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[A] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module A T], IsSimpleModule A T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, a • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[A] S i))
    (M : ModuleCat.{v} A) [Finite M] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, a • m = m → m = 0) :
    φ M = ∏ i, φ (ModuleCat.of A (S i)) ^ jordanHolderMultiplicity A M (S i) :=
  eq_prod_pow_jordanHolderMultiplicity_aux S h_mul hφ0 hnoniso hexhaustive
    M (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    inferInstance hℓM hzM

end Main


end TauCeti
