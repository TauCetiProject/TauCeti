/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Multiplicative functions along a composition series

Let `Δ` be a group, `z : Δ`, `ℓ : ℕ` and `R` a ring, and let `φ` assign to every
`R[Δ]`-module a value in a commutative monoid `β`, multiplicative in the short exact
sequences whose middle term is finite, killed by `ℓ`, and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector — the multiplicativity hypothesis of
`TauCeti.eq_one_of_multiplicative_of_eq_one_of_higman`, there with `β = ℚ≥0`. Together with the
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
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped MonoidAlgebra

universe u v w

/-! ### Multiplicative functions along a composition series -/

section Multiplicative

variable {R : Type u} [Ring R] {Δ : Type} [Group Δ] {z : Δ} {ℓ : ℕ}
variable {β : Type*} [CommMonoid β] {φ : ModuleCat.{v} R[Δ] → β}

/-- The multiplicativity hypothesis on `φ`, in the form in which it is consumed here: `φ`
is multiplicative in the short exact sequences of `R[Δ]`-modules whose middle term is
finite, killed by `ℓ`, and on which `MonoidAlgebra.of R Δ z` fixes no nonzero vector.
The values lie in a commutative monoid `β`; the case of interest downstream is
`β = ℚ≥0`. -/
abbrev MultiplicativeInClass (z : Δ) (ℓ : ℕ) {β : Type*} [CommMonoid β]
    (φ : ModuleCat.{v} R[Δ] → β) : Prop :=
  ∀ S : ShortComplex (ModuleCat.{v} R[Δ]), S.ShortExact → Finite S.X₂ →
    (∀ m : S.X₂, ℓ • m = 0) →
    (∀ m : S.X₂, MonoidAlgebra.of R Δ z • m = m → m = 0) →
    φ S.X₂ = φ S.X₁ * φ S.X₃

/-- **A multiplicative function is invariant under isomorphism**, at modules of the class:
if `φ` is multiplicative in short exact sequences with middle term in the class, then
isomorphic modules `X ≃ₗ[R[Δ]] Y` with `Y` in the class have the same value. No
normalization `φ 0 = 1` is assumed: `X` inherits the class conditions of `Y` along `e`,
so `h_mul` applied to `0 → 0 → X → X → 0` gives `φ X = φ 0 * φ X`, and combined with
`φ Y = φ X * φ 0` from the short exact sequence `0 → X → Y → 0 → 0`, whose first map is
the isomorphism, the conclusion follows. -/
theorem eq_of_linearEquiv_of_multiplicative (h_mul : MultiplicativeInClass z ℓ φ)
    {X Y : Type v} [AddCommGroup X] [Module R[Δ] X] [AddCommGroup Y] [Module R[Δ] Y]
    (e : X ≃ₗ[R[Δ]] Y) (hfinY : Finite Y) (hℓY : ∀ m : Y, ℓ • m = 0)
    (hzY : ∀ m : Y, MonoidAlgebra.of R Δ z • m = m → m = 0) :
    φ (ModuleCat.of R[Δ] X) = φ (ModuleCat.of R[Δ] Y) := by
  let S : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk e.toModuleIso.hom
      (0 : ModuleCat.of R[Δ] Y ⟶ 0) (by simp)
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero (S := S) inferInstance (isZero_zero _)).shortExact
  have hfinX : Finite X := Finite.of_equiv Y e.symm.toEquiv
  have hℓX : ∀ m : X, ℓ • m = 0 := fun m ↦
    e.injective (by rw [map_nsmul, hℓY, map_zero])
  have hzX : ∀ m : X, MonoidAlgebra.of R Δ z • m = m → m = 0 := fun m hm ↦ by
    have h1 : MonoidAlgebra.of R Δ z • e m = e m := by
      rw [← map_smul, hm]
    have h2 := hzY _ h1
    exact e.injective (show e m = e 0 by rw [h2, map_zero])
  let A : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk (0 : (0 : ModuleCat.{v} R[Δ]) ⟶ ModuleCat.of R[Δ] X)
      (𝟙 (ModuleCat.of R[Δ] X)) (by simp)
  have hA : A.ShortExact :=
    (ShortComplex.Splitting.ofIsZeroOfIsIso (S := A) (isZero_zero _) inferInstance).shortExact
  have hAX : φ (ModuleCat.of R[Δ] X) = φ 0 * φ (ModuleCat.of R[Δ] X) :=
    h_mul A hA hfinX hℓX hzX
  have h : φ (ModuleCat.of R[Δ] Y) = φ (ModuleCat.of R[Δ] X) * φ 0 :=
    h_mul S hS hfinY hℓY hzY
  have hX0 : φ (ModuleCat.of R[Δ] X) * φ 0 = φ (ModuleCat.of R[Δ] X) := by
    rw [mul_comm]
    exact hAX.symm
  exact hX0.symm.trans h.symm

/-- **A multiplicative function is `1` on the zero module of the class**: a module with a
single element, finite, killed by `ℓ` and fixing no nonzero vector under
`MonoidAlgebra.of R Δ z`, has value `1`, provided `φ 0 = 1` — the short exact sequence
`0 → 0 → M → 0 → 0` is exact because every element of `M` is `0`. No class hypotheses are
needed: a one-element module is finite, is killed by every `ℓ`, and the fixed-point
condition is vacuous. -/
theorem eq_one_of_subsingleton_of_multiplicative (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1) {M : Type v} [AddCommGroup M] [Module R[Δ] M] [Subsingleton M] :
    φ (ModuleCat.of R[Δ] M) = 1 := by
  let S : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk (0 : (0 : ModuleCat.{v} R[Δ]) ⟶ ModuleCat.of R[Δ] M)
      (0 : ModuleCat.of R[Δ] M ⟶ 0) (by simp)
  have hiso : IsIso S.f :=
    isIso_of_source_target_iso_zero _ (Iso.refl _)
      ((ModuleCat.isZero_of_subsingleton _).iso (isZero_zero _))
  have hS : S.ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ hiso (isZero_zero _)).shortExact
  have h : φ (ModuleCat.of R[Δ] M) = φ 0 * φ 0 :=
    h_mul S hS inferInstance (fun m ↦ by simp [Subsingleton.elim m 0])
      (fun m _ ↦ Subsingleton.elim m 0)
  rw [hφ0, one_mul] at h
  exact h

end Multiplicative

section Step

variable {R : Type u} [Ring R] {Δ : Type} [Group Δ] {z : Δ} {ℓ : ℕ}
variable {β : Type*} [CommMonoid β] {φ : ModuleCat.{v} R[Δ] → β}
variable {I : Type w} [Fintype I] (S : I → Type v)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module R[Δ] (S i)]

/-- The product of the values `φ (S i)` raised to the multiplicities of a simple module
`M ⧸ N` is the single value at the family member isomorphic to it: the multiplicity of
`S i` in `M ⧸ N` is `1` at that member and `0` at every other, the family being pairwise
nonisomorphic. -/
private theorem prod_pow_jordanHolderMultiplicity_quotient
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    {M : Type v} [AddCommGroup M] [Module R[Δ] M] (N : Submodule R[Δ] M)
    [IsSimpleModule R[Δ] (M ⧸ N)] {i₀ : I} (e : (M ⧸ N) ≃ₗ[R[Δ]] S i₀) :
    (∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] (M ⧸ N) (S i)) =
      φ (ModuleCat.of R[Δ] (S i₀)) := by
  classical
  have hmultQ : ∀ i, jordanHolderMultiplicity R[Δ] (M ⧸ N) (S i) = if i = i₀ then 1 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      exact jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv _ e
    · refine jordanHolderMultiplicity_eq_zero_of_isEmpty_linearEquiv_of_isSimpleModule _
        ⟨fun e' ↦ ?_⟩
      exact (hnoniso (fun h ↦ hi h.symm)).elim (e.symm.trans e')
  rw [Finset.prod_eq_single i₀]
  · simp only [hmultQ i₀, ite_true, pow_one]
  · intro i _ hi
    simp only [hmultQ i, hi, ite_false, pow_zero]
  · simp

/-- The induction step for `TauCeti.eq_prod_pow_jordanHolderMultiplicity_of_multiplicative`:
if the product formula holds for a submodule `N` of `M` with simple quotient, and the
modules `S i` of the class exhaust the simple modules of the class, then it holds
for `M`. The short exact sequence `0 → N → M → M ⧸ N → 0` has both ends in the class, by
`ShortComplex.ShortExact.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self`. -/
private theorem eq_prod_pow_jordanHolderMultiplicity_of_step (h_mul : MultiplicativeInClass z ℓ φ)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module R[Δ] T], IsSimpleModule R[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[R[Δ]] S i))
    {M : Type v} [AddCommGroup M] [Module R[Δ] M] [Finite M] (N : Submodule R[Δ] M)
    [IsSimpleModule R[Δ] (M ⧸ N)] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0)
    (ih : (∀ m : N, ℓ • m = 0) →
      (∀ m : N, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      φ (ModuleCat.of R[Δ] N) =
        ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] N (S i)) :
    φ (ModuleCat.of R[Δ] M) =
      ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) := by
  classical
  let T : ShortComplex (ModuleCat.{v} R[Δ]) :=
    ShortComplex.mk (ModuleCat.ofHom N.subtype) (ModuleCat.ofHom N.mkQ) (by
      ext x
      simp)
  have hexact : Function.Exact N.subtype N.mkQ :=
    (LinearMap.exact_iff).mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
  have hT : T.ShortExact :=
    ModuleCat.shortComplex_shortExact _ hexact
      (Submodule.injective_subtype N) (Submodule.mkQ_surjective N)
  have : Finite T.X₂ := inferInstance
  have hclass := hT.moduleCat_finite_and_nsmul_eq_zero_and_eq_zero_of_smul_eq_self
    (a := MonoidAlgebra.of R Δ z) hℓM hzM
  obtain ⟨⟨_hfinN, hℓN, hzN⟩, ⟨hfinQ, hℓQ, hzQ⟩⟩ := hclass
  have ih' := ih hℓN hzN
  have hφ : φ (ModuleCat.of R[Δ] M) =
      φ (ModuleCat.of R[Δ] N) * φ (ModuleCat.of R[Δ] (M ⧸ N)) :=
    h_mul T hT inferInstance hℓM hzM
  obtain ⟨i₀, ⟨e⟩⟩ := hexhaustive (M ⧸ N) inferInstance hfinQ hℓQ hzQ
  have hfinSi : Finite (S i₀) := Finite.of_equiv _ e.toEquiv
  have hℓSi : ∀ m : S i₀, ℓ • m = 0 := fun m ↦ by
    obtain ⟨q, rfl⟩ := e.surjective m
    rw [← map_nsmul, hℓQ, map_zero]
  have hzSi : ∀ m : S i₀, MonoidAlgebra.of R Δ z • m = m → m = 0 := fun m hm ↦ by
    obtain ⟨q, rfl⟩ := e.surjective m
    have hq : MonoidAlgebra.of R Δ z • q = q := by
      apply e.injective
      rw [map_smul]
      exact hm
    simp [hzQ q hq]
  have hφQ : φ (ModuleCat.of R[Δ] (M ⧸ N)) = φ (ModuleCat.of R[Δ] (S i₀)) :=
    eq_of_linearEquiv_of_multiplicative h_mul e hfinSi hℓSi hzSi
  have hprodQ : (∏ i, φ (ModuleCat.of R[Δ] (S i)) ^
      jordanHolderMultiplicity R[Δ] (M ⧸ N) (S i)) = φ (ModuleCat.of R[Δ] (S i₀)) :=
    prod_pow_jordanHolderMultiplicity_quotient S hnoniso N e
  calc φ (ModuleCat.of R[Δ] M) = φ (ModuleCat.of R[Δ] N) * φ (ModuleCat.of R[Δ] (M ⧸ N)) := hφ
    _ = (∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] N (S i)) *
        φ (ModuleCat.of R[Δ] (S i₀)) := by rw [ih', hφQ]
    _ = ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) := by
        rw [← hprodQ, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← pow_add]
        exact congrArg _ (jordanHolderMultiplicity_eq_submodule_add_quotient N).symm

end Step

section Main

variable {R : Type u} [Ring R] {Δ : Type} [Group Δ] {z : Δ} {ℓ : ℕ}
variable {β : Type*} [CommMonoid β] {φ : ModuleCat.{v} R[Δ] → β}
variable {I : Type w} [Fintype I] (S : I → Type v)
variable [∀ i, AddCommGroup (S i)] [∀ i, Module R[Δ] (S i)]

private theorem eq_prod_pow_jordanHolderMultiplicity_aux (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module R[Δ] T], IsSimpleModule R[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[R[Δ]] S i)) :
    ∀ (M : Type v) [AddCommGroup M] [Module R[Δ] M], IsFiniteLength R[Δ] M →
      ∀ (_hfin : Finite M) (_hℓ : ∀ m : M, ℓ • m = 0)
        (_hz : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0),
        φ (ModuleCat.of R[Δ] M) =
          ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) := by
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
`φ` assign to every `R[Δ]`-module a value in a commutative monoid `β` (the case of
interest downstream is `β = ℚ≥0`), multiplicative in the
short exact sequences whose middle term is finite, killed by `ℓ`, and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector, and with `φ 0 = 1`. Let `S` be a family
of pairwise nonisomorphic `R[Δ]`-modules exhausting the simple modules with those three
properties: every simple module that is finite, killed by `ℓ` and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector is isomorphic to some `S i` (which then
inherits the three properties along the isomorphism, so no hypotheses on the family
itself are needed). Then every finite `R[Δ]`-module `M` killed by `ℓ` and on which
`MonoidAlgebra.of R Δ z` fixes no nonzero vector satisfies
`φ M = ∏ i, φ (S i) ^ [M : S i]`: the value of `φ` on `M` is the product of its values on
the composition factors of `M`, each repeated with its Jordan–Hölder multiplicity. -/
theorem eq_prod_pow_jordanHolderMultiplicity_of_multiplicative (h_mul : MultiplicativeInClass z ℓ φ)
    (hφ0 : φ 0 = 1)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((S i) ≃ₗ[R[Δ]] S j))
    (hexhaustive : ∀ (T : Type v) [AddCommGroup T] [Module R[Δ] T], IsSimpleModule R[Δ] T →
      Finite T → (∀ m : T, ℓ • m = 0) →
      (∀ m : T, MonoidAlgebra.of R Δ z • m = m → m = 0) →
      ∃ i, Nonempty (T ≃ₗ[R[Δ]] S i))
    (M : ModuleCat.{v} R[Δ]) [Finite M] (hℓM : ∀ m : M, ℓ • m = 0)
    (hzM : ∀ m : M, MonoidAlgebra.of R Δ z • m = m → m = 0) :
    φ M = ∏ i, φ (ModuleCat.of R[Δ] (S i)) ^ jordanHolderMultiplicity R[Δ] M (S i) :=
  eq_prod_pow_jordanHolderMultiplicity_aux S h_mul hφ0 hnoniso hexhaustive
    M (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    inferInstance hℓM hzM

end Main


end TauCeti
