/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Hom.Instances
public import TauCeti.RingTheory.Norm.Units
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.Norm.Embeddings

/-!
# Algebraic characters of the units of an algebra

Let `K` and `E` be algebras over a commutative semiring `F`, with finitely many `F`-algebra maps
`σ : K → E`; typically `K` is a finite extension of `F = ℚ_p` and `E` is a coefficient field
containing the images of all embeddings of `K`. Each embedding `σ` restricts to a character
`x_σ : Kˣ → Eˣ`, and an integer exponent `k_σ` for every embedding gives the **algebraic
character**

```text
x ↦ ∏_σ σ(x) ^ k_σ        (`TauCeti.algebraicCharacter F K E k`).
```

These are the characters of `Kˣ` coming from algebraic characters of the torus `Res_{K/F} 𝔾_m`
over `E`. They are the exceptional characters of the cohomology of rank-one `(φ, Γ)`-modules, and
the genericity and regularity conditions on parameters of trianguline representations are
stated by excluding ratios of this form.

The assignment `k ↦ ∏_σ x_σ ^ k_σ` turns sums of exponents into products of characters, so the
algebraic characters form a subgroup `TauCeti.algebraicCharacters F K E` of the group of
homomorphisms `Kˣ →* Eˣ`. When `K = F` the only embedding is the structure map, and the algebraic
characters are its integer powers (`TauCeti.mem_algebraicCharacters_self_iff`).

For a number field `K`, the case `F = ℚ`, `E = ℂ` gives the characters built from the complex
embeddings of `K`, `TauCeti.GlobalNumberFields.AlgebraicInfinityType.embeddingCharacter`.

## Main definitions

* `TauCeti.algebraicCharacter F K E k`: the character `x ↦ ∏_σ σ(x) ^ k_σ` of `Kˣ`.
* `TauCeti.algebraicCharacters F K E`: the subgroup of algebraic characters.

## Main results

* `TauCeti.algebraicCharacter_eq_prod`: the algebraic character is the product of the characters
  `x_σ ^ k_σ`.
* `TauCeti.algebraicCharacter_add`, `TauCeti.algebraicCharacter_neg`: exponents add under
  products of characters and negate under inverses.
* `TauCeti.algebraicCharacter_single`: the exponent supported at `σ` with value `m` gives
  `x_σ ^ m`.
* `TauCeti.coe_algebraicCharacter_apply`: with values in a semifield the character is the monomial
  `∏_σ σ(x) ^ k_σ`.
* `TauCeti.coe_algebraicCharacter_apply_of_coe_eq_algebraMap`: at a unit coming from `F` it is the
  power `a ↦ a ^ ∑_σ k_σ`.
* `TauCeti.algebraicCharacter_self`, `TauCeti.mem_algebraicCharacters_self_iff`: the algebraic
  characters of `Fˣ` are the integer powers of the structure map.
* `TauCeti.algebraicCharacter_one`: when `E` receives `[K : F]` embeddings of a finite extension
  `K / F`, the exponent `1` at every embedding gives the norm `N_{K/F}`.

## Implementation notes

Division of characters `Kˣ →* Eˣ` elaborates through the pointwise division `MonoidHom.instDiv`,
which does not unify at instance transparency with the division of the group structure
`MonoidHom.instCommGroup`. So `rw` and `simp` cannot use generic group lemmas about `/`, such as
`div_eq_mul_inv`, on these characters; such lemmas are applied explicitly, with their arguments,
instead.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Notation 6.2.7.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), Notation, p. 308.
-/

public section

noncomputable section

namespace TauCeti

section Semiring

variable (F K E : Type*) [CommSemiring F] [Semiring K] [CommSemiring E] [Algebra F K] [Algebra F E]
  [Fintype (K →ₐ[F] E)]

/-- The **algebraic character** `x ↦ ∏_σ σ(x) ^ k_σ` of `Kˣ` with integer exponents `k_σ`, one
for each `F`-algebra map `σ : K → E`. -/
def algebraicCharacter (k : (K →ₐ[F] E) → ℤ) : Kˣ →* Eˣ :=
  ∏ σ : K →ₐ[F] E, Units.map (σ : K →* E) ^ k σ

variable {F K E}

/-- The algebraic character with exponents `k` is the product of the characters `x_σ ^ k_σ`. -/
theorem algebraicCharacter_eq_prod (k : (K →ₐ[F] E) → ℤ) :
    algebraicCharacter F K E k = ∏ σ : K →ₐ[F] E, Units.map (σ : K →* E) ^ k σ := by
  rw [algebraicCharacter]

/-- The algebraic character with exponents `k` sends `x` to `∏_σ σ(x) ^ k_σ`, computed in `Eˣ`. -/
theorem algebraicCharacter_apply (k : (K →ₐ[F] E) → ℤ) (x : Kˣ) :
    algebraicCharacter F K E k x = ∏ σ : K →ₐ[F] E, Units.map (σ : K →* E) x ^ k σ := by
  simp only [algebraicCharacter, prod_apply, pow_apply]

variable (F K E) in
/-- The zero exponent gives the trivial character. -/
@[simp]
theorem algebraicCharacter_zero : algebraicCharacter F K E 0 = 1 := by
  ext x
  simp [algebraicCharacter_apply]

/-- Adding exponents multiplies algebraic characters. -/
@[simp]
theorem algebraicCharacter_add (k l : (K →ₐ[F] E) → ℤ) :
    algebraicCharacter F K E (k + l) = algebraicCharacter F K E k * algebraicCharacter F K E l := by
  ext x
  simp [algebraicCharacter_apply, zpow_add, Finset.prod_mul_distrib]

/-- Negating exponents inverts the algebraic character. -/
@[simp]
theorem algebraicCharacter_neg (k : (K →ₐ[F] E) → ℤ) :
    algebraicCharacter F K E (-k) = (algebraicCharacter F K E k)⁻¹ := by
  ext x
  simp [algebraicCharacter_apply, zpow_neg, Finset.prod_inv_distrib]

/-- Summing exponents multiplies algebraic characters: `z^{∑ᵢ kᵢ} = ∏ᵢ z^{kᵢ}`. -/
@[simp]
theorem algebraicCharacter_sum {ι : Type*} (s : Finset ι) (k : ι → (K →ₐ[F] E) → ℤ) :
    algebraicCharacter F K E (∑ i ∈ s, k i) = ∏ i ∈ s, algebraicCharacter F K E (k i) := by
  refine MonoidHom.ext fun x ↦ ?_
  simp_rw [prod_apply, algebraicCharacter_apply, Finset.sum_apply,
    ← Finset.prod_zpow_eq_zpow_sum]
  exact Finset.prod_comm

/-- An automorphism `σ` of `E` carries the algebraic character with exponents `k` to the one with
exponents `τ ↦ k (σ⁻¹ ∘ τ)`. -/
@[simp]
theorem unitsMap_comp_algebraicCharacter (k : (K →ₐ[F] E) → ℤ) (σ : E ≃ₐ[F] E) :
    (Units.map (σ : E →* E)).comp (algebraicCharacter F K E k) =
      algebraicCharacter F K E fun τ ↦ k ((σ.symm : E →ₐ[F] E).comp τ) := by
  -- Reindex by composing the algebra maps with `σ`.
  let e := AlgEquiv.arrowCongr (AlgEquiv.refl : K ≃ₐ[F] K) σ
  have he (τ : K →ₐ[F] E) : (σ.symm : E →ₐ[F] E).comp (e τ) = τ :=
    AlgHom.ext fun _ ↦ by simp [e, AlgEquiv.arrowCongr_apply]
  refine MonoidHom.ext fun x ↦ ?_
  simp only [MonoidHom.comp_apply, algebraicCharacter_apply, map_prod, map_zpow]
  refine Fintype.prod_equiv e _ _ fun τ ↦ ?_
  rw [he τ]
  exact congrArg (· ^ k τ) (Units.ext (by simp [e, AlgEquiv.arrowCongr_apply]))

/-- Subtracting exponents divides algebraic characters. -/
@[simp]
theorem algebraicCharacter_sub (k l : (K →ₐ[F] E) → ℤ) :
    algebraicCharacter F K E (k - l) = algebraicCharacter F K E k / algebraicCharacter F K E l := by
  rw [sub_eq_add_neg, algebraicCharacter_add, algebraicCharacter_neg]
  -- `rw [div_eq_mul_inv]` does not fire on `Kˣ →* Eˣ`; see the implementation notes.
  exact (div_eq_mul_inv (algebraicCharacter F K E k) (algebraicCharacter F K E l)).symm

/-- The exponent `m` at the single embedding `σ` gives the character `x_σ ^ m`. -/
@[simp]
theorem algebraicCharacter_single [DecidableEq (K →ₐ[F] E)] (σ : K →ₐ[F] E) (m : ℤ) :
    algebraicCharacter F K E (Pi.single σ m) = Units.map (σ : K →* E) ^ m := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [algebraicCharacter_apply, Finset.prod_eq_single σ (fun τ _ hτ ↦ by
    rw [Pi.single_eq_of_ne hτ, zpow_zero]) (by simp), Pi.single_eq_same, pow_apply]

variable (F K E) in
/-- The **algebraic characters** of `Kˣ` with values in `Eˣ`: the characters
`x ↦ ∏_σ σ(x) ^ k_σ` for integer exponents `k_σ`, as a subgroup of all homomorphisms
`Kˣ →* Eˣ`. -/
def algebraicCharacters : Subgroup (Kˣ →* Eˣ) where
  carrier := Set.range (algebraicCharacter F K E)
  mul_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, algebraicCharacter_add k l⟩
  one_mem' := ⟨0, algebraicCharacter_zero F K E⟩
  inv_mem' := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, algebraicCharacter_neg k⟩

/-- A homomorphism is an algebraic character exactly when it is `x ↦ ∏_σ σ(x) ^ k_σ` for some
integer exponents `k`. -/
theorem mem_algebraicCharacters {δ : Kˣ →* Eˣ} :
    δ ∈ algebraicCharacters F K E ↔ ∃ k, algebraicCharacter F K E k = δ :=
  Iff.rfl

/-- Every `x ↦ ∏_σ σ(x) ^ k_σ` is an algebraic character. -/
@[simp]
theorem algebraicCharacter_mem_algebraicCharacters (k : (K →ₐ[F] E) → ℤ) :
    algebraicCharacter F K E k ∈ algebraicCharacters F K E :=
  ⟨k, rfl⟩

/-- Each embedding `x_σ : Kˣ → Eˣ` is an algebraic character. -/
theorem unitsMap_mem_algebraicCharacters (σ : K →ₐ[F] E) :
    Units.map (σ : K →* E) ∈ algebraicCharacters F K E := by
  classical
  refine ⟨Pi.single σ 1, ?_⟩
  ext x
  simp

end Semiring

section Semifield

variable {F K E : Type*} [CommSemiring F] [Semiring K] [Semifield E] [Algebra F K] [Algebra F E]
  [Fintype (K →ₐ[F] E)]

/-- With values in a semifield, the algebraic character with exponents `k` is the monomial
`x ↦ ∏_σ σ(x) ^ k_σ`. -/
@[simp]
theorem coe_algebraicCharacter_apply (k : (K →ₐ[F] E) → ℤ) (x : Kˣ) :
    (algebraicCharacter F K E k x : E) = ∏ σ : K →ₐ[F] E, σ (x : K) ^ k σ := by
  simp [algebraicCharacter_apply, Units.val_zpow_eq_zpow_val]

/-- Every embedding fixes `F`, so at a unit of `K` coming from `a ∈ F` the algebraic character
with exponents `k` takes the value `a ^ ∑_σ k_σ`. -/
theorem coe_algebraicCharacter_apply_of_coe_eq_algebraMap (k : (K →ₐ[F] E) → ℤ) {u : Kˣ} {a : F}
    (hu : (u : K) = algebraMap F K a) :
    (algebraicCharacter F K E k u : E) = algebraMap F E a ^ ∑ σ, k σ := by
  simp_rw [coe_algebraicCharacter_apply, hu, AlgHom.commutes]
  rcases isEmpty_or_nonempty (K →ₐ[F] E) with h | ⟨⟨σ⟩⟩
  · simp
  · refine Finset.prod_zpow_eq_zpow_sum_of_isUnit _ ?_ _
    rw [← σ.commutes, ← hu]
    exact u.isUnit.map σ

end Semifield

section Self

variable {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] [Fintype (F →ₐ[F] E)]

/-- The only `F`-algebra map `F → E` is the structure map, so the algebraic character of `Fˣ`
with exponents `k` is the `k`-th power of the structure map, at the structure map. -/
theorem algebraicCharacter_self (k : (F →ₐ[F] E) → ℤ) :
    algebraicCharacter F F E k =
      Units.map (algebraMap F E : F →* E) ^ k (Algebra.ofId F E) := by
  rw [algebraicCharacter, Fintype.prod_subsingleton _ (Algebra.ofId F E)]
  -- The structure map, read as an `F`-algebra map, is `algebraMap F E`.
  exact congrArg (Units.map · ^ _) (MonoidHom.ext fun x ↦ Algebra.ofId_apply E x)

/-- **Algebraic characters of `Fˣ`.** The algebraic characters of `Fˣ` are the integer powers of
the structure map. -/
theorem mem_algebraicCharacters_self_iff {δ : Fˣ →* Eˣ} :
    δ ∈ algebraicCharacters F F E ↔
      ∃ m : ℤ, Units.map (algebraMap F E : F →* E) ^ m = δ :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k (Algebra.ofId F E), by rw [← hk, algebraicCharacter_self]⟩,
    fun ⟨m, hm⟩ ↦ ⟨fun _ ↦ m, by rw [algebraicCharacter_self, hm]⟩⟩

end Self

section Field

variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K] [Algebra F E]
  [FiniteDimensional F K] [Fintype (K →ₐ[F] E)]

/-- **The norm is an algebraic character.** If `E` receives `[K : F]` embeddings of a finite
extension `K / F`, the algebraic character with exponent `1` at every embedding is the norm
`N_{K/F}`, read in `E`. -/
theorem algebraicCharacter_one (hE : Fintype.card (K →ₐ[F] E) = Module.finrank F K) :
    algebraicCharacter F K E 1 =
      (Units.map (algebraMap F E : F →* E)).comp (Algebra.normUnits F) := by
  ext x
  simp [Algebra.algebraMap_norm_eq_prod_algHom_of_card_eq hE]

end Field

end TauCeti
