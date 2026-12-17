/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Grading
public import TauCeti.LinearAlgebra.Matrix.FinsuppBilinForm
public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Braiding
public import TauCeti.QuantumGroups.HalfAlgebra.Coproduct
public import TauCeti.QuantumGroups.HalfAlgebra.Normalization
public import TauCeti.QuantumGroups.HalfAlgebra.WordPairing
public import TauCeti.RepresentationTheory.KLR.CrossingDegree
public import TauCeti.RingTheory.HahnSeries.Geometric
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import TauCeti.Algebra.FreeAlgebra

/-!
# Lusztig's form by counting quiver Hecke diagrams

Let `A` be a symmetrizable Cartan datum on `I`, `𝒜 = ℤ[q, q⁻¹]` and `′f = 𝒜⟨θᵢ : i ∈ I⟩` the free
algebra on the simple generators, with words `θ_𝐢 = θ_(i₀) ⋯ θ_(iₙ₋₁)`. Khovanov and Lauda pair two
words by counting the diagrams of the quiver Hecke algebra between them, weighted by degree:

`(θ_𝐢, θ_𝐣) = ∑_(w ∈ Sₙ, w𝐢 = 𝐣) q^(deg ψ_w e(𝐢)) · ∏_r (1 - q^(2 d_(i_r)))⁻¹`,

where `deg ψ_w e(𝐢) = -∑ (α_(i_a), α_(i_b))` over the inversions `a < b`, `w a > w b`
(`TauCeti.SymmetrizableDatum.permutationDegree`), and `(1 - q^(2dᵢ))⁻¹` is the graded dimension
of a polynomial ring in one dot of colour `i`. Once the basis theorem identifies the
diagrams `ψ_w y^a e(𝐢)` with a basis of `e(𝐣) R(ν) e(𝐢)`, this value is the graded dimension of that
space. The values lie in `ℤ((q))`.

This file defines the form, `TauCeti.SymmetrizableDatum.diagramForm`, as an `𝒜`-bilinear map from
`′f` to `ℤ((q))`, and compares it with Lusztig's form. Let `B = TauCeti.freePairing χ` be the
normalized form (`B(θᵢ, θⱼ) = δᵢⱼ`) for the bicharacter `χ(αᵢ, αⱼ) = q^(-(αᵢ, αⱼ))`
(`TauCeti.SymmetrizableDatum.formBicharacter`). Then on words

`(θ_𝐢, θ_𝐣) = ∏_r (1 - q^(2 d_(i_r)))⁻¹ · B(θ_𝐢, θ_𝐣)`, and
`B(θ_𝐢, θ_𝐣) = ∑_(w𝐢 = 𝐣) q^(deg ψ_w e(𝐢)) ∈ 𝒜`.

So the counting form is Lusztig's form with the generator norms `(θᵢ, θᵢ) = (1 - qᵢ²)⁻¹`, which is
Lusztig's normalization `(1 - vᵢ⁻²)⁻¹` at `v = q⁻¹`. It is symmetric, two words of the same
length that are not rearrangements of each other are orthogonal, `(1, z)` is the constant term of
`z` (so `(1, 1) = 1`), and `(θᵢ x, z) = (θᵢ, θᵢ) (x, Lᵢ z)` for the skew derivative `Lᵢ`. These
last two rules determine the form (`TauCeti.SymmetrizableDatum.eq_diagramForm_iff`).
Multiplication is adjoint to Lusztig's coproduct `r : ′f → ′f ⊗ ′f`, `r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`, into
the tensor square twisted by `(x₁ ⊗ x₂)(x₁′ ⊗ x₂′) = q^(-(|x₂|, |x₁′|)) x₁x₁′ ⊗ x₂x₂′`:
`(x y, z) = (x ⊗ y, r(z))`, where `(x ⊗ y, a ⊗ b) = (x, a) (y, b)`.
The form only sees the colours that occur: the inclusion `′f_J → ′f_I` along an embedding of colour
sets carries the form of the restricted datum to that of `A`, which is what lets the forms for the
finite subsets of `I` be compared.

## Main definitions

* `TauCeti.SymmetrizableDatum.formBicharacter`: `χ(αᵢ, αⱼ) = q^(-(αᵢ, αⱼ))` in `ℤ[q, q⁻¹]`.
* `TauCeti.SymmetrizableDatum.formDegreeBicharacter`: `χ(μ, ν) = q^(-(μ, ν))` on multidegrees,
  the twist of the tensor square of `′f`.
* `TauCeti.SymmetrizableDatum.strandNorm`: `(1 - q^(2dᵢ))⁻¹` in `ℤ((q))`.
* `TauCeti.SymmetrizableDatum.diagramForm`: the form on `′f` with values in `ℤ((q))`.

## Main results

* `TauCeti.SymmetrizableDatum.diagramForm_prod_ofFn_prod_ofFn`: the form on words counts
  permutations by the degrees of their crossing diagrams.
* `TauCeti.SymmetrizableDatum.diagramForm_prod_ofFn_prod_ofFn_eq_freePairing`: on words it is
  Lusztig's normalized form times the generator norms, and
  `TauCeti.SymmetrizableDatum.freePairing_formBicharacter_prod_ofFn_prod_ofFn` counts the
  normalized form.
* `TauCeti.SymmetrizableDatum.diagramForm_comm`,
  `TauCeti.SymmetrizableDatum.diagramForm_prod_ofFn_prod_ofFn_eq_zero`,
  `TauCeti.SymmetrizableDatum.diagramForm_one_left`,
  `TauCeti.SymmetrizableDatum.diagramForm_ι_mul_left`: symmetry, orthogonality of words
  that are not rearrangements of each other, the unit and the recursion.
* `TauCeti.SymmetrizableDatum.eq_diagramForm_iff`: the unit and the recursion determine the form.
* `TauCeti.SymmetrizableDatum.diagramForm_restrict`: compatibility with restricting the colours.
* `TauCeti.SymmetrizableDatum.diagramForm_mul_left_eq_tmul_freeBraidedComul`:
  `(x y, z) = (x ⊗ y, r(z))` for Lusztig's twisted coproduct `r`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory 13 (2009), 309–347, for the form on words and its comparison with graded
  dimensions.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  Trans. Amer. Math. Soc. 363 (2011), 2685–2700, for arbitrary symmetrizable Cartan data.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

noncomputable section

open scoped LaurentPolynomial LaurentSeries

namespace TauCeti.SymmetrizableDatum

open FreeAlgebra Finset Equiv LaurentPolynomial

variable {I : Type*} (A : SymmetrizableDatum I)

/-! ### The bicharacter -/

/-- The bicharacter `χ(αᵢ, αⱼ) = q^(-(αᵢ, αⱼ))` on `ℤ[q, q⁻¹]`. Its exponent is the degree of a
crossing of strands coloured `i` and `j`. -/
def formBicharacter (i j : I) : ℤ[T;T⁻¹] := T (A.crossingDegree i j)

/-- The bicharacter is `q` to the crossing degree. -/
theorem formBicharacter_def (i j : I) : A.formBicharacter i j = T (A.crossingDegree i j) := (rfl)

/-- The bicharacter is symmetric. -/
theorem formBicharacter_comm (i j : I) : A.formBicharacter i j = A.formBicharacter j i := by
  rw [formBicharacter_def, formBicharacter_def, crossingDegree_comm]

/-- Restricting the datum to a subset of colours restricts the bicharacter. -/
@[simp]
theorem formBicharacter_restrict {J : Type*} (f : J ↪ I) (a b : J) :
    (A.restrict f).formBicharacter a b = A.formBicharacter (f a) (f b) := by
  simp [formBicharacter_def, crossingDegree_def]

/-- The bicharacter `χ(μ, ν) = q^(-(μ, ν))` on multidegrees in `ℕ^(I)`, for the symmetrized Cartan
form `(·, ·)`. On simple degrees it is `TauCeti.SymmetrizableDatum.formBicharacter`. It twists the
multiplication of the tensor square of `′f`:
`(x₁ ⊗ x₂)(x₁′ ⊗ x₂′) = q^(-(|x₂|, |x₁′|)) x₁x₁′ ⊗ x₂x₂′`. -/
def formDegreeBicharacter : AddChar (I →₀ ℕ) (AddChar (I →₀ ℕ) ℤ[T;T⁻¹]) :=
  cartanBicharacter A (unitOfInvertible (T (-1)))

/-- The multidegree bicharacter specializes the Cartan bicharacter at `q⁻¹`. -/
theorem formDegreeBicharacter_def :
    A.formDegreeBicharacter = cartanBicharacter A (unitOfInvertible (T (-1))) := (rfl)

/-- The multidegree bicharacter is symmetric. -/
theorem formDegreeBicharacter_comm (μ ν : I →₀ ℕ) :
    A.formDegreeBicharacter μ ν = A.formDegreeBicharacter ν μ := by
  rw [formDegreeBicharacter_def]
  exact cartanBicharacter_comm A _ μ ν

/-- The exponent of the multidegree bicharacter is minus the symmetrized Cartan form. -/
theorem formDegreeBicharacter_apply (μ ν : I →₀ ℕ) :
    A.formDegreeBicharacter μ ν = T (-A.symmetrizedMatrix.finsuppBilinForm
      (μ.mapRange (↑) Nat.cast_zero) (ν.mapRange (↑) Nat.cast_zero)) := by
  rw [formDegreeBicharacter_def, cartanBicharacter_apply]
  have h (n : ℤ) : ((unitOfInvertible (T (-1) : ℤ[T;T⁻¹]) ^ n : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = T (-n) := by
    cases n <;> simp [zpow_negSucc, unitOfInvertible, Units.val_pow_eq_pow_val]
  simpa only [Finsupp.mapRange.addMonoidHom_apply, Nat.coe_castAddMonoidHom] using
    h (A.symmetrizedMatrix.finsuppBilinForm
      (μ.mapRange (↑) Nat.cast_zero) (ν.mapRange (↑) Nat.cast_zero))

/-- On simple degrees the bicharacter is `q^(-(αᵢ, αⱼ))`. -/
@[simp]
theorem formDegreeBicharacter_single_single (i j : I) :
    A.formDegreeBicharacter (Finsupp.single i 1) (Finsupp.single j 1) = A.formBicharacter i j := by
  classical
  rw [formDegreeBicharacter_apply, formBicharacter_def, crossingDegree_def]
  simp [SymmetrizableDatum.symmetrizedMatrix_apply]

/-! ### The generator norms -/

/-- The norm `(1 - qᵢ²)⁻¹ = (1 - q^(2dᵢ))⁻¹` of the generator `θᵢ`, the graded dimension of a
polynomial ring in one dot of colour `i`. -/
def strandNorm (i : I) : ℤ⸨X⸩ :=
  Ring.inverse (1 - HahnSeries.single (2 * (A.symmetrizer i : ℤ)) 1)

/-- The norm of `θᵢ` is the inverse of `1 - q^(2dᵢ)`. -/
theorem strandNorm_def (i : I) :
    A.strandNorm i = Ring.inverse (1 - HahnSeries.single (2 * (A.symmetrizer i : ℤ)) 1) := (rfl)

/-- The norm of `θᵢ` inverts `1 - q^(2dᵢ)`. -/
@[simp]
theorem one_sub_single_mul_strandNorm (i : I) :
    (1 - HahnSeries.single (2 * (A.symmetrizer i : ℤ)) 1) * A.strandNorm i = 1 :=
  Ring.mul_inverse_cancel _
    (HahnSeries.isUnit_one_sub_single (by have := A.symmetrizer_pos i; positivity) 1)

/-- The norm of `θᵢ` inverts `1 - q^(2dᵢ)`. -/
@[simp]
theorem strandNorm_mul_one_sub_single (i : I) :
    A.strandNorm i * (1 - HahnSeries.single (2 * (A.symmetrizer i : ℤ)) 1) = 1 :=
  Ring.inverse_mul_cancel _
    (HahnSeries.isUnit_one_sub_single (by have := A.symmetrizer_pos i; positivity) 1)

/-- The norm of `θᵢ` is a unit. -/
theorem isUnit_strandNorm (i : I) : IsUnit (A.strandNorm i) :=
  (HahnSeries.isUnit_one_sub_single (by have := A.symmetrizer_pos i; positivity) 1).ringInverse

/-- Restricting the datum to a subset of colours restricts the generator norms. -/
@[simp]
theorem strandNorm_restrict {J : Type*} (f : J ↪ I) (a : J) :
    (A.restrict f).strandNorm a = A.strandNorm (f a) := by
  simp [strandNorm_def]

/-! ### Lusztig's normalized form on words and the form by counting diagrams -/

local notation "extend" => FreeAlgebra.lift ℤ[T;T⁻¹] (FreeAlgebra.ι ℤ⸨X⸩ : I → FreeAlgebra ℤ⸨X⸩ I)

variable [DecidableEq I]

/-- **Lusztig's normalized form counts crossing diagrams.** For the bicharacter
`χ(αᵢ, αⱼ) = q^(-(αᵢ, αⱼ))`, `B(θ_𝐢, θ_𝐣)` is the sum of `q^(deg ψ_w e(𝐢))` over the permutations
`w` with `w𝐢 = 𝐣`. -/
theorem freePairing_formBicharacter_prod_ofFn_prod_ofFn {n : ℕ} (i j : Fin n → I) :
    freePairing A.formBicharacter (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (i a)).prod
        (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (j a)).prod =
      ∑ w : Perm (Fin n) with ∀ a, j (w a) = i a, T (A.permutationDegree w i) := by
  rw [show A.formBicharacter = fun i j ↦ T (A.crossingDegree i j) from
    funext₂ A.formBicharacter_def, freePairing_T_prod_ofFn_prod_ofFn]
  simp only [permutationDegree_def]

local notation "χ" => fun i j ↦ algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (formBicharacter A i j)

/-- **The form by counting diagrams** on the free algebra `′f = ℤ[q, q⁻¹]⟨θᵢ⟩`, with values in
`ℤ((q))`. On words it counts the crossing diagrams between them by degree, with the norm
`(1 - q^(2dᵢ))⁻¹` for each strand of colour `i`
(`TauCeti.SymmetrizableDatum.diagramForm_prod_ofFn_prod_ofFn`). It is Lusztig's form for the
bicharacter `q^(-(αᵢ, αⱼ))` with the generator norms `(θᵢ, θᵢ) = (1 - q^(2dᵢ))⁻¹`, evaluated after
extending scalars to `ℤ((q))`. -/
def diagramForm :
    FreeAlgebra ℤ[T;T⁻¹] I →ₗ[ℤ[T;T⁻¹]] FreeAlgebra ℤ[T;T⁻¹] I →ₗ[ℤ[T;T⁻¹]] ℤ⸨X⸩ :=
  ((freePairingWithNorms χ A.strandNorm).restrictScalars₁₂ ℤ[T;T⁻¹] ℤ[T;T⁻¹]).compl₁₂
    (extend).toLinearMap (extend).toLinearMap

/-- The form by counting diagrams is the weighted free pairing over `ℤ((q))`. -/
theorem diagramForm_apply (x y : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm x y = freePairingWithNorms χ A.strandNorm (extend x) (extend y) := (rfl)

/-- Pairing with the unit computes the constant term. -/
@[simp]
theorem diagramForm_one_left (y : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm 1 y = algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (algebraMapInv y) := by
  simp [diagramForm_apply]

/-- The unit has norm one. -/
theorem diagramForm_one_one : A.diagramForm 1 1 = 1 := by
  simp

/-- **The recursion of the form**: `(θᵢ x, z) = (θᵢ, θᵢ) (x, Lᵢ z)`, for the left skew derivative
`Lᵢ` of the bicharacter `q^(-(αᵢ, αⱼ))`. -/
@[simp]
theorem diagramForm_ι_mul_left (i : I) (x y : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm (ι ℤ[T;T⁻¹] i * x) y =
      A.strandNorm i * A.diagramForm x (freeRemove A.formBicharacter i y) := by
  simp only [diagramForm_apply, map_mul, lift_ι_apply, freePairingWithNorms_ι_mul_left,
    freeRemove_lift_ι]

/-- Right multiplication by a generator is adjoint to the right skew derivative:
`(x θᵢ, z) = (θᵢ, θᵢ) (x, Rᵢ z)`. -/
theorem diagramForm_mul_ι_left (i : I) (x y : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm (x * ι ℤ[T;T⁻¹] i) y =
      A.strandNorm i * A.diagramForm x (freeRemoveRight A.formBicharacter i y) := by
  have hχ (j : I) : algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (A.formBicharacter i j) =
      algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (A.formBicharacter j i) := by
    rw [formBicharacter_comm]
  rw [diagramForm_apply, diagramForm_apply, map_mul, lift_ι_apply,
    freePairingWithNorms_mul_ι_left _ _ hχ, freeRemoveRight_lift_ι]

/-- Pairing with a generator: `(θᵢ, z)` is the norm of `θᵢ` times the constant term of `Lᵢ z`. -/
@[simp]
theorem diagramForm_ι_left (i : I) (y : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm (ι ℤ[T;T⁻¹] i) y =
      A.strandNorm i *
        algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (algebraMapInv (freeRemove A.formBicharacter i y)) := by
  simpa using A.diagramForm_ι_mul_left i 1 y

/-- The generators are orthogonal, with norms `(θᵢ, θᵢ) = (1 - q^(2dᵢ))⁻¹`. -/
theorem diagramForm_ι_ι (i j : I) :
    A.diagramForm (ι ℤ[T;T⁻¹] i) (ι ℤ[T;T⁻¹] j) = if i = j then A.strandNorm i else 0 := by
  simp

/-- The form by counting diagrams is symmetric. -/
theorem diagramForm_comm (x y : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm x y = A.diagramForm y x :=
  (isSymm_freePairingWithNorms χ A.strandNorm fun i j ↦ by rw [formBicharacter_comm]).eq _ _

/-- **Uniqueness of the form.** A bilinear form on `′f` with values in `ℤ((q))` that computes
constant terms against the unit and satisfies `(θᵢ x, z) = (1 - q^(2dᵢ))⁻¹ (x, Lᵢ z)` is the form
by counting diagrams. -/
theorem eq_diagramForm_iff
    {B : FreeAlgebra ℤ[T;T⁻¹] I →ₗ[ℤ[T;T⁻¹]] FreeAlgebra ℤ[T;T⁻¹] I →ₗ[ℤ[T;T⁻¹]] ℤ⸨X⸩} :
    B = A.diagramForm ↔ (∀ y, B 1 y = algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (algebraMapInv y)) ∧
      ∀ i x y, B (ι ℤ[T;T⁻¹] i * x) y =
        A.strandNorm i * B x (freeRemove A.formBicharacter i y) := by
  refine ⟨by rintro rfl; simp, fun ⟨hone, hmul⟩ ↦ LinearMap.ext₂ fun x y ↦ ?_⟩
  induction x using FreeAlgebra.induction_ι_mul generalizing y with
  | one => simp [hone]
  | smul a x hx => simp [hx]
  | add x z hx hz => simp [hx, hz]
  | ι_mul i x hx => simp [hmul, hx]

/-- **Restriction to fewer colours.** For an embedding `f : J ↪ I` of colour sets, the inclusion
`θⱼ ↦ θ_(f j)` of free algebras carries the form of the restricted datum to the form of `A`.
So the inclusions `′f_J → ′f_I` preserve the form by counting diagrams. -/
theorem diagramForm_restrict {J : Type*} [DecidableEq J] (f : J ↪ I)
    (x y : FreeAlgebra ℤ[T;T⁻¹] J) :
    (A.restrict f).diagramForm x y =
      A.diagramForm (lift ℤ[T;T⁻¹] (ι ℤ[T;T⁻¹] ∘ f) x) (lift ℤ[T;T⁻¹] (ι ℤ[T;T⁻¹] ∘ f) y) := by
  let φ := lift ℤ[T;T⁻¹] (ι ℤ[T;T⁻¹] ∘ f)
  have hχ : (A.restrict f).formBicharacter = fun a b ↦ A.formBicharacter (f a) (f b) :=
    funext₂ (A.formBicharacter_restrict f)
  suffices h : A.diagramForm.compl₁₂ φ.toLinearMap φ.toLinearMap = (A.restrict f).diagramForm from
    (LinearMap.congr_fun₂ h x y).symm
  refine ((A.restrict f).eq_diagramForm_iff).mpr ⟨fun z ↦ ?_, fun a z w ↦ ?_⟩
  · simp [φ]
  · -- `freeRemove χ a` has a type depending on `χ`, so `simp` cannot rewrite `χ` inside it.
    rw [hχ]
    simp [φ, freeRemove_lift_ι_comp _ f.injective]

/-! ### The form on words -/

/-- On two words, the form is Lusztig's normalized form times the norms of the letters of the
first word. -/
theorem diagramForm_list_prod_list_prod (u v : List I) :
    A.diagramForm (u.map (ι ℤ[T;T⁻¹])).prod (v.map (ι ℤ[T;T⁻¹])).prod =
      (u.map A.strandNorm).prod *
        algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩
          (freePairing A.formBicharacter (u.map (ι ℤ[T;T⁻¹])).prod (v.map (ι ℤ[T;T⁻¹])).prod) := by
  have hw (w : List I) : extend (w.map (ι ℤ[T;T⁻¹])).prod = (w.map (ι ℤ⸨X⸩)).prod := by
    simp [map_list_prod, Function.comp_def]
  rw [diagramForm_apply, freePairingWithNorms_apply, ← freePairing_lift_ι_lift_ι, hw, hw,
    diagScale_list_prod, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- **Comparison with Lusztig's form.** On words, the form by counting diagrams is Lusztig's
normalized form `B` for the bicharacter `q^(-(αᵢ, αⱼ))`, times the norm `(1 - q^(2dᵢ))⁻¹` of each
letter `i`. -/
theorem diagramForm_prod_ofFn_prod_ofFn_eq_freePairing {n : ℕ} (i j : Fin n → I) :
    A.diagramForm (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (i a)).prod
        (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (j a)).prod =
      algebraMap ℤ[T;T⁻¹] ℤ⸨X⸩ (freePairing A.formBicharacter
          (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (i a)).prod (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (j a)).prod) *
        ∏ a, A.strandNorm (i a) := by
  have hi : (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (i a)) = (List.ofFn i).map (ι ℤ[T;T⁻¹]) := by
    simp [List.map_ofFn, Function.comp_def]
  have hj : (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (j a)) = (List.ofFn j).map (ι ℤ[T;T⁻¹]) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hi, hj, diagramForm_list_prod_list_prod, mul_comm]
  congr 1
  simp [List.map_ofFn, List.prod_ofFn]

/-- **The form counts crossing diagrams.** The pairing of the words `θ_𝐢` and `θ_𝐣` is the sum of
`q^(deg ψ_w e(𝐢))` over the permutations `w` with `w𝐢 = 𝐣`, times the norm `(1 - q^(2dᵢ))⁻¹` of
each strand of colour `i`. -/
theorem diagramForm_prod_ofFn_prod_ofFn {n : ℕ} (i j : Fin n → I) :
    A.diagramForm (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (i a)).prod
        (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (j a)).prod =
      (∑ w : Perm (Fin n) with ∀ a, j (w a) = i a,
          HahnSeries.single (A.permutationDegree w i) 1) * ∏ a, A.strandNorm (i a) := by
  rw [diagramForm_prod_ofFn_prod_ofFn_eq_freePairing,
    freePairing_formBicharacter_prod_ofFn_prod_ofFn, map_sum]
  simp
/-- **Words that are not rearrangements of each other are orthogonal** for the form by counting
diagrams: there is no diagram between them. -/
theorem diagramForm_prod_ofFn_prod_ofFn_eq_zero {n : ℕ} {i j : Fin n → I}
    (h : ∀ w : Perm (Fin n), ∃ a, j (w a) ≠ i a) :
    A.diagramForm (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (i a)).prod
        (List.ofFn fun a ↦ ι ℤ[T;T⁻¹] (j a)).prod = 0 := by
  rw [diagramForm_prod_ofFn_prod_ofFn_eq_freePairing, freePairing_prod_ofFn_prod_ofFn_eq_zero _ h,
    map_zero, zero_mul]

/-! ### Small cases -/

/-- Two strands of different colours: `(θᵢθⱼ, θⱼθᵢ) = q^(-(αᵢ, αⱼ)) (θᵢ, θᵢ) (θⱼ, θⱼ)`. -/
theorem diagramForm_ι_mul_ι_ι_mul_ι {i j : I} (hij : i ≠ j) :
    A.diagramForm (ι ℤ[T;T⁻¹] i * ι ℤ[T;T⁻¹] j) (ι ℤ[T;T⁻¹] j * ι ℤ[T;T⁻¹] i) =
      HahnSeries.single (A.crossingDegree i j) 1 * A.strandNorm i * A.strandNorm j := by
  simp only [diagramForm_ι_mul_left, freeRemove_ι_mul, hij, ↓reduceIte, formBicharacter_def,
    freeRemove_ι, mul_one, zero_add, map_smul, diagramForm_ι_ι, Algebra.mul_smul_comm]
  simp only [Algebra.smul_def, algebraMap_eq_toLaurentSeries, toLaurentSeries_T]
  ring

/-- Two strands of one colour: `(θᵢ², θᵢ²) = (1 + q^(-2dᵢ)) (θᵢ, θᵢ)²`. This is the graded
dimension of the nilHecke algebra on two strands, with dots in degree `2dᵢ`. -/
theorem diagramForm_ι_mul_ι_self (i : I) :
    A.diagramForm (ι ℤ[T;T⁻¹] i * ι ℤ[T;T⁻¹] i) (ι ℤ[T;T⁻¹] i * ι ℤ[T;T⁻¹] i) =
      (1 + HahnSeries.single (-2 * (A.symmetrizer i : ℤ)) 1) * A.strandNorm i ^ 2 := by
  simp only [diagramForm_ι_mul_left, freeRemove_ι_mul, ↓reduceIte, formBicharacter_def,
    crossingDegree_self, freeRemove_ι, mul_one, map_add, diagramForm_ι_ι, map_smul]
  simp only [Algebra.smul_def, algebraMap_eq_toLaurentSeries, toLaurentSeries_T]
  ring

/-- Three strands: for `i ≠ j`, `(θᵢ²θⱼ, θᵢθⱼθᵢ) = q^(-(αᵢ, αⱼ)) (1 + q^(-2dᵢ)) (θᵢ, θᵢ)² (θⱼ, θⱼ)`,
from the two diagrams `s₂` and `s₂s₁`. -/
theorem diagramForm_ι_mul_ι_mul_ι_ι_mul_ι_mul_ι {i j : I} (hij : i ≠ j) :
    A.diagramForm (ι ℤ[T;T⁻¹] i * (ι ℤ[T;T⁻¹] i * ι ℤ[T;T⁻¹] j))
        (ι ℤ[T;T⁻¹] i * (ι ℤ[T;T⁻¹] j * ι ℤ[T;T⁻¹] i)) =
      HahnSeries.single (A.crossingDegree i j) 1 *
        (1 + HahnSeries.single (-2 * (A.symmetrizer i : ℤ)) 1) * A.strandNorm i ^ 2 *
          A.strandNorm j := by
  simp only [diagramForm_ι_mul_left, freeRemove_ι_mul, ↓reduceIte, formBicharacter_def,
    crossingDegree_self, hij, freeRemove_ι, mul_one, zero_add, Algebra.mul_smul_comm, map_add,
    map_smul, mul_zero, smul_zero, add_zero, diagramForm_ι_ι]
  simp only [Algebra.smul_def, algebraMap_eq_toLaurentSeries, toLaurentSeries_T]
  ring

/-! ### Adjunction with the twisted coproduct -/

section Coproduct

open _root_.TauCeti.GradedAlgebra (wordSpan mem_wordSpan_self)

/-- **Multiplication is adjoint to Lusztig's twisted coproduct** for the form by counting
diagrams: `(x y, z) = (x ⊗ y, r(z))`. Here `r : ′f → ′f ⊗ ′f` is the algebra map into the tensor
square twisted by `TauCeti.SymmetrizableDatum.formDegreeBicharacter` with `r(θᵢ) = θᵢ ⊗ 1 + 1 ⊗ θᵢ`,
and the tensor square of the form pairs `x ⊗ y` with `a ⊗ b` to `(x, a) (y, b)`. -/
theorem diagramForm_mul_left_eq_tmul_freeBraidedComul (x y z : FreeAlgebra ℤ[T;T⁻¹] I) :
    A.diagramForm (x * y) z =
      (LinearMap.BilinMap.tmul A.diagramForm A.diagramForm).compr₂
        (LinearMap.mul' ℤ[T;T⁻¹] ℤ⸨X⸩) (x ⊗ₜ y)
        (freeBraidedComul (wordSpan ℤ[T;T⁻¹] (ι ℤ[T;T⁻¹]) fun i ↦ Finsupp.single i 1)
          (mem_wordSpan_self (ι ℤ[T;T⁻¹]) _) A.formDegreeBicharacter z).toTensorProduct := by
  have hχ : (fun i j : I ↦ A.formDegreeBicharacter (Finsupp.single i 1) (Finsupp.single j 1)) =
      A.formBicharacter :=
    funext₂ A.formDegreeBicharacter_single_single
  refine mul_left_eq_tmul_freeBraidedComul_of_freeRemove _ _ _ (fun i j ↦ ?_) A.strandNorm
    A.diagramForm_one_left (fun i x w ↦ ?_) x y z
  · exact A.formDegreeBicharacter_comm _ _
  · -- `freeRemove χ i` has a type depending on `χ`, so `simp` cannot rewrite `χ` inside it.
    have hw : freeRemove (fun i j ↦ A.formDegreeBicharacter (Finsupp.single i 1)
        (Finsupp.single j 1)) i w = freeRemove A.formBicharacter i w :=
      congrArg (fun c ↦ freeRemove c i w) hχ
    rw [hw]
    exact A.diagramForm_ι_mul_left i x w

end Coproduct

end TauCeti.SymmetrizableDatum
