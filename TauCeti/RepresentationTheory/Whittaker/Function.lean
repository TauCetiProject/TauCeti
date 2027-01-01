/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Stable
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Whittaker.Model

/-!
# Whittaker functions on the general linear group

Let `R` be a ring with an additive character `ψ`. A function `W` on `GLₙ₊₁(R)` is a *Whittaker
function* for `ψ` if `W(u g) = ψ(u₀₁ + u₁₂ + ⋯) W(g)` for every upper-unitriangular matrix `u`. This
is the equivariance of the functions in a Whittaker model of a representation, without conditions of
smoothness or growth.

## Main definitions

* `TauCeti.IsWhittakerFunction ψ W`: the equivariance.

## Main results

* `TauCeti.isWhittakerFunction_coeHom_compAddChar_iff`: for a unitary character `ψ`, with values in
  the unit circle, the equivariance in terms of the character `ψ(u₀₁ + u₁₂ + ⋯)` in the circle.
* `TauCeti.isWhittakerFunction_iff_mem_coindV`: for `ψ` with values in `ℂˣ`, the Whittaker functions
  are the elements of a coinduced representation.
* `TauCeti.isWhittakerFunction_whittakerMap`: the functions `g ↦ ℓ (ρ g v)`, for a Whittaker
  functional `ℓ` of a representation `ρ`, are Whittaker functions.
* `TauCeti.IsWhittakerFunction.exists_whittakerMap_eq`: conversely, every Whittaker function is of
  this form, for the representation by right translation on the space of all Whittaker functions.
* `TauCeti.IsWhittakerFunction.comp_stabilizeGL`: the restriction `g ↦ W(diag(g, I))` of a Whittaker
  function to a smaller general linear group is a Whittaker function.
* `TauCeti.IsWhittakerFunction.mul_apply_mul`: if the characters of `W` and `W'` are opposite, then
  `W(diag(g', I) g) W'(g')` depends only on the coset of `g'` modulo upper-unitriangular matrices.
* `TauCeti.IsWhittakerFunction.absDet_cpow_mul`: over a locally compact commutative ring, twists of
  Whittaker functions by powers of `|det|` are Whittaker functions.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [Ring R] {n : ℕ}

/-- A function `W` on `GLₙ₊₁(R)` is a *Whittaker function* for the additive character `ψ` if
`W(u g) = ψ(u₀₁ + u₁₂ + ⋯) W(g)` for upper-unitriangular `u`. No smoothness, growth condition or
representation is involved. -/
def IsWhittakerFunction (ψ : AddChar R ℂ) (W : GL (Fin (n + 1)) R → ℂ) : Prop :=
  ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R),
    W (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * W g

variable {ψ : AddChar R ℂ} {W : GL (Fin (n + 1)) R → ℂ}

theorem isWhittakerFunction_iff : IsWhittakerFunction ψ W ↔
    ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R),
      W (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * W g :=
  Iff.rfl

/-- For a unitary character `ψ`, with values in the unit circle, `W` is a Whittaker function if and
only if `W(u g) = ψ(u₀₁ + u₁₂ + ⋯) W(g)`, where the character of `u` is formed in the circle. -/
theorem isWhittakerFunction_coeHom_compAddChar_iff {ψ : AddChar R Circle} :
    IsWhittakerFunction (Circle.coeHom.compAddChar ψ) W ↔
      ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) (g : GL (Fin (n + 1)) R),
        W (u * g) = UpperUnitriangularGroup.adjacentChar ψ 1 u * W g := by
  have h (u : upperUnitriangularGroup (Fin (n + 1)) R) :
      UpperUnitriangularGroup.adjacentChar (Circle.coeHom.compAddChar ψ) 1 u =
        (UpperUnitriangularGroup.adjacentChar ψ 1 u : ℂ) := by
    rw [UpperUnitriangularGroup.adjacentChar_apply, UpperUnitriangularGroup.adjacentChar_apply,
      MonoidHom.coe_compAddChar, Function.comp_apply]
    exact Circle.coeHom_apply _
  simp only [isWhittakerFunction_iff, h]

/-- For a character `ψ` with values in `ℂˣ`, the Whittaker functions are the elements of the
representation of `GLₙ₊₁(R)` coinduced from the character of the upper-unitriangular subgroup. In
particular the functions in a Whittaker model of a representation are Whittaker functions. -/
theorem isWhittakerFunction_iff_mem_coindV {ψ : AddChar R ℂˣ} :
    IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ) W ↔
      W ∈ Representation.coindV (upperUnitriangularGroup (Fin (n + 1)) R).subtype
        (Representation.ofLinearCharacter (UpperUnitriangularGroup.adjacentChar ψ 1)) := by
  simp [isWhittakerFunction_iff, Representation.mem_coindV]

/-- The function `g ↦ ℓ (ρ g v)`, for a Whittaker functional `ℓ` of a representation `ρ` and a
vector `v`, is a Whittaker function. -/
theorem isWhittakerFunction_whittakerMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 1)) R) V} {ψ : AddChar R ℂˣ}
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    IsWhittakerFunction ((Units.coeHom ℂ).compAddChar ψ) (Representation.whittakerMap ℓ v).val :=
  isWhittakerFunction_iff_mem_coindV.2 (Representation.whittakerMap ℓ v).property

/-- **Every Whittaker function `W` is the Whittaker function of a vector**: the vector is `W`
itself, in the representation by right translation on the space of all Whittaker functions, for some
Whittaker functional `ℓ` of this representation. The character `ψ` of `W` is lifted to a character
`φ` with values in `ℂˣ`. So results on the functions `g ↦ ℓ (ρ g v)` apply to `W`. -/
theorem IsWhittakerFunction.exists_whittakerMap_eq (hW : IsWhittakerFunction ψ W) :
    ∃ (φ : AddChar R ℂˣ)
      (ℓ : ((Representation.ofLinearCharacter (UpperUnitriangularGroup.adjacentChar φ 1)).coind
        (upperUnitriangularGroup (Fin (n + 1)) R).subtype).whittakerFunctionals φ)
      (w : Representation.coindV (upperUnitriangularGroup (Fin (n + 1)) R).subtype
        (Representation.ofLinearCharacter (UpperUnitriangularGroup.adjacentChar φ 1))),
      (Units.coeHom ℂ).compAddChar φ = ψ ∧ w.val = W ∧
        (Representation.whittakerMap ℓ w).val = W := by
  obtain ⟨φ, rfl⟩ : ∃ φ : AddChar R ℂˣ, (Units.coeHom ℂ).compAddChar φ = ψ :=
    ⟨AddChar.toMonoidHomEquiv.symm ψ.toMonoidHom.toHomUnits, by ext x; simp⟩
  refine ⟨φ, (Representation.whittakerFunctionalsEquiv _ φ).symm (.id _),
    ⟨W, isWhittakerFunction_iff_mem_coindV.1 hW⟩, rfl, rfl, ?_⟩
  rw [← Representation.whittakerFunctionalsEquiv_apply, LinearEquiv.apply_symm_apply,
    Representation.IntertwiningMap.id_apply]

/-- For a Whittaker functional `ℓ` for `φ ∘ ψ⁻¹`, the function `g ↦ ℓ (ρ g v)` is a Whittaker
function for the inverse of `φ ∘ ψ` as a character with values in `ℂ`. Here `ψ` has values in a
commutative monoid `M` with a homomorphism `φ` to `ℂˣ`, for instance in `ℂˣ` or, for unitary `ψ`, in
the unit circle. -/
theorem isWhittakerFunction_inv_whittakerMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 1)) R) V} {M : Type*} [CommMonoid M]
    {φ : M →* ℂˣ} {ψ : AddChar R M} (ℓ : ρ.whittakerFunctionals (φ.compAddChar ψ⁻¹)) (v : V) :
    IsWhittakerFunction ((Units.coeHom ℂ).compAddChar (φ.compAddChar ψ))⁻¹
      (Representation.whittakerMap ℓ v).val := by
  convert isWhittakerFunction_whittakerMap ℓ v using 1
  ext x
  simp [AddChar.inv_apply]

/-- Right translates of a Whittaker function are Whittaker functions for the same character. -/
theorem IsWhittakerFunction.comp_mul_right (hW : IsWhittakerFunction ψ W)
    (k : GL (Fin (n + 1)) R) : IsWhittakerFunction ψ fun g ↦ W (g * k) := fun u g ↦ by
  dsimp only
  rw [mul_assoc, hW]

theorem IsWhittakerFunction.add {W' : GL (Fin (n + 1)) R → ℂ} (hW : IsWhittakerFunction ψ W)
    (hW' : IsWhittakerFunction ψ W') : IsWhittakerFunction ψ (W + W') := fun u g ↦ by
  rw [Pi.add_apply, Pi.add_apply, hW, hW', mul_add]

theorem IsWhittakerFunction.const_smul (hW : IsWhittakerFunction ψ W) (c : ℂ) :
    IsWhittakerFunction ψ (c • W) := fun u g ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, hW, mul_smul_comm]

/-- The product of a Whittaker function and a function that is left invariant under the
upper-unitriangular matrices is a Whittaker function for the same character. -/
theorem IsWhittakerFunction.mul_of_invariant {F : GL (Fin (n + 1)) R → ℂ}
    (hW : IsWhittakerFunction ψ W)
    (hF : ∀ (u : upperUnitriangularGroup (Fin (n + 1)) R) g, F (u * g) = F g) :
    IsWhittakerFunction ψ fun g ↦ W g * F g := fun u g ↦ by
  dsimp only
  rw [hW, hF, mul_assoc]

/-- **Restriction to a smaller general linear group**: for a Whittaker function `W` on `GLₙ₊₁` and
`m ≤ n`, the function `g ↦ W(diag(g, I))` on `GLₘ₊₁` is a Whittaker function for the same
character. -/
theorem IsWhittakerFunction.comp_stabilizeGL {m : ℕ} (hW : IsWhittakerFunction ψ W)
    (h : m + 1 ≤ n + 1) : IsWhittakerFunction ψ fun g ↦ W (stabilizeGL R h g) := fun u g ↦ by
  have hu := hW ⟨_, stabilizeGL_mem_upperUnitriangularGroup h u.property⟩ (stabilizeGL R h g)
  rwa [UpperUnitriangularGroup.adjacentChar_stabilizeGL, Pi.one_comp, ← map_mul] at hu

/-- **Opposite characters cancel**: for `W` on `GLₙ₊₁` with character `ψ` and `W'` on `GLₘ₊₁` with
character `ψ⁻¹`, the product `W(diag(g', I) g) W'(g')` depends only on the coset `N g'`. -/
theorem IsWhittakerFunction.mul_apply_mul {m : ℕ} {W' : GL (Fin (m + 1)) R → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ⁻¹ W')
    (h : m + 1 ≤ n + 1) (u : upperUnitriangularGroup (Fin (m + 1)) R)
    (g : GL (Fin (n + 1)) R) (g' : GL (Fin (m + 1)) R) :
    W (stabilizeGL R h u * g) * W' (u * g') = W g * W' g' := by
  have hu := hW ⟨_, stabilizeGL_mem_upperUnitriangularGroup h u.property⟩ g
  rw [UpperUnitriangularGroup.adjacentChar_stabilizeGL, Pi.one_comp] at hu
  rw [hu, hW', mul_mul_mul_comm, UpperUnitriangularGroup.adjacentChar_mul_adjacentChar_inv,
    one_mul]

/-- Twisting a Whittaker function by a power of `|det|` gives a Whittaker function for the same
character. -/
theorem IsWhittakerFunction.absDet_cpow_mul {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] {ψ : AddChar F ℂ} {W : GL (Fin (n + 1)) F → ℂ}
    (hW : IsWhittakerFunction ψ W) (t : ℂ) :
    IsWhittakerFunction ψ fun g ↦ ((GeneralLinearGroup.absDet g : ℝ) : ℂ) ^ t * W g := by
  simpa only [mul_comm] using hW.mul_of_invariant
    (F := fun g ↦ ((GeneralLinearGroup.absDet g : ℝ) : ℂ) ^ t) fun u g ↦ by
      rw [map_mul, GeneralLinearGroup.absDet_coe_upperUnitriangularGroup, one_mul]

end TauCeti
