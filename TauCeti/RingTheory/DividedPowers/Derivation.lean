/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Divided power derivations and their universal module

Let `B` be an `A`-algebra and `δ` divided powers on an ideal `J` of `B`. An `A`-derivation `θ` of
`B` is a *divided power derivation* if `θ (δ_n x) = δ_(n-1) x • θ x` for all `x ∈ J` and `n ≥ 1`.
The quotient of `Ω[B⁄A]` by the elements `d (δ_n x) - δ_(n-1) x • d x` carries the universal one.

## References

* [Stacks Project, Definition 07HQ](https://stacks.math.columbia.edu/tag/07HQ).
* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*, §1.1.
-/

public noncomputable section

namespace DividedPowers

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B] {J : Ideal B}
  (δ : DividedPowers J) [AddCommGroup M] [Module A M] [Module B M]

/-- An `A`-derivation `θ` of `B` is a divided power derivation if
`θ (δ_(n+1) x) = δ_n x • θ x` for every `x ∈ J`. -/
def IsDPDerivation (θ : Derivation A B M) : Prop :=
  ∀ ⦃x⦄, x ∈ J → ∀ n, θ (δ.dpow (n + 1) x) = δ.dpow n x • θ x

variable (A) in
/-- The relations `d (δ_(n+1) x) - δ_n x • d x`, for `x ∈ J`, in the Kähler differentials. -/
def kaehlerRelations : Submodule B Ω[B⁄A] :=
  .span B {ω | ∃ x ∈ J, ∃ n, .D A B (δ.dpow (n + 1) x) - δ.dpow n x • .D A B x = ω}

variable (A) in
/-- The module of divided power differentials of `B` over `A`. -/
abbrev DPKaehlerDifferential : Type _ := Ω[B⁄A] ⧸ δ.kaehlerRelations A

variable (A) in
/-- The universal divided power derivation. -/
def kaehlerD : Derivation A B (δ.DPKaehlerDifferential A) :=
  (δ.kaehlerRelations A).mkQ.compDer (KaehlerDifferential.D A B)

variable {δ}

/-- A linear map carries divided power derivations to divided power derivations. -/
theorem IsDPDerivation.compDer {N : Type*} [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B M] [IsScalarTower A B N] {θ : Derivation A B M} (hθ : δ.IsDPDerivation θ)
    (f : M →ₗ[B] N) : δ.IsDPDerivation (f.compDer θ) :=
  fun x hx n ↦ by simp [hθ hx n]

variable (A δ) in
/-- The derivation into the divided power differentials is a divided power derivation. -/
theorem isDPDerivation_kaehlerD : δ.IsDPDerivation (δ.kaehlerD A) := fun x hx n ↦
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨x, hx, n, rfl⟩)

variable [IsScalarTower A B M]

/-- The linear map on divided power differentials induced by a divided power derivation. -/
def IsDPDerivation.lift {θ : Derivation A B M} (hθ : δ.IsDPDerivation θ) :
    δ.DPKaehlerDifferential A →ₗ[B] M :=
  (δ.kaehlerRelations A).liftQ θ.liftKaehlerDifferential <| Submodule.span_le.2 <| by
    rintro _ ⟨x, hx, n, rfl⟩
    simp [hθ hx n]

/-- The induced linear map recovers the divided power derivation. -/
@[simp]
theorem IsDPDerivation.lift_kaehlerD {θ : Derivation A B M} (hθ : δ.IsDPDerivation θ) (b : B) :
    hθ.lift (δ.kaehlerD A b) = θ b :=
  θ.liftKaehlerDifferential_comp_D b

/-- Linear maps out of the divided power differentials agree if they agree on differentials. -/
@[ext]
theorem kaehlerLinearMap_ext {f g : δ.DPKaehlerDifferential A →ₗ[B] M}
    (h : ∀ b, f (δ.kaehlerD A b) = g (δ.kaehlerD A b)) : f = g :=
  Submodule.linearMap_qext _ <| Derivation.liftKaehlerDifferential_unique _ _ <|
    Derivation.ext h

variable (δ M) in
/-- **The universal property**: linear maps out of the divided power differentials are the
divided power derivations. -/
def kaehlerLinearMapEquiv :
    (δ.DPKaehlerDifferential A →ₗ[B] M) ≃ {θ : Derivation A B M // δ.IsDPDerivation θ} where
  toFun f := ⟨f.compDer (δ.kaehlerD A), (δ.isDPDerivation_kaehlerD A).compDer f⟩
  invFun θ := θ.property.lift
  left_inv f := kaehlerLinearMap_ext fun b ↦ by simp
  right_inv θ := by ext b; simp

end DividedPowers
