/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Pair
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic

/-!
# Algebraic restriction of a real Weil homomorphism

Use the semidirect product model of the Galois form of an L-group.
The formulas only use the convolution group of algebra maps from a Hopf
algebra to ℂ and hold even for noncommutative Hopf algebras over a
commutative semiring. In the application `H` is the commutative coordinate
ring of the dual group over `k`.
A morphism from the complexification of the Deligne torus to the complex
dual group extends the restriction to ℂˣ if its values at `(z, star z)`
agree with the Weil homomorphism under the canonical inclusion. In
particular, the values of the restriction lie in the dual group.

See K. Buzzard and T. Gee, *The conjectural connections between automorphic
representations and Galois representations*, Definition 2.3.1 (arXiv:1009.0785).
-/

public section

noncomputable section

open TauCeti.ClassFieldTheory WeilGroupReal TauCeti.Cocharacter
open TauCeti.Bialgebra.TensorProduct
open scoped SemidirectProduct TensorProduct

namespace TauCeti.Langlands

variable {k H Γ : Type*} [CommSemiring k] [Algebra k ℂ] [Semiring H] [HopfAlgebra k H]
  [Group Γ] (μ : Γ →* MulAut (WithConv (H →ₐ[k] ℂ)))

/-- View a complex point of the base-changed dual group in the semidirect product
by forgetting the base change and including the first factor. -/
def complexDualInclusion :
    WithConv (ℂ ⊗[k] H →ₐ[ℂ] ℂ) →* WithConv (H →ₐ[k] ℂ) ⋊[μ] Γ :=
  SemidirectProduct.inl.comp
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := ℂ) (A := H) (R := ℂ)).symm.toMonoidHom

@[simp]
theorem complexDualInclusion_left (x) :
    (complexDualInclusion μ x).left =
      (AlgHom.baseChangePointsMulEquiv (k := k) (K := ℂ) (A := H) (R := ℂ)).symm x := by
  rfl

@[simp] theorem complexDualInclusion_right (x) : (complexDualInclusion μ x).right = 1 := by
  rfl

theorem complexDualInclusion_injective : Function.Injective (complexDualInclusion μ) := by
  intro x y h
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := ℂ) (A := H) (R := ℂ)).symm.injective
  simpa only [complexDualInclusion_left] using congrArg SemidirectProduct.left h

variable {μ} (f : ℂ ⊗[k] H →ₐc[ℂ] LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ)
  (r : WeilGroupReal →* WithConv (H →ₐ[k] ℂ) ⋊[μ] Γ)

/-- The morphism represented by `f` extends the restriction of `r` to ℂˣ.
We test this on the real points of the Deligne torus. For each `z : ℂˣ`,
evaluate `f` at `(z, star z)` in split coordinates, with `z` first and its
complex conjugate second. The image under `complexDualInclusion` must equal
`r (includeComplex z)`. -/
def ExtendsRealRestriction : Prop :=
  ∀ z : ℂˣ, r (includeComplex z) = complexDualInclusion μ (pairPointsHom ℂ f (z, star z))

theorem extendsRealRestriction_def :
    ExtendsRealRestriction f r ↔ ∀ z : ℂˣ,
      r (includeComplex z) = complexDualInclusion μ (pairPointsHom ℂ f (z, star z)) :=
  Iff.rfl

/-- The same condition in terms of the two integral exponents of `f`. -/
theorem extendsRealRestriction_iff :
    ExtendsRealRestriction f r ↔ ∀ z : ℂˣ, r (includeComplex z) =
      complexDualInclusion μ (pointsHom ℂ (projectLeft.comp f) z) *
        complexDualInclusion μ (pointsHom ℂ (projectRight.comp f) (star z)) := by
  simp only [extendsRealRestriction_def, pairPointsHom_eq_mul, map_mul]

variable {f r}

theorem ExtendsRealRestriction.apply_includeComplex (h : ExtendsRealRestriction f r) (z : ℂˣ) :
    r (includeComplex z) = complexDualInclusion μ (pairPointsHom ℂ f (z, star z)) :=
  h z

/-- Evaluate the restriction at a real point of the Deligne torus. -/
theorem ExtendsRealRestriction.apply_includeComplex_realPointsMulEquiv
    (h : ExtendsRealRestriction f r) (x : WithConv (DeligneTorus.S →ₐ[ℝ] ℝ)) :
    r (includeComplex (DeligneTorus.realPointsMulEquiv x)) =
      complexDualInclusion μ (pairPointsHom ℂ f
        (DeligneTorus.complexSplitting ℂ ((Algebra.ofId ℝ ℂ).mapValue x))) := by
  rw [DeligneTorus.complexSplitting_real]
  exact h _

/-- Transport the restriction equation through a homomorphism whose action
on the first factor is induced by the bialgebra morphism `g`. -/
theorem ExtendsRealRestriction.map (h : ExtendsRealRestriction f r)
    {H' Γ' : Type*} [Semiring H'] [HopfAlgebra k H'] [Group Γ']
    {μ' : Γ' →* MulAut (WithConv (H' →ₐ[k] ℂ))}
    (q : WithConv (H →ₐ[k] ℂ) ⋊[μ] Γ →* WithConv (H' →ₐ[k] ℂ) ⋊[μ'] Γ')
    (g : ℂ ⊗[k] H' →ₐc[ℂ] ℂ ⊗[k] H)
    (hq : ∀ x, q (complexDualInclusion μ x) = complexDualInclusion μ' (g.mapDomain x)) :
    ExtendsRealRestriction (f.comp g) (q.comp r) := by
  intro z
  rw [MonoidHom.comp_apply, h z, pairPointsHom_comp, hq]

end TauCeti.Langlands
