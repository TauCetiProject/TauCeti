/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Pair
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Splitting
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Basic

/-!
# Algebraic restriction of a real Weil homomorphism

In the application to the Galois form of an L-group, the dual group has
coordinate algebra H and ι includes its complex points in the L-group.
The restriction to ℂˣ is algebraic if it extends to the complexification
of the Deligne torus. An extension f gives a pair of commuting cocharacters.
The first is evaluated at z and the second at the conjugate of z.

See LanglandsParametersAndPacketsDictionary §3.4 and Buzzard–Gee,
Definition 2.3.1 (arXiv:1009.0785).
-/

public section

open TauCeti.ClassFieldTheory WeilGroupReal TauCeti.Cocharacter
open TauCeti.Bialgebra.TensorProduct
open scoped TensorProduct

namespace TauCeti.Langlands

variable {H G : Type*} [Semiring H] [_root_.Bialgebra ℂ H] [Monoid G]
  (f : H →ₐc[ℂ] LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ)
  (ι : WithConv (H →ₐ[ℂ] ℂ) →* G) (r : WeilGroupReal →* G)

/-- The morphism f of complex algebraic monoids extends the restriction
of r to the identity component of the real Weil group. -/
def ExtendsRealRestriction : Prop :=
  ∀ z : ℂˣ, r (includeComplex z) = ι (pairPointsHom ℂ f (z, star z))

/-- The same condition in terms of the two integral exponents of f. -/
theorem extendsRealRestriction_iff :
    ExtendsRealRestriction f ι r ↔ ∀ z : ℂˣ, r (includeComplex z) =
      ι (pointsHom ℂ (projectLeft.comp f) z) * ι (pointsHom ℂ (projectRight.comp f) (star z)) := by
  simp only [ExtendsRealRestriction, pairPointsHom_eq_mul, map_mul]

variable {f ι r}

/-- Evaluate the restriction at a real point of the Deligne torus. -/
theorem ExtendsRealRestriction.realPoint (h : ExtendsRealRestriction f ι r)
    (x : WithConv (DeligneTorus.S →ₐ[ℝ] ℝ)) :
    r (includeComplex (DeligneTorus.realPointsMulEquiv x)) =
      ι (pairPointsHom ℂ f
        (DeligneTorus.complexSplitting ℂ ((Algebra.ofId ℝ ℂ).mapValue x))) := by
  rw [DeligneTorus.complexSplitting_real]
  exact h _

/-- Transport to another parameter through compatible homomorphisms of the
ambient groups and of the dual groups. -/
theorem ExtendsRealRestriction.map (h : ExtendsRealRestriction f ι r)
    {H' G' : Type*} [Semiring H'] [_root_.Bialgebra ℂ H'] [Monoid G']
    (q : G →* G') (g : H' →ₐc[ℂ] H) (ι' : WithConv (H' →ₐ[ℂ] ℂ) →* G')
    (hq : ∀ x, q (ι x) = ι' (g.mapDomain x)) :
    ExtendsRealRestriction (f.comp g) ι' (q.comp r) := by
  intro z
  rw [MonoidHom.comp_apply, h z, pairPointsHom_comp, hq]

end TauCeti.Langlands
