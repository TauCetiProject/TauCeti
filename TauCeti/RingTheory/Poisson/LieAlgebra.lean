/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Derivation.Action
public import TauCeti.RingTheory.Poisson.Basic

/-!
# The Lie algebra of a Poisson bracket

A Poisson bracket `π` on a commutative `R`-algebra `A` makes `A` a Lie algebra over `R` with Lie
bracket `⁅a, b⁆ = {a, b}`, which acts on `A` by derivations of the product: `A` with its product and
this Lie bracket is a Poisson algebra. As `A` can carry several Poisson brackets, this structure
lives on a type synonym `TauCeti.PoissonBracket.PoissonAlgebra π` of `A`, identified with `A` by
`TauCeti.PoissonBracket.toPoissonAlgebra`.

## Main definitions

* `TauCeti.PoissonBracket.PoissonAlgebra π`: the algebra `A` with the Lie bracket `π`, with the
  instances `CommRing`, `Algebra R`, `LieRing`, `LieAlgebra R` and, for the Leibniz rule,
  `TauCeti.IsDerivationAction`.
* `TauCeti.PoissonBracket.toPoissonAlgebra`: the identification of `A` with `π.PoissonAlgebra`.
-/

public section

namespace TauCeti.PoissonBracket

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (π : PoissonBracket R A)

/-- The **Poisson algebra** of a Poisson bracket `π` on `A`: a type synonym of `A` whose Lie bracket
is `π`. -/
@[expose] def PoissonAlgebra (_π : PoissonBracket R A) : Type _ := A

instance : CommRing π.PoissonAlgebra := inferInstanceAs (CommRing A)

instance : Algebra R π.PoissonAlgebra := inferInstanceAs (Algebra R A)

/-- The identification of `A` with the Poisson algebra of `π`. -/
def toPoissonAlgebra : A ≃ₐ[R] π.PoissonAlgebra := AlgEquiv.refl

instance : Bracket π.PoissonAlgebra π.PoissonAlgebra where
  bracket a b := π.toPoissonAlgebra (π (π.toPoissonAlgebra.symm a) (π.toPoissonAlgebra.symm b))

/-- The Lie bracket of the Poisson algebra of `π` is `π`. -/
@[simp]
theorem toPoissonAlgebra_lie_toPoissonAlgebra (a b : A) :
    ⁅π.toPoissonAlgebra a, π.toPoissonAlgebra b⁆ = π.toPoissonAlgebra (π a b) :=
  (rfl)

/-- The Lie bracket of the Poisson algebra of `π`, read in `A`, is `π`. -/
@[simp]
theorem toPoissonAlgebra_symm_lie (a b : π.PoissonAlgebra) :
    π.toPoissonAlgebra.symm ⁅a, b⁆ = π (π.toPoissonAlgebra.symm a) (π.toPoissonAlgebra.symm b) :=
  (rfl)

instance : LieRing π.PoissonAlgebra where
  add_lie a b c := π.toPoissonAlgebra.symm.injective <| by simp
  lie_add a b c := π.toPoissonAlgebra.symm.injective <| by simp
  lie_self a := π.toPoissonAlgebra.symm.injective <| by simp
  -- The Jacobi identity: the Hamiltonian derivation of `{a, b}` is the commutator of those of `a`
  -- and `b`.
  leibniz_lie a b c := π.toPoissonAlgebra.symm.injective <| by
    simp [π.map_apply, Derivation.commutator_apply]

instance : LieAlgebra R π.PoissonAlgebra where
  lie_smul t a b := π.toPoissonAlgebra.symm.injective <| by simp

/-- **The Leibniz rule.** The Lie bracket of the Poisson algebra of `π` acts by derivations of its
product. -/
instance : IsDerivationAction π.PoissonAlgebra π.PoissonAlgebra where
  lie_mul a b c := π.toPoissonAlgebra.symm.injective <| by
    simp [smul_eq_mul, mul_comm]

end TauCeti.PoissonBracket
