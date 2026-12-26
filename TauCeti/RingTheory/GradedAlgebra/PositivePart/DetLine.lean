/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.PositivePart.BaseChange

/-!
# Determinant lines of the homogeneous indecomposables

For a `ℤ`-graded algebra `A`, the degree-`p` indecomposables `Qᵖ(A)` are the degree-`p` part of
`A⁺ ⧸ A⁺ · A⁺` (`TauCeti.Indecomposables.homogeneousSubmodule`): for `p > 0` this is `Aᵖ`
modulo the span of the products `Aⁱ · Aʲ` with `i, j > 0` and `i + j = p`, and for `p ≤ 0` it is
zero. Their determinant line is the top exterior power
`det Qᵖ(A) = ⋀^{dim Qᵖ(A)} Qᵖ(A)` (`TauCeti.detLine`) of this quotient itself, not of a
complement of the decomposables nor of all of `Aᵖ`: for the exterior algebra `Λ(x₃, x₅)` the
degree-`8` part is spanned by `x₃x₅`, but `Q⁸ = 0` and its determinant line is the scalars.
A graded algebra map `f : A → B` with `dim Qᵖ(A) = dim Qᵖ(B)` acts on these lines by the
exterior-power functor applied to the induced map `Qᵖ(f)`
(`LinearMap.detLineMap (TauCeti.Indecomposables.homogeneousMap f p)`), with no scalar chosen.

Borel compares the cohomology of the compact dual of a symmetric space with that of an arithmetic
group through invariant forms, and measures the comparison by the scalar by which it maps the
rational determinant line of the degree-`q` indecomposables of one onto that of the other. This
needs the rational line to realify and complexify to the line of the scalar-extended
indecomposables. This file provides that identification: for a commutative `R`-algebra `S`,
`S ⊗[R] det Qᵖ(A) ≃ det Qᵖ(S ⊗[R] A)`
(`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv`), sending
`s ⊗ ([a₁] ∧ ⋯ ∧ [aₙ])` to `s • [1 ⊗ a₁] ∧ ⋯ ∧ [1 ⊗ aₙ]`
(`LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti`). When `Qᵖ(A) = 0`, in particular in
every degree `p ≤ 0` (`TauCeti.Indecomposables.homogeneousSubmodule_eq_bot`), both lines
are the scalars and the identification sends the empty generator `1 ⊗ 1` to the empty generator
`1` (`LinearEquiv.detLineEquivOfFinrankEqZero_detLineBaseChange_tmul`).

## Main definitions

* `TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv`: the isomorphism
  `S ⊗[R] det Qᵖ(A) ≃ det Qᵖ(S ⊗[R] A)`, an instance of `LinearEquiv.detLineBaseChange`, whose
  lemmas give its values.

## References

* A. Borel, *Cohomologie de sous-groupes discrets et représentations de groupes semi-simples*,
  Astérisque 32–33 (1976), 73–112.
* A. Borel, *Cohomologie de SLₙ et valeurs de fonctions zeta aux points entiers*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 4 (1977), 613–636, §1.3 and §6.1.
-/

public section

noncomputable section

open Module TensorProduct

namespace TauCeti.Indecomposables

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
  [GradedAlgebra 𝒜]

variable (S : Type*) [CommRing S] [Algebra R S] [StrongRankCondition R] [StrongRankCondition S]

/-- **The determinant line of the degree-`p` indecomposables commutes with extension of
scalars**: for a commutative `R`-algebra `S` and `Qᵖ(A)` free over `R` (for instance `R` a field),
the isomorphism `S ⊗[R] det Qᵖ(A) ≃ det Qᵖ(S ⊗[R] A)` sending `s ⊗ ([a₁] ∧ ⋯ ∧ [aₙ])` to
`s • [1 ⊗ a₁] ∧ ⋯ ∧ [1 ⊗ aₙ]`. It is the base change of determinant lines along
`S ⊗[R] Qᵖ(A) ≃ Qᵖ(S ⊗[R] A)` (`TauCeti.Indecomposables.homogeneousBaseChangeEquiv`), in the form
`LinearEquiv.detLineBaseChange`, so its values on exterior products and in dimension zero are
`LinearEquiv.detLineBaseChange_tmul_ιMulti`,
`LinearEquiv.coe_detLineBaseChange_tmul_of_coe_eq_ιMulti` and
`LinearEquiv.detLineEquivOfFinrankEqZero_detLineBaseChange_tmul`. -/
abbrev homogeneousDetLineBaseChangeEquiv (p : ℤ) [Module.Free R (homogeneousSubmodule 𝒜 p)] :
    S ⊗[R] detLine R (homogeneousSubmodule 𝒜 p) ≃ₗ[S]
      detLine S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p) :=
  (homogeneousBaseChangeEquiv (𝒜 := 𝒜) S p).detLineBaseChange

end TauCeti.Indecomposables
