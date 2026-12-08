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
`s ⊗ ([a₁] ∧ ⋯ ∧ [aₙ])` to `s • [1 ⊗ a₁] ∧ ⋯ ∧ [1 ⊗ aₙ]`. When `Qᵖ(A) = 0`, in particular in
every degree `p ≤ 0` (`TauCeti.Indecomposables.finrank_homogeneousSubmodule_of_nonpos`), both lines
are the scalars and the identification sends the empty generator `1 ⊗ 1` to the empty generator
`1`.

## Main definitions

* `TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv`: the isomorphism
  `S ⊗[R] det Qᵖ(A) ≃ det Qᵖ(S ⊗[R] A)`.

## Main results

* `TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv_tmul_ιMulti`,
  `TauCeti.Indecomposables.coe_homogeneousDetLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti`: the value
  of the base-change isomorphism on exterior products of classes.
* `TauCeti.Indecomposables.detLineEquivOfFinrankEqZero_homogeneousDetLineBaseChangeEquiv_tmul`:
  in dimension zero it preserves the empty generator.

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
`s • [1 ⊗ a₁] ∧ ⋯ ∧ [1 ⊗ aₙ]`
(`TauCeti.Indecomposables.coe_homogeneousDetLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti`). It is
the extension of scalars of determinant lines `TauCeti.detLineBaseChangeEquiv` followed by the
map of determinant lines induced by `S ⊗[R] Qᵖ(A) ≃ Qᵖ(S ⊗[R] A)`
(`TauCeti.Indecomposables.homogeneousBaseChangeEquiv`). -/
def homogeneousDetLineBaseChangeEquiv (p : ℤ) [Module.Free R (homogeneousSubmodule 𝒜 p)] :
    S ⊗[R] detLine R (homogeneousSubmodule 𝒜 p) ≃ₗ[S]
      detLine S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p) :=
  (detLineBaseChangeEquiv S _).trans (homogeneousBaseChangeEquiv S p).detLineCongr

variable {S}

/-- `TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv` sends `s ⊗ (x₁ ∧ ⋯ ∧ xₙ)` to
`s • y₁ ∧ ⋯ ∧ yₙ`, where `yᵢ` is the image of `1 ⊗ xᵢ` under `S ⊗[R] Qᵖ(A) ≃ Qᵖ(S ⊗[R] A)`. -/
@[simp]
theorem homogeneousDetLineBaseChangeEquiv_tmul_ιMulti {p : ℤ}
    [Module.Free R (homogeneousSubmodule 𝒜 p)] (s : S)
    (v : Fin (finrank R (homogeneousSubmodule 𝒜 p)) → homogeneousSubmodule 𝒜 p) :
    homogeneousDetLineBaseChangeEquiv (𝒜 := 𝒜) S p (s ⊗ₜ[R] exteriorPower.ιMulti R _ v) =
      s • exteriorPower.ιMulti S _
        ((fun i => homogeneousBaseChangeEquiv S p ((1 : S) ⊗ₜ[R] v i)) ∘
          Fin.cast
            ((homogeneousBaseChangeEquiv S p).finrank_eq.symm.trans finrank_baseChange)) := by
  rw [homogeneousDetLineBaseChangeEquiv, LinearEquiv.trans_apply,
    detLineBaseChangeEquiv_tmul_ιMulti, map_smul, LinearEquiv.detLineCongr_ιMulti]
  simp only [Function.comp_def, Fin.cast_cast]

/-- `TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv` sends `s ⊗ (x₁ ∧ ⋯ ∧ xₙ)` to
`s • y₁ ∧ ⋯ ∧ yₙ`, where `yᵢ` is the image of `1 ⊗ xᵢ` under
`S ⊗[R] Qᵖ(A) ≃ Qᵖ(S ⊗[R] A)`; on classes, `[a] ↦ [1 ⊗ a]`. The element of the determinant line is
given in the exterior algebra, as an exterior product indexed by any `Fin n`. -/
theorem coe_homogeneousDetLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti {p : ℤ}
    [Module.Free R (homogeneousSubmodule 𝒜 p)] (s : S)
    {x : detLine R (homogeneousSubmodule 𝒜 p)} {n : ℕ} {v : Fin n → homogeneousSubmodule 𝒜 p}
    (hx : (x : ExteriorAlgebra R (homogeneousSubmodule 𝒜 p)) = ExteriorAlgebra.ιMulti R n v) :
    (homogeneousDetLineBaseChangeEquiv (𝒜 := 𝒜) S p (s ⊗ₜ[R] x) :
        ExteriorAlgebra S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p)) =
      s • ExteriorAlgebra.ιMulti S n fun i =>
        homogeneousBaseChangeEquiv S p ((1 : S) ⊗ₜ[R] v i) := by
  rw [homogeneousDetLineBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_detLineCongr,
    coe_detLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti s hx, map_smul,
    ExteriorAlgebra.map_apply_ιMulti, LinearEquiv.coe_toLinearMap, Function.comp_def]

/-- **Extension of scalars preserves the empty generator**: when `Qᵖ(A) = 0`, so that both
determinant lines are identified with the scalars by `TauCeti.detLineEquivOfFinrankEqZero`,
`TauCeti.Indecomposables.homogeneousDetLineBaseChangeEquiv` is `s ⊗ r ↦ s * r`; in particular it
sends `1 ⊗ 1` to `1`. -/
theorem detLineEquivOfFinrankEqZero_homogeneousDetLineBaseChangeEquiv_tmul {p : ℤ}
    [Module.Free R (homogeneousSubmodule 𝒜 p)] (h : finrank R (homogeneousSubmodule 𝒜 p) = 0)
    (h' : finrank S (homogeneousSubmodule (fun p => (𝒜 p).baseChange S) p) = 0) (s : S)
    (x : detLine R (homogeneousSubmodule 𝒜 p)) :
    detLineEquivOfFinrankEqZero h' (homogeneousDetLineBaseChangeEquiv (𝒜 := 𝒜) S p (s ⊗ₜ[R] x)) =
      s * algebraMap R S (detLineEquivOfFinrankEqZero h x) := by
  have h₀ : finrank S (S ⊗[R] homogeneousSubmodule 𝒜 p) = 0 := finrank_baseChange.trans h
  have key := LinearMap.detLineEquivOfFinrankEqZero_detLineMap
    (homogeneousBaseChangeEquiv S p).toLinearMap (homogeneousBaseChangeEquiv S p).finrank_eq h₀ h'
    (detLineBaseChangeEquiv S _ (s ⊗ₜ[R] x))
  rw [LinearEquiv.detLineMap_toLinearMap, LinearEquiv.coe_toLinearMap] at key
  rw [homogeneousDetLineBaseChangeEquiv, LinearEquiv.trans_apply, key,
    detLineEquivOfFinrankEqZero_detLineBaseChangeEquiv_tmul h h₀]

end TauCeti.Indecomposables
