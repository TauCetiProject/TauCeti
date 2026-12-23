/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.IsogenyCokernel
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.RingTheory.Filtration.Demazure.ProjectiveDimension
import TauCeti.RingTheory.WittVector.Units

/-!
# Isogeny cokernels over Witt vectors

Let `R` be a reduced commutative ring, for instance a perfect ring of characteristic `p`. Then `p`
is a nonzerodivisor of the Witt vectors `W(R)`. An *isogeny* is a map of finitely generated
projective `W(R)`-modules that becomes bijective after inverting `p`. By
`TauCeti.Module.isFPD_one_and_isTorsion'_iff_exists_isogeny`, a `W(R)`-module `Q` is the cokernel of
an isogeny exactly when every vector of `Q` is killed by a power of `p` and `Q` is `1`-fpd, that is,
has a resolution of length at most one by finitely generated projective modules.

This file shows that every `W(R)`-module with a Demazure filtration for the ideal `(p)`
(`Ideal.DemazureFiltration`) is the cokernel of an isogeny. So if a quotient `W(R)ⁿ ⧸ N` carries a
Demazure filtration, then `N` is a finite projective lattice in `W(R)[1/p]ⁿ`, by
`TauCeti.ProjectiveLattice.standardOrderIsoSubmodule`.

Cokernels of isogenies are stable under base change along `W(R) → W(R')` for reduced rings `R'`,
although this map need not be flat.

## Main results

* `TauCeti.WittVector.isFPD_one_and_isTorsion'_of_demazureFiltration`: a module with a Demazure
  filtration for `(p)` is `1`-fpd and `p`-power torsion.
* `TauCeti.WittVector.exists_isogeny_of_demazureFiltration`: such a module is the cokernel of an
  isogeny.
* `TauCeti.WittVector.isFPD_one_and_isTorsion'_baseChange`: base change of `p`-power torsion
  `1`-fpd modules along `W(R) → W(R')`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7.
-/

public section

open Function Module
open scoped nonZeroDivisors TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector TauCeti.Module

universe u

variable {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [IsReduced R]

local notation "𝕎" => WittVector p

variable {Q : Type*} [AddCommGroup Q] [Module (WittVector p R) Q]

section DemazureFiltration

variable {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  (F : (Ideal.span {(p : WittVector p R)}).DemazureFiltration μ Q)
include F

/-- A `W(R)`-module with a Demazure filtration for `(p)` has a resolution of length at most one by
finitely generated projective modules, and each of its vectors is killed by a power of `p`. -/
theorem isFPD_one_and_isTorsion'_of_demazureFiltration :
    IsFPD (𝕎 R) Q 1 ∧ Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 R)) :=
  ⟨F.isFPD_one_of_span_singleton p_mem_nonZeroDivisors_of_isReduced,
    F.isTorsion'_powers (Ideal.mem_span_singleton_self _)⟩

/-- **Modules with a Demazure filtration are isogeny cokernels.** If a `W(R)`-module `Q` carries a
Demazure filtration for `(p)`, there are finitely generated projective `W(R)`-modules `P₁`, `P₀` and
an exact sequence `P₁ → P₀ → Q → 0` whose first map becomes bijective over `A = W(R)[1/p]`. -/
theorem exists_isogeny_of_demazureFiltration (A : Type*) [CommRing A] [Algebra (𝕎 R) A]
    [IsLocalization.Away (p : 𝕎 R) A] :
    ∃ (P₁ P₀ : Type u) (_ : AddCommGroup P₁) (_ : Module (𝕎 R) P₁) (_ : AddCommGroup P₀)
      (_ : Module (𝕎 R) P₀) (f : P₁ →ₗ[𝕎 R] P₀) (g : P₀ →ₗ[𝕎 R] Q),
      (Module.Finite (𝕎 R) P₁ ∧ Module.Projective (𝕎 R) P₁) ∧
      (Module.Finite (𝕎 R) P₀ ∧ Module.Projective (𝕎 R) P₀) ∧
      Bijective (f.baseChange A) ∧ Exact f g ∧ Surjective g :=
  (isFPD_one_and_isTorsion'_iff_exists_isogeny
    (Submonoid.powers_le.mpr p_mem_nonZeroDivisors_of_isReduced) A).mp
    (isFPD_one_and_isTorsion'_of_demazureFiltration F)

end DemazureFiltration

omit [IsReduced R] in
/-- **Base change of isogeny cokernels over Witt vectors.** If the `W(R)`-module `Q` is `1`-fpd and
`p`-power torsion, so is the `W(R')`-module `W(R') ⊗ Q`, for every reduced ring `R'` and every
algebra structure of `W(R')` over `W(R)`. -/
theorem isFPD_one_and_isTorsion'_baseChange (h : IsFPD (𝕎 R) Q 1)
    (hQ : Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 R))) (R' : Type*) [CommRing R']
    [IsReduced R'] [Algebra (𝕎 R) (𝕎 R')] :
    IsFPD (𝕎 R') (𝕎 R' ⊗[𝕎 R] Q) 1 ∧
      Module.IsTorsion' (𝕎 R' ⊗[𝕎 R] Q) (Submonoid.powers (p : 𝕎 R')) := by
  have hp : Algebra.algebraMapSubmonoid (𝕎 R') (Submonoid.powers (p : 𝕎 R)) =
      Submonoid.powers (p : 𝕎 R') := by
    rw [Algebra.algebraMapSubmonoid_powers, map_natCast]
  rw [← hp]
  refine TauCeti.Module.isFPD_one_and_isTorsion'_baseChange h hQ (𝕎 R') ?_
  rw [hp, Submonoid.powers_le]
  exact p_mem_nonZeroDivisors_of_isReduced

end TauCeti.WittVector
