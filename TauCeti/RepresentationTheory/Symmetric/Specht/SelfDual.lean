/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.BaseChange
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Self-duality of the Specht modules

The Specht module `S^μ` sits inside the Young permutation module `M^μ`, which carries the tabloid
form `TauCeti.tabloidForm`: the symmetric form for which the tabloids are orthonormal.  The
symmetric group permutes the tabloids, so the form is invariant, and so is its restriction to
`S^μ` (`TauCeti.spechtModuleForm`).  Over a field, `v ↦ B(v, ·)` identifies `S^μ` with its
contragredient, the dual space on which `σ` acts by `φ ↦ φ ∘ σ⁻¹`, exactly when the radical
`S^μ ∩ (S^μ)^⊥` of this restriction is zero.

Over an ordered commutative ring the tabloid form is positive definite, so its restriction has
zero radical.  Over a field it also suffices that `n!` be nonzero (see
`TauCeti.spechtFormRadical_eq_bot_of_natCast_factorial_ne_zero` in `Specht.FormRadical`), but
this is not necessary: for `μ = (2,1)` the Gram matrix on the standard polytabloids has
determinant `3`, so the form gives a duality in characteristic two but not in characteristic three.

Over a field `R` a nondegenerate form on `S^μ` is a perfect pairing.  Extending scalars to any
commutative `R`-algebra `K` preserves this perfect pairing and its invariance, giving a
`K`-bilinear self-duality of `K ⊗_R S^μ` (`TauCeti.spechtModuleBaseChangeEquivDual`).  It is
`a * b * B(v, w)` on pure tensors `a ⊗ v` and `b ⊗ w`.  With `R = ℚ` and `K = ℂ` the base-changed
module is the complex Specht module `TauCeti.spechtModuleℂ`, and the duality is complex-bilinear
rather than Hermitian.

## Main definitions

* `TauCeti.spechtModuleForm`: the restriction of the tabloid form to the Specht module.
* `TauCeti.spechtFormRadical`: the radical of that form, as a subrepresentation.
* `TauCeti.spechtModuleEquivDual`: over a field where the radical is zero, the isomorphism
  of the Specht module with its dual representation given by that form.
* `TauCeti.spechtModuleBaseChangeEquivDual`: its scalar extension to `K`.

## Main results

* `TauCeti.isSymm_spechtModuleForm` and `TauCeti.isInvariantForm_spechtModuleForm`: the
  restricted tabloid form is symmetric and invariant.
* `TauCeti.nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot`: the restricted form
  is nondegenerate exactly when its radical is zero.
* `TauCeti.nondegenerate_spechtModuleForm` and `TauCeti.spechtFormRadical_eq_bot`: this holds
  over an ordered commutative ring, such as `ℤ` or `ℚ`.
* `TauCeti.spechtModuleBaseChangeEquivDual_tmul`: the scalar-extended duality is the base change
  of the duality over `R`.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 4, where
  the tabloid form is restricted to `S^μ`, and Chapter 8, where the dual of a Specht module is
  compared with a Specht module.
-/

public section

namespace TauCeti

open _root_.LinearMap (BilinForm)

variable {n : ℕ}

section CommRing

variable {R : Type*} [CommRing R]

/-- The **form on the Specht module** `S^μ`: the restriction of the tabloid form of `M^μ` to the
span of the polytabloids. -/
noncomputable def spechtModuleForm (μ : n.Partition) : BilinForm R (spechtModule (R := R) μ) :=
  (tabloidForm (shapePartition (YoungDiagram.ofPartition μ))).restrict
    (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition μ)).toSubmodule

/-- The form on the Specht module is the tabloid form of the ambient Young permutation module. -/
@[simp]
theorem spechtModuleForm_apply (μ : n.Partition) (v w : spechtModule (R := R) μ) :
    spechtModuleForm μ v w =
      tabloidForm (R := R) (shapePartition (YoungDiagram.ofPartition μ))
        (v : MonoidAlgebra R _) (w : MonoidAlgebra R _) := (rfl)

/-- The form on the Specht module is symmetric. -/
theorem isSymm_spechtModuleForm (μ : n.Partition) : (spechtModuleForm (R := R) μ).IsSymm :=
  permutationForm_isSymm.restrict _

/-- **The form on the Specht module is invariant** under the symmetric group, because the
symmetric group permutes the tabloids. -/
theorem isInvariantForm_spechtModuleForm (μ : n.Partition) :
    Representation.IsInvariantForm (spechtModule (R := R) μ).ρ (spechtModuleForm μ) :=
  ((Representation.isInvariantForm_iff.mpr fun σ v w => tabloidForm_invariant _ σ v w).restrict
    _).comp _

/-- **The form radical** of `S^μ`: the subrepresentation of vectors orthogonal to all of `S^μ`.
Its body is exposed so that `TauCeti.jamesModule` is definitionally the quotient used by
`TauCeti.Representation.IsInvariantForm.quotientForm`. -/
@[expose] noncomputable def spechtFormRadical (μ : n.Partition) :
    Subrepresentation (spechtModule (R := R) μ).ρ :=
  (isInvariantForm_spechtModuleForm μ).kerSubrepresentation

/-- The form radical carries the kernel of the form on the Specht module. -/
@[simp]
theorem toSubmodule_spechtFormRadical (μ : n.Partition) :
    (spechtFormRadical (R := R) μ).toSubmodule = LinearMap.ker (spechtModuleForm (R := R) μ) :=
  Representation.IsInvariantForm.toSubmodule_kerSubrepresentation _

/-- The symmetric form on the Specht module is nondegenerate exactly when its radical is zero. -/
theorem nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot (μ : n.Partition) :
    (spechtModuleForm (R := R) μ).Nondegenerate ↔ spechtFormRadical (R := R) μ = ⊥ := by
  rw [← Subrepresentation.toSubmodule_inj, toSubmodule_spechtFormRadical,
    Subrepresentation.toSubmodule_bot]
  have hs := LinearMap.BilinForm.isSymm_iff.mp (isSymm_spechtModuleForm (R := R) μ)
  exact hs.isRefl.nondegenerate_iff_separatingLeft.trans LinearMap.separatingLeft_iff_ker_eq_bot

end CommRing

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Over an ordered commutative ring the form on the Specht module is nondegenerate**, since the
tabloid form is positive definite. -/
theorem nondegenerate_spechtModuleForm (μ : n.Partition) :
    (spechtModuleForm (R := R) μ).Nondegenerate :=
  permutationForm_restrict_nondegenerate _

/-- Over a linearly and strictly ordered commutative ring, such as `ℤ` or `ℚ`, the form radical is
zero. -/
@[simp]
theorem spechtFormRadical_eq_bot (μ : n.Partition) : spechtFormRadical (R := R) μ = ⊥ :=
  (nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot μ).mp
    (nondegenerate_spechtModuleForm μ)

end Ordered

section Field

variable {R : Type*} [Field R] {μ : n.Partition}

/-- **Specht self-duality.** When the form radical is zero, `v ↦ B(v, ·)` identifies `S^μ` with
its contragredient. Over an ordered field one can take `h := spechtFormRadical_eq_bot μ`. -/
noncomputable def spechtModuleEquivDual (h : spechtFormRadical (R := R) μ = ⊥) :
    _root_.Representation.Equiv (spechtModule (R := R) μ).ρ
      (_root_.Representation.dual (spechtModule (R := R) μ).ρ) :=
  (isInvariantForm_spechtModuleForm μ).equivDual
    ((nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot μ).mpr h)

/-- The Specht self-duality sends `v` to the functional `w ↦ B(v, w)`. -/
@[simp]
theorem spechtModuleEquivDual_apply (h : spechtFormRadical (R := R) μ = ⊥)
    (v w : spechtModule (R := R) μ) :
    spechtModuleEquivDual h v w = spechtModuleForm μ v w :=
  Representation.IsInvariantForm.equivDual_apply _ _ v w

variable (K : Type*) [CommSemiring K] [Algebra R K]

/-- **Specht self-duality after extending scalars** from a field `R` to a commutative `R`-algebra
`K`. When the form radical over `R` is zero, the extended pairing identifies `K ⊗_R S^μ` with its
dual representation over `K`. -/
noncomputable def spechtModuleBaseChangeEquivDual (h : spechtFormRadical (R := R) μ = ⊥) :
    _root_.Representation.Equiv (_root_.Representation.baseChange K (spechtModule (R := R) μ).ρ)
      (_root_.Representation.baseChange K (spechtModule (R := R) μ).ρ).dual :=
  have hB := (nondegenerate_spechtModuleForm_iff_spechtFormRadical_eq_bot μ).mpr h
  have : (spechtModuleForm (R := R) μ).IsPerfPair :=
    .of_injective hB.1.injective hB.2.flip_injective
  have hinv := (isInvariantForm_spechtModuleForm (R := R) μ).baseChange (A := K)
  .mk ((spechtModuleForm (R := R) μ).baseChange K).toPerfPair fun σ ↦
    LinearMap.ext fun v ↦ (hinv.dual_apply σ v).symm

/-- **The scalar-extended self-duality is the base change of the self-duality over `R`**: on pure
tensors it pairs `a ⊗ v` with `b ⊗ w` to `a * b * B(v, w)`. -/
@[simp]
theorem spechtModuleBaseChangeEquivDual_tmul (h : spechtFormRadical (R := R) μ = ⊥)
    (a b : K) (v w : spechtModule (R := R) μ) :
    spechtModuleBaseChangeEquivDual K h (a ⊗ₜ v) (b ⊗ₜ w) =
      a * b * algebraMap R K (spechtModuleForm μ v w) := by
  rw [spechtModuleBaseChangeEquivDual, _root_.Representation.Equiv.mk_apply,
    LinearMap.toPerfPair_apply, LinearMap.BilinForm.baseChange_eq_baseChangePairing,
    LinearMap.baseChangePairing_tmul_tmul]

end Field

end TauCeti
