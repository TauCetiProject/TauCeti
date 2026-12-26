/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Linear functionals vanishing on an ideal

Let `A` be a commutative algebra over `R` and `J` an ideal of `A`. The `R`-linear functionals on
`A` vanishing on `J` are the functionals on the quotient `A ⧸ J`. If this quotient is a
projective `R`-module, as it is over a field, its functionals separate its elements, so the
elements of `A` killed by all the functionals vanishing on `J` are exactly those of `J`. This is
`Submodule.dualAnnihilator_dualCoannihilator_eq_of_projective_quotient` for `J` regarded as an
`R`-submodule of `A`.

Applied to the powers of `J`: a functional vanishing on `J ^ (n + 1)` is a distribution of order
at most `n` supported at `J`, and `A ⧸ J ^ (n + 1)` is the algebra of jets of order `n`. If these
algebras are projective `R`-modules for every `n`, the elements killed by every functional
vanishing on some power of `J` are those of `⋂ n, J ^ n`: the functions all of whose jets at `J`
vanish. The ideal of a point of the spectrum of `A` and the augmentation ideal of a bialgebra are
the cases used for the distributions of a group scheme.

## Main results

* `Ideal.forall_dual_apply_eq_zero_iff_mem`: the elements killed by the functionals vanishing on
  an ideal with projective quotient are the elements of the ideal.
* `Ideal.forall_dual_apply_eq_zero_iff_mem_iInf_pow`: the elements killed by the functionals
  vanishing on some power of `J` are the elements of `⋂ n, J ^ n`.
-/

public section

namespace Ideal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An element of an algebra lies in an ideal whose quotient is a projective module over the
ground ring exactly when every linear functional vanishing on the ideal kills it. -/
theorem forall_dual_apply_eq_zero_iff_mem (J : Ideal A) [Module.Projective R (A ⧸ J)] {a : A} :
    (∀ φ : Module.Dual R A, (∀ x ∈ J, φ x = 0) → φ a = 0) ↔ a ∈ J := by
  have : Module.Projective R (A ⧸ J.restrictScalars R) :=
    .of_equiv (Submodule.Quotient.restrictScalarsEquiv R J).symm
  rw [← Submodule.restrictScalars_mem R J,
    ← (J.restrictScalars R).dualAnnihilator_dualCoannihilator_eq_of_projective_quotient]
  simp only [Submodule.mem_dualCoannihilator, Submodule.mem_dualAnnihilator,
    Submodule.restrictScalars_mem]

/-- An element of an algebra is killed by every linear functional vanishing on some power of an
ideal `J` exactly when it lies in every power of `J`, provided the algebras of jets
`A ⧸ J ^ (n + 1)` are projective modules over the ground ring. -/
theorem forall_dual_apply_eq_zero_iff_mem_iInf_pow (J : Ideal A)
    [∀ n, Module.Projective R (A ⧸ J ^ (n + 1))] {a : A} :
    (∀ φ : Module.Dual R A, (∃ n, ∀ x ∈ J ^ (n + 1), φ x = 0) → φ a = 0) ↔ a ∈ ⨅ n, J ^ n := by
  rw [Ideal.mem_iInf]
  refine ⟨fun h n ↦ Ideal.pow_le_pow_right n.le_succ
    ((J ^ (n + 1)).forall_dual_apply_eq_zero_iff_mem.1 fun φ hφ ↦ h φ ⟨n, hφ⟩), ?_⟩
  rintro h φ ⟨n, hφ⟩
  exact hφ a (h (n + 1))

end Ideal
