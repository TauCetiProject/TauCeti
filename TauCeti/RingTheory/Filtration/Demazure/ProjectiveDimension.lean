/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
public import TauCeti.RingTheory.Filtration.Demazure
import TauCeti.Algebra.Module.PseudoCoherent.RegularSequence
import TauCeti.Algebra.Regular.SMul

/-!
# Projective dimension of modules with a Demazure filtration

Let `I` be an ideal of a commutative ring `A` such that `A ⧸ I` is `m`-fpd over `A`, that is, has a
resolution of length at most `m` by finitely generated projective `A`-modules
(`TauCeti.Module.IsFPD`). If an `A`-module `M` carries a Demazure filtration for `I`, of any type,
then its graded pieces, its steps `N i` and `M` itself are `m`-fpd. No hypothesis on `M` other than
the filtration is needed.

The case of interest is `I = (π)` for a nonzerodivisor `π`, where `m = 1`. Then every vector of `M`
is moreover killed by a power of `π`
(`Ideal.DemazureFiltration.isFPD_one_and_isTorsion'_of_span_singleton`). By
`TauCeti.Module.isFPD_one_and_isTorsion'_iff_exists_isogeny`, this says that `M` is the cokernel of
an isogeny, a map of finitely generated projective `A`-modules that becomes bijective after
inverting `π`.

## Main results

* `Ideal.DemazureFiltration.isFPD_gradedPiece`, `Ideal.DemazureFiltration.isFPD_N`,
  `Ideal.DemazureFiltration.isFPD`: the graded pieces, the steps and the module are `m`-fpd.
* `Ideal.DemazureFiltration.isFPD_one_of_span_singleton`: the case `I = (π)`, `m = 1`.
* `Ideal.DemazureFiltration.isFPD_one_and_isTorsion'_of_span_singleton`: for `I = (π)`, the module
  is `1`-fpd and torsion for the powers of `π`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7.
-/

public section

open Module TauCeti.Module
open scoped TensorProduct

namespace Ideal.DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*} [Fintype ι] {μ : ι → ℕ}
  {M : Type*} [AddCommGroup M] [Module A M]

variable (F : I.DemazureFiltration μ M) {m : ℕ} (hI : IsFPD A (A ⧸ I) m)
include hI

/-- If `A ⧸ I` is `m`-fpd over `A`, so are the graded pieces of a Demazure filtration, which are
finitely generated and projective over `A ⧸ I`. -/
theorem isFPD_gradedPiece (i : ℕ) : IsFPD A (F.GradedPiece i) m := by
  have := F.finite_gr i
  have := F.projective_gr i
  have h : IsFPD A ((A ⧸ I) ⊗[A] F.GradedPiece i) (0 + m) := .trans .of_projective hI
  rw [zero_add] at h
  exact h.of_equiv (TensorProduct.quotTensorEquivQuotSMul _ I ≪≫ₗ
    Submodule.quotEquivOfEqBot _ (F.smul_top_gr_eq_bot i))

/-- If `A ⧸ I` is `m`-fpd over `A`, so are the steps of a Demazure filtration. -/
theorem isFPD_N (i : ℕ) : IsFPD A (F.N i) m := by
  suffices h : ∀ k i, Finset.univ.sup μ ≤ i + k → IsFPD A (F.N i) m from
    h _ i (Nat.le_add_left _ _)
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [F.N_eq_bot_of_forall_le i fun j ↦ (Finset.le_sup (Finset.mem_univ j)).trans hi]
    exact IsFPD.of_projective.mono m.zero_le
  | succ k ih =>
    intro i hi
    -- `N i` is an extension of the graded piece `N i ⧸ N (i + 1)` by `N (i + 1)`.
    refine .extension (Submodule.inclusion_injective (F.mono i)) ?_ (Submodule.mkQ_surjective _)
      (ih (i + 1) (by lia)) (F.isFPD_gradedPiece hI i)
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_inclusion]

include F in
/-- **Projective dimension from a Demazure filtration.** If `A ⧸ I` has a resolution of length at
most `m` by finitely generated projective `A`-modules, so has every `A`-module that carries a
Demazure filtration for `I`. -/
theorem isFPD : IsFPD A M m :=
  (F.isFPD_N hI 0).of_equiv (.ofTop _ F.N_zero)

omit hI in
/-- If `π` is a nonzerodivisor of `A`, every `A`-module that carries a Demazure filtration for the
ideal `(π)` has a resolution of length at most one by finitely generated projective modules. -/
theorem isFPD_one_of_span_singleton {π : A} (hπ : π ∈ nonZeroDivisors A)
    (F : (Ideal.span {π}).DemazureFiltration μ M) : IsFPD A M 1 :=
  F.isFPD (isFPD_quotient_span_singleton ((TauCeti.isSMulRegular_iff_mem_nonZeroDivisors π).mpr hπ))

omit hI in
/-- If `π` is a nonzerodivisor of `A`, every `A`-module that carries a Demazure filtration for the
ideal `(π)` has a resolution of length at most one by finitely generated projective modules, and
each of its vectors is killed by a power of `π`. -/
theorem isFPD_one_and_isTorsion'_of_span_singleton {π : A} (hπ : π ∈ nonZeroDivisors A)
    (F : (Ideal.span {π}).DemazureFiltration μ M) :
    IsFPD A M 1 ∧ IsTorsion' M (Submonoid.powers π) :=
  ⟨F.isFPD_one_of_span_singleton hπ, F.isTorsion'_powers (mem_span_singleton_self π)⟩

end Ideal.DemazureFiltration
