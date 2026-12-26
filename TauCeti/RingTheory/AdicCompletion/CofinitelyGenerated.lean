/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LinearMap
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Artinian.LinearMap
import TauCeti.RingTheory.Artinian.LocalRing
import TauCeti.RingTheory.Artinian.QuotSMulTop
import TauCeti.RingTheory.MatlisDuality.Socle
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.LinearMap

/-!
# Cofinitely generated modules

Let `A` be a local ring with maximal ideal `𝔪` and let `ϖ : A` be the image of a uniformizer of a
coefficient discrete valuation ring `O`. Emerton calls an `A`-module `X` *cofinitely generated*
when it is `ϖ`-adically complete and separated, `ϖ`-torsion-free, every element of `X ⧸ ϖ X` is
killed by a power of `𝔪`, and the socle `(X ⧸ ϖ X)[𝔪]` is finite-dimensional over the residue field
(`TauCeti.IsCofinitelyGenerated`). For `A` complete, Noetherian and `O`-torsion-free, these are the
continuous `O`-linear duals of the finitely generated `O`-torsion-free `A`-modules `D`, that is, the
modules of `O`-linear maps `D → O` that are continuous for the `𝔪`-adic topology on `D` and the
`ϖ`-adic topology on `O`; this explains the name. They are the coefficient modules of completed
tensor products with orthonormalizable admissible representations.

Over a Noetherian ring the last two conditions say together that `X ⧸ ϖ X` is Artinian
(`TauCeti.isCofinitelyGenerated_iff_isAdicComplete_and_isSMulRegular_and_isArtinian_quotSMulTop`).
Consequently `Hom(M, X)` is again cofinitely generated for every finitely generated module `M`
(`TauCeti.IsCofinitelyGenerated.linearMap`). For `M = A ⧸ J` this is the submodule `X[J]` of
elements killed by an ideal `J`.

## Main definitions

* `TauCeti.IsCofinitelyGenerated ϖ X`: the module `X` is cofinitely generated.

## Main results

* `TauCeti.isCofinitelyGenerated_iff_isAdicComplete_and_isSMulRegular_and_isArtinian_quotSMulTop`:
  the characterization by Artinian reduction.
* `TauCeti.IsCofinitelyGenerated.linearMap`: stability under `Hom(M, -)` for `M` finite.
* `TauCeti.isCofinitelyGenerated_iff_isSMulRegular_of_finite`: over a complete Noetherian local
  ring in which `(ϖ)` has radical `𝔪`, a finite module is cofinitely generated exactly when it is
  `ϖ`-torsion-free.

## References

* M. Emerton, *Local-global compatibility in the p-adic Langlands programme for GL₂/ℚ*,
  draft of 23 March 2011, Definition C.1 and Proposition C.5.
-/

public section

open IsLocalRing Submodule

open scoped Pointwise

namespace TauCeti

variable {A : Type*} [CommRing A] [IsLocalRing A] {ϖ : A}

/-- Emerton's *cofinitely generated* modules over a local ring `A` with maximal ideal `𝔪`. The
parameter `ϖ` is the image in `A` of the coefficient uniformizer. The module `X` is `ϖ`-adically
complete and separated and `ϖ`-torsion-free, every element of `X ⧸ ϖ X` is killed by a power of
`𝔪`, and the socle `(X ⧸ ϖ X)[𝔪]` is finitely generated, that is, finite-dimensional over the
residue field. When `A` is Noetherian the third condition says that the action `A × X → X` is
continuous for the `𝔪`-adic topology on `A` and the `ϖ`-adic topology on `X`. -/
@[mk_iff]
class IsCofinitelyGenerated (ϖ : A) (X : Type*) [AddCommGroup X] [Module A X] : Prop where
  isAdicComplete : IsAdicComplete (Ideal.span {ϖ}) X
  isSMulRegular : IsSMulRegular X ϖ
  primaryComponent_eq_top : (maximalIdeal A).primaryComponent (QuotSMulTop ϖ X) = ⊤
  finite_socle : Module.Finite A (torsionBySet A (QuotSMulTop ϖ X) (maximalIdeal A))

variable (ϖ) (X : Type*) [AddCommGroup X] [Module A X]

/-- The zero module is cofinitely generated. -/
instance [Subsingleton X] : IsCofinitelyGenerated ϖ X where
  isAdicComplete := inferInstance
  isSMulRegular _ _ _ := Subsingleton.elim _ _
  primaryComponent_eq_top := Subsingleton.elim _ _
  finite_socle := inferInstance

variable [IsNoetherianRing A]

/-- **Cofinitely generated modules have Artinian reduction.** Over a Noetherian local ring, a module
is cofinitely generated exactly when it is `ϖ`-adically complete, `ϖ`-torsion-free, and its
reduction modulo `ϖ` is Artinian. -/
theorem isCofinitelyGenerated_iff_isAdicComplete_and_isSMulRegular_and_isArtinian_quotSMulTop :
    IsCofinitelyGenerated ϖ X ↔ IsAdicComplete (Ideal.span {ϖ}) X ∧ IsSMulRegular X ϖ ∧
      IsArtinian A (QuotSMulTop ϖ X) := by
  rw [isCofinitelyGenerated_iff,
    isArtinian_iff_primaryComponent_eq_top_and_finite_socle]

namespace IsCofinitelyGenerated

/-- The reduction modulo `ϖ` of a cofinitely generated module is Artinian. -/
theorem isArtinian_quotSMulTop [h : IsCofinitelyGenerated ϖ X] : IsArtinian A (QuotSMulTop ϖ X) :=
  ((isCofinitelyGenerated_iff_isAdicComplete_and_isSMulRegular_and_isArtinian_quotSMulTop
    ϖ X).1 h).2.2

/-- In a cofinitely generated module, every element is killed by a power of the maximal ideal modulo
each power of `ϖ`. -/
theorem primaryComponent_quotient_pow_smul_top_eq_top [IsCofinitelyGenerated ϖ X] (n : ℕ) :
    (maximalIdeal A).primaryComponent (X ⧸ (Ideal.span {ϖ} ^ n • ⊤ : Submodule A X)) = ⊤ := by
  have := isArtinian_quotSMulTop ϖ X
  have := QuotSMulTop.isArtinian_quotient_pow_smul_top ϖ X n
  exact primaryComponent_maximalIdeal_eq_top_of_isArtinian _ _

/-- **Linear maps into a cofinitely generated module.** If `X` is cofinitely generated, then so is
`Hom(M, X)` for every finitely generated module `M`. -/
instance linearMap (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [h : IsCofinitelyGenerated ϖ X] : IsCofinitelyGenerated ϖ (M →ₗ[A] X) := by
  have hX := h.isSMulRegular
  have := h.isAdicComplete
  have := isArtinian_quotSMulTop ϖ X
  have := QuotSMulTop.isArtinian_quotient_pow_smul_top ϖ X
  refine (isCofinitelyGenerated_iff_isAdicComplete_and_isSMulRegular_and_isArtinian_quotSMulTop
    ϖ _).2 ⟨?_, ?_, ?_⟩
  · -- The map to the completion followed by the comparison map is composition with `X ≃ X̂`.
    have hcomp := AdicCompletion.bijective_homToHomAdicCompletion (M := M) hX
      (IsAdicComplete.exists_forall_exists_mkQ_comp_eq (Ideal.span {ϖ}) M)
    refine AdicCompletion.of_bijective_iff.1 ((Function.Bijective.of_comp_iff' hcomp _).1 ?_)
    convert ((AdicCompletion.ofLinearEquiv (Ideal.span {ϖ}) X).congrRight
      (M := M)).bijective using 1
    exact funext fun f ↦ AdicCompletion.homToHomAdicCompletion_of _ f
  · exact hX.linearMap
  · -- Since `ϖ` is regular on `X`, the reduction of `Hom(M, X)` embeds into `Hom(M, X ⧸ ϖ X)`.
    have := isArtinian_linearMap_of_finite (R := A) (S := A) (E := QuotSMulTop ϖ X) M
    have hker := ker_compRight_mkQ_eq_smul_top (R := A) (A := A) M hX
    rw [Algebra.algebraMap_self_apply, ideal_span_singleton_smul] at hker
    exact isArtinian_of_linearEquiv (((quotEquivOfEq _ _ hker).symm.trans
      (LinearMap.compRight A (ϖ • ⊤ : Submodule A X).mkQ).quotKerEquivRange).symm)

end IsCofinitelyGenerated

/-- Over a complete Noetherian local ring in which the ideal `(ϖ)` has radical `𝔪`, such as a
complete discrete valuation ring with uniformizer `ϖ`, a finite module is cofinitely generated
exactly when it is `ϖ`-torsion-free. -/
theorem isCofinitelyGenerated_iff_isSMulRegular_of_finite [IsAdicComplete (maximalIdeal A) A]
    [Module.Finite A X] (hϖ : (Ideal.span {ϖ}).radical = maximalIdeal A) :
    IsCofinitelyGenerated ϖ X ↔ IsSMulRegular X ϖ := by
  obtain ⟨e, he⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hϖ.ge (IsNoetherian.noetherian _)
  refine ⟨fun h ↦ h.isSMulRegular, fun h ↦ ⟨?_, h, ?_, inferInstance⟩⟩
  · have : IsAdicComplete (maximalIdeal A) X := IsAdicComplete.of_finite _ _
    exact IsAdicComplete.of_pow_le_of_pow_le (k := 1)
      (by rw [pow_one, ← hϖ]; exact Ideal.le_radical) he
  · refine Ideal.primaryComponent_eq_top_of_le_annihilator _ (n := e) (he.trans ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    exact QuotSMulTop.mem_annihilator _ _

end TauCeti
