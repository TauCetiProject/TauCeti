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
import TauCeti.Algebra.Module.LinearMap.Finite
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.LinearMap
import TauCeti.RingTheory.AdicCompletion.Pow
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Artinian.LocalRing
import TauCeti.RingTheory.Artinian.QuotSMulTop
import TauCeti.RingTheory.MatlisDuality.Socle
import TauCeti.RingTheory.Regular.LinearMap

/-!
# Cofinitely generated modules

Let `A` be a local ring with maximal ideal `𝔪` and let `ϖ : A` be the image of a uniformizer of a
coefficient discrete valuation ring `O`. Emerton calls an `A`-module `X` *cofinitely generated*
when it is `ϖ`-adically complete and separated, `ϖ`-torsion-free, every element of `X ⧸ ϖ X` is
killed by a power of `𝔪`, and the socle `(X ⧸ ϖ X)[𝔪]` is finite-dimensional over the residue field
(`TauCeti.IsCofinitelyGenerated`). They are the coefficient modules of completed tensor products
with orthonormalizable admissible representations.

The name comes from Emerton's coefficient setting, where `O` is complete with finite residue field,
and `A` is a complete Noetherian local `O`-algebra with finite residue field that is
`O`-torsion-free. There the cofinitely generated modules are the continuous `O`-linear duals of the
finitely generated `O`-torsion-free `A`-modules `D`, that is, the modules of `O`-linear maps `D → O`
that are continuous for the `𝔪`-adic topology on `D` and the `ϖ`-adic topology on `O`. The results
of this file do not assume this setting and do not use the duality.

If `X` is cofinitely generated, then so is `Hom(M, X)` for every finitely generated module `M`
(`TauCeti.IsCofinitelyGenerated.linearMap`). For `M = A ⧸ J` this is the submodule `X[J]` of
elements killed by an ideal `J`. Over a Noetherian ring the last two conditions of the definition
say together that `X ⧸ ϖ X` is Artinian
(`TauCeti.isCofinitelyGenerated_iff_isAdicComplete_and_isSMulRegular_and_isArtinian_quotSMulTop`).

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

/-- **Linear maps into a cofinitely generated module.** If `X` is cofinitely generated, then so is
`Hom(M, X)` for every finitely generated module `M`. The local ring `A` need not be Noetherian. -/
instance IsCofinitelyGenerated.linearMap (M : Type*) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [h : IsCofinitelyGenerated ϖ X] : IsCofinitelyGenerated ϖ (M →ₗ[A] X) := by
  have hX := h.isSMulRegular
  have := h.isAdicComplete
  have := h.finite_socle
  -- Since `ϖ` is regular on `X`, the reduction of `Hom(M, X)` embeds into `Hom(M, X ⧸ ϖ X)`.
  have hker := ker_compRight_mkQ_eq_smul_top (R := A) (A := A) M hX
  rw [Algebra.algebraMap_self_apply, ideal_span_singleton_smul] at hker
  let ι : QuotSMulTop ϖ (M →ₗ[A] X) →ₗ[A] M →ₗ[A] QuotSMulTop ϖ X :=
    liftQ _ (LinearMap.compRight A (ϖ • ⊤ : Submodule A X).mkQ) hker.ge
  have hι : Function.Injective ι := LinearMap.ker_eq_bot.1 (ker_liftQ_eq_bot _ _ _ hker.le)
  refine ⟨hX.isAdicComplete_linearMap M, hX.linearMap, eq_top_iff'.2 fun q ↦ ?_, ?_⟩
  · -- A map from `M` into a `𝔪`-power torsion module is killed by a power of `𝔪`.
    obtain ⟨n, hn⟩ := ((maximalIdeal A).primaryComponent_mem _ _).1
      ((maximalIdeal A).mem_primaryComponent_linearMap_of_finite
        (fun x ↦ h.primaryComponent_eq_top ▸ mem_top) (ι q))
    exact ((maximalIdeal A).primaryComponent_mem _ _).2
      ⟨n, (LinearMap.comap_torsionBySet_of_injective hι _).le hn⟩
  · -- The socle embeds into a finite power of the socle of `X ⧸ ϖ X`, which has finite length.
    obtain ⟨n, g, hg⟩ := exists_injective_linearMap_pi_of_finite A A M (QuotSMulTop ϖ X)
    let := Ideal.Quotient.field (maximalIdeal A)
    have := (isFiniteLength_iff_isNoetherian_isArtinian.1 (isFiniteLength_of_isTorsionBySet
      (torsionBySet_isTorsionBySet (R := A) (M := QuotSMulTop ϖ X)
        (maximalIdeal A : Set A)))).1
    let σ : torsionBySet A (QuotSMulTop ϖ (M →ₗ[A] X)) (maximalIdeal A) →ₗ[A]
        Fin n → torsionBySet A (QuotSMulTop ϖ X) (maximalIdeal A) :=
      LinearMap.pi fun i ↦ (LinearMap.proj i ∘ₗ g ∘ₗ ι).restrict
        fun _ hx ↦ LinearMap.mapsTo_torsionBySet _ _ hx
    have hσ : Function.Injective σ := fun x y hxy ↦ Subtype.ext <| hι <| hg <| funext fun i ↦
      congrArg Subtype.val (congrFun hxy i)
    have := isNoetherian_of_injective σ hσ
    infer_instance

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
