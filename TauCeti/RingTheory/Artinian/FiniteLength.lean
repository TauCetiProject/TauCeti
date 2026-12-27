/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.LocalRing.Quotient
import TauCeti.Algebra.Module.LinearMap.FiniteLength

/-!
# Finitely generated modules over an Artinian ring have finite length

A finitely generated module over a left Artinian ring has finite length, which is one implication of
Mathlib's `IsArtinianRing.tfae`. The ring need not be commutative. The same holds over the base of
any finite extension, in particular for a finitely generated module over an Artin algebra. Over an
Artin algebra the endomorphism module of a simple module has positive finite length,
and the dual `Hom_A(P, A)` of a finitely generated module has finite length. A finitely
generated module over a commutative ring `A` killed by an ideal `I` with `A ⧸ I` Artinian, such as
a finitely generated `ϖ^n`-torsion module over a discrete valuation ring with uniformiser `ϖ`, has
finite length over `A` (`TauCeti.isFiniteLength_of_isTorsionBySet`). Conversely, for
a finite-length module `N` over a commutative ring `A`, the quotient `A ⧸ Module.annihilator A N` is
an Artinian ring (`TauCeti.isArtinianRing_quotient_annihilator`), and in particular the quotient by
the annihilator of any Artinian cyclic submodule `A ∙ x` is an Artinian ring
(`TauCeti.isArtinianRing_quotient_annihilator_span_singleton`); over a local ring a finite-length
module is therefore killed by a power of the maximal ideal
(`IsFiniteLength.exists_maximalIdeal_pow_le_annihilator`).
-/

public section

universe u v w

namespace TauCeti

/-- A finitely generated module over an Artinian ring has finite length. -/
theorem isFiniteLength_of_finite (R : Type u) [Ring R] [IsArtinianRing R] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] : IsFiniteLength R M :=
  isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

/-- A module that is finitely generated over a finite extension `B` of an Artinian ring `R`, such as
an Artin `R`-algebra, has finite length over `R`. -/
theorem isFiniteLength_of_finite_trans (R : Type u) [Ring R] [IsArtinianRing R] (B : Type v)
    [Semiring B] [Module R B] [Module.Finite R B] (M : Type w) [AddCommGroup M] [Module R M]
    [Module B M] [IsScalarTower R B M] [Module.Finite B M] : IsFiniteLength R M :=
  have : Module.Finite R M := Module.Finite.trans B M
  isFiniteLength_of_finite R M

/-- A simple module over an Artin algebra has positive finite endomorphism weight. -/
theorem length_end_toNat_pos_of_isSimpleModule (R : Type*) [CommRing R] [IsArtinianRing R]
    {A : Type*} [Ring A] [Algebra R A] [Module.Finite R A]
    {S : Type*} [AddCommGroup S] [Module R S] [Module A S] [IsScalarTower R A S]
    [IsSimpleModule A S] : 0 < (Module.length R (Module.End A S)).toNat := by
  have := IsSimpleModule.nontrivial A S
  exact length_end_toNat_pos R A S (isFiniteLength_of_finite_trans R A S)

/-- Over an Artin `R`-algebra `A`, the dual `Hom_A(P, A)` of a finitely generated `A`-module has
finite length over `R`. -/
theorem isFiniteLength_dual (R : Type u) [CommRing R] [IsArtinianRing R] (A : Type v) [Ring A]
    [Algebra R A] [Module.Finite R A] (P : Type w) [AddCommGroup P] [Module A P]
    [Module.Finite A P] : IsFiniteLength R (Module.Dual A P) := by
  have := SMulCommClass.symm R A A
  exact isFiniteLength_linearMap P A (isFiniteLength_of_finite R A)

/-- A finitely generated module over a commutative ring `A`, killed by an ideal `I` such that
`A ⧸ I` is Artinian, has finite length over `A`: it is a finitely generated module over the
Artinian ring `A ⧸ I`, hence Artinian, and a finitely generated Artinian module over a commutative
ring is Noetherian. -/
theorem isFiniteLength_of_isTorsionBySet {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] {I : Ideal A} [IsArtinianRing (A ⧸ I)]
    (hM : Module.IsTorsionBySet A M I) : IsFiniteLength A M := by
  let _ : Module (A ⧸ I) M := hM.module
  have : Module.Finite (A ⧸ I) M := Module.Finite.of_restrictScalars_finite A _ M
  have : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ I) Ideal.Quotient.mk_surjective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨isNoetherian_of_finite_isArtinian M, this⟩

/-- The quotient of a commutative ring by the annihilator of a finite-length module is Artinian. -/
theorem isArtinianRing_quotient_annihilator {A N : Type*} [CommRing A] [AddCommGroup N]
    [Module A N] (hfl : IsFiniteLength A N) :
    IsArtinianRing (A ⧸ Module.annihilator A N) := by
  have : IsNoetherian A N := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have : IsArtinian A N := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).2
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := A) (M := N)
  let φ : A →ₗ[A] (T → N) :=
    { toFun := fun a t ↦ a • t.val
      map_add' := fun a b ↦ funext fun _ ↦ add_smul a b _
      map_smul' := fun r a ↦ funext fun _ ↦ mul_smul r a _ }
  have hker : LinearMap.ker φ = Module.annihilator A N := by
    ext a
    rw [LinearMap.mem_ker, funext_iff, ← Submodule.annihilator_top (R := A) (M := N), ← hT,
      Submodule.mem_annihilator_span]
    exact Iff.rfl
  have hinj : Function.Injective ((Module.annihilator A N).liftQ φ (le_of_eq hker.symm)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
    exact hker.symm
  have : IsArtinian A (A ⧸ Module.annihilator A N) := isArtinian_of_injective _ hinj
  exact isArtinian_of_tower A (M := A ⧸ Module.annihilator A N) this

/-- If a cyclic submodule `A ∙ x` over a commutative ring `A` is Artinian, then the quotient
`A ⧸ (A ∙ x).annihilator` is an Artinian ring. -/
theorem isArtinianRing_quotient_annihilator_span_singleton {A M : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] {x : M} (hx : IsArtinian A (A ∙ x)) :
    IsArtinianRing (A ⧸ (A ∙ x).annihilator) :=
  have : Module.Finite A (A ∙ x) := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
  have : IsArtinian A (A ∙ x) := hx
  isArtinianRing_quotient_annihilator
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_of_finite_isArtinian (A ∙ x), hx⟩)

end TauCeti

namespace IsFiniteLength

/-- A finite-length module over a local ring is killed by a power of the maximal ideal: the
quotient of the ring by its annihilator is Artinian, so its maximal ideal is nilpotent. -/
theorem exists_maximalIdeal_pow_le_annihilator {A N : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup N] [Module A N] (hfl : IsFiniteLength A N) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal A ^ n ≤ Module.annihilator A N := by
  have := TauCeti.isArtinianRing_quotient_annihilator hfl
  exact IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

end IsFiniteLength
