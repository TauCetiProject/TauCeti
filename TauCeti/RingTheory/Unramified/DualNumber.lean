/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.RingTheory.TotallySplit
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# The dual-number criterion for unramified algebras over an algebraically closed field

A point of a `k`-algebra `A` with values in the dual numbers `k[ε]` is *constant* if it is the
composite of its base point `A → k[ε] → k` with the inclusion `k → k[ε]`. Over an algebraically
closed field `k`, a `k`-algebra of finite type all of whose `k[ε]`-points are constant is
formally unramified, hence a finite product of copies of `k`.

The proof reads a `k[ε]`-point over a `k`-point `x` as `x + ε D` for a `k`-derivation
`D : A → k`, with `k` an `A`-module through `x`. If `Ω[A⁄k]` were nonzero, it would be a nonzero
finite `A`-module, hence would map onto a nonzero cyclic module `A ⧸ I`; by the Nullstellensatz
some `k`-point `x` kills `I`, and the composite `Ω[A⁄k] → A ⧸ I → k` is a nonzero `A`-linear map.
Composed with the universal derivation `A → Ω[A⁄k]` it gives a nonzero `k`-derivation
`A → k`, hence a non-constant `k[ε]`-point.

Conversely, every `R`-algebra map from a formally unramified `R`-algebra into a trivial
square-zero extension `TrivSqZeroExt R M` (for instance `R[ε]`) is constant, because the
kernel of `TrivSqZeroExt R M → R` has square zero.

Once `A` is formally unramified, Mathlib's structure theory over a separably closed field gives
`Algebra.IsFiniteSplit k A`: `A` is isomorphic to `Fin n → k`. Consequently `A` is finite and
reduced, it has finitely many `k`-points (`Finite.algHom`), evaluation at them is an isomorphism
onto `(A →ₐ[k] k) → k` (`Algebra.IsFiniteSplit.pi_id_bijective`), and every `k`-algebra map
from `A` into a field over `k` factors through one of them
(`AlgHom.exists_eq_ofId_comp_of_isFiniteSplit`).

## Main results

* `AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified`: every `R`-algebra map from a formally
  unramified `R`-algebra into a trivial square-zero extension of `R` is constant.
* `TauCeti.formallyUnramified_of_forall_dualNumber`: a finite-type algebra over an algebraically
  closed field whose `k[ε]`-points are all constant is formally unramified.
* `TauCeti.formallyUnramified_iff_forall_dualNumber`: the two statements combined, over an
  algebraically closed field and for an algebra of finite type.
* `TauCeti.isFiniteSplit_of_forall_dualNumber`: such an algebra is a finite product of copies
  of `k`.

## References

* The Stacks Project, Tag 00UM (formally unramified ring maps; `Ω = 0`).
* Corresponding statements in a formal proof: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  `Lib/Cohomology/Hodge/FixedPointFormula` (`New.Variety.ConstIfCoincident`,
  `New.Variety.exists_isCoincidenceSet`).
-/

public section

open TrivSqZeroExt

open Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Maps into a trivial square-zero extension of the base are constant on a formally unramified
algebra.** Let `A` be a formally unramified `R`-algebra and `M` an `R`-module. Every `R`-algebra
map `ψ : A → TrivSqZeroExt R M` (for instance `ψ : A → R[ε]`, where `M = R`) is the
composite of its base point `fst ∘ ψ : A → R` with the inclusion `R → TrivSqZeroExt R M`: the
kernel of `fst` has square zero. -/
theorem AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified [FormallyUnramified R A]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (ψ : A →ₐ[R] TrivSqZeroExt R M) :
    ψ = (ofId R (TrivSqZeroExt R M)).comp ((fstHom R R M).comp ψ) :=
  FormallyUnramified.lift_unique' (fstHom R R M) ⟨2, kerIdeal_sq R M⟩ _ _ (by ext; simp)

namespace TauCeti

variable {k : Type*} [Field k]

/-- **The dual-number criterion.** Let `k` be algebraically closed and `A` a `k`-algebra of
finite type. If every `k`-algebra map `ψ : A → k[ε]` is constant, that is, equals its base point
`A → k` followed by `k → k[ε]`, then `A` is formally unramified over `k`. -/
theorem formallyUnramified_of_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A]
    (h : ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)) :
    FormallyUnramified k A := by
  refine ⟨not_nontrivial_iff_subsingleton.mp fun _ ↦ ?_⟩
  obtain ⟨I, f, hI, hf⟩ := Module.exists_surjective_quotient_of_finite A Ω[A⁄k]
  have h1 : (1 : A) ∉ I.radical := fun h1 ↦
    hI (I.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1))
  -- By the Nullstellensatz some `k`-point `x` kills `I`.
  obtain ⟨x, hIx, -⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := k) I h1
  let : Algebra A k := x.toAlgebra
  have : IsScalarTower k A k := .of_algHom x
  -- The point `x` kills `I`, so `A ⧸ I → k` is `A`-linear for the module structure through `x`.
  have hker (a : A) (ha : a ∈ I) : ofId A k a = 0 := by
    simpa [RingHom.algebraMap_toAlgebra] using RingHom.mem_ker.mp (hIx ha)
  let g : A ⧸ I →ₗ[A] k := (Ideal.Quotient.liftₐ I (ofId A k) hker).toLinearMap
  let D : Derivation k A k := (g ∘ₗ f).compDer (KaehlerDifferential.D k A)
  have hD : (g ∘ₗ f).compDer (KaehlerDifferential.D k A) =
      (0 : Ω[A⁄k] →ₗ[A] k).compDer (KaehlerDifferential.D k A) := by
    ext a
    have := congr(snd ($(h (derivationToTrivSqZeroExtEquivLift k A k D).val) a))
    simpa [D, algebraMap_eq_inl'] using this
  obtain ⟨ω, hω⟩ := hf 1
  have := congr($(Derivation.liftKaehlerDifferential_unique _ _ hD) ω)
  simp [g, hω] at this

/-- **The dual-number criterion, as an equivalence.** A finite-type algebra over an
algebraically closed field `k` is formally unramified if and only if all its `k[ε]`-points are
constant. -/
theorem formallyUnramified_iff_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A] :
    FormallyUnramified k A ↔
      ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ) :=
  ⟨fun _ ↦ AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified,
    formallyUnramified_of_forall_dualNumber⟩

/-- **An algebra with only constant dual-number points is a product of copies of the field.**
Let `k` be algebraically closed and `A` a `k`-algebra of finite type all of whose
`k[ε]`-points are constant. Then `A` is isomorphic to `Fin n → k` for some `n`; in particular
`A` is finite and reduced, has finitely many `k`-points, and every `k`-algebra map from `A` into
a field over `k` factors through one of them (`AlgHom.exists_eq_ofId_comp_of_isFiniteSplit`). -/
theorem isFiniteSplit_of_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A]
    (h : ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)) :
    IsFiniteSplit k A :=
  have := formallyUnramified_of_forall_dualNumber h
  have := FormallyEtale.of_formallyUnramified_of_field k A
  inferInstance

end TauCeti
