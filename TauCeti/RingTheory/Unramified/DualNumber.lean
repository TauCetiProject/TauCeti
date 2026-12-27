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

The relative criterion requires every `k[ε]`-point of a finite-type `k`-algebra `B` whose
restriction to the base algebra `A` is constant to be constant itself. If `Ω[B⁄A]` were
nonzero, it would surject onto a nonzero cyclic `B`-module `B ⧸ I`. By the Nullstellensatz
some `k`-point `x` kills `I`, and the composite `Ω[B⁄A] → B ⧸ I → k` is a nonzero
`B`-linear map. Its composite with the universal derivation gives a nonzero `A`-derivation
`B → k`, so the dual-number lifts `x + ε D` and `x` are distinct. The absolute criterion
is the case `A = k`.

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

* `Algebra.FormallyUnramified.eq_inlHom_comp_of_snd_algebraMap_eq_zero`: a ring map from a
  formally unramified `A`-algebra to a trivial square-zero extension `K ⊕ M` whose `M`-component
  vanishes on `A` is the constant lift of its projection to `K`.
* `AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified`: every `R`-algebra map from a formally
  unramified `R`-algebra into a trivial square-zero extension of `R` is constant.
* `TauCeti.formallyUnramified_of_forall_dualNumber`: a finite-type algebra over an algebraically
  closed field whose `k[ε]`-points are all constant is formally unramified.
* `TauCeti.formallyUnramified_iff_forall_dualNumber`: the two statements combined, over an
  algebraically closed field and for an algebra of finite type.
* `TauCeti.isFiniteSplit_of_forall_dualNumber`: such an algebra is a finite product of copies
  of `k`.
* `Algebra.FormallyUnramified.of_constant_tangent`: the relative constant-lift criterion.

## References

* The Stacks Project, Tag 00UM (formally unramified ring maps; `Ω = 0`).
* Corresponding statements in a formal proof: the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  `Lib/Cohomology/Hodge/FixedPointFormula` (`New.Variety.ConstIfCoincident`,
  `New.Variety.exists_isCoincidenceSet`); and, for
  `Algebra.FormallyUnramified.eq_inlHom_comp_of_snd_algebraMap_eq_zero`,
  `src/Lib/General/Geometry/SmoothnessCriterion.lean`
  (`New.Variety.eq_zero_of_fderiv_ofSection_eq_zero`) at the same commit (Apache 2.0, Copyright
  2026 Anthropic, PBC).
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

namespace Algebra.FormallyUnramified

/-- A map into a finite-type algebra over an algebraically closed field is formally unramified
if a dual-number point whose restriction to the base algebra is constant is itself constant. -/
theorem of_constant_tangent {k B : Type*} [Field k] [IsAlgClosed k] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [FiniteType k B]
    (h : ∀ ψ : B →ₐ[k] DualNumber k,
      ψ.comp (IsScalarTower.toAlgHom k A B) =
        ((ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)).comp
          (IsScalarTower.toAlgHom k A B) →
      ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)) : FormallyUnramified A B := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  refine ⟨not_nontrivial_iff_subsingleton.mp fun _ ↦ ?_⟩
  obtain ⟨I, f, hI, hf⟩ := Module.exists_surjective_quotient_of_finite B Ω[B⁄A]
  have h1 : (1 : B) ∉ I.radical := fun h1 ↦
    hI (I.radical_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h1))
  obtain ⟨x, hIx, -⟩ := TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical
    (k := k) (K := k) I h1
  let : Algebra B k := x.toAlgebra
  let : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower k B k := .of_algHom x
  have : IsScalarTower A B k := .of_algebraMap_eq' rfl
  have : IsScalarTower k A k := IsScalarTower.to₁₂₄ k A B k
  have hker (b : B) (hb : b ∈ I) : ofId B k b = 0 := by
    simpa [RingHom.algebraMap_toAlgebra] using RingHom.mem_ker.mp (hIx hb)
  let g : B ⧸ I →ₗ[B] k := (Ideal.Quotient.liftₐ I (ofId B k) hker).toLinearMap
  let equiv := TauCeti.derivationToTrivSqZeroExtEquivLift A B k (M := k)
  let D := (g ∘ₗ f).compDer (KaehlerDifferential.D A B)
  have hconst : (ofId k (DualNumber k)).comp
      ((fstHom k k k).comp ((equiv D).val.restrictScalars k)) =
      (equiv 0).val.restrictScalars k := by
    ext b : 1
    apply TrivSqZeroExt.ext <;>
      simp [equiv, IsScalarTower.algebraMap_apply B k (DualNumber k), algebraMap_eq_inl]
  have heq : (equiv D).val.restrictScalars k = (equiv 0).val.restrictScalars k := by
    rw [← hconst]
    apply h
    rw [hconst]
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, IsScalarTower.coe_toAlgHom']
    rw [(equiv D).val.commutes, (equiv 0).val.commutes]
  have hD : D = 0 := equiv.injective (Subtype.ext (AlgHom.restrictScalars_injective k heq))
  obtain ⟨ω, hω⟩ := hf 1
  have : g ∘ₗ f = 0 := Derivation.liftKaehlerDifferential_unique _ _ (by
    ext b
    exact DFunLike.congr_fun hD b)
  have hv := DFunLike.congr_fun this ω
  simp [g, hω] at hv

/-- A ring map `θ` from a formally unramified `A`-algebra `B` to a trivial square-zero extension
`K ⊕ M` whose `M`-component vanishes on the image of `A` is the constant lift of its projection to
`K`. -/
theorem eq_inlHom_comp_of_snd_algebraMap_eq_zero {A B K M : Type*} [CommRing A]
    [CommRing B] [CommRing K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Algebra A B] [FormallyUnramified A B] (θ : B →+* TrivSqZeroExt K M)
    (hθ : ∀ a : A, (θ (algebraMap A B a)).snd = 0) :
    θ = (TrivSqZeroExt.inlHom K M).comp ((TrivSqZeroExt.fstHom K K M).toRingHom.comp θ) := by
  let : Algebra A (TrivSqZeroExt K M) := (θ.comp (algebraMap A B)).toAlgebra
  let θ₀ : B →ₐ[A] TrivSqZeroExt K M :=
    { toRingHom := (TrivSqZeroExt.inlHom K M).comp ((TrivSqZeroExt.fstHom K K M).toRingHom.comp θ)
      commutes' := fun a ↦ TrivSqZeroExt.ext rfl (hθ a).symm }
  have θ_eq : θ₀ = { toRingHom := θ, commutes' := fun _ ↦ rfl } :=
    FormallyUnramified.ext' _ ⟨2, TrivSqZeroExt.kerIdeal_sq K M⟩ _ _ fun y ↦ by simp [θ₀]
  exact congrArg AlgHom.toRingHom θ_eq.symm

end Algebra.FormallyUnramified

namespace TauCeti

variable {k : Type*} [Field k]

/-- **The dual-number criterion.** Let `k` be algebraically closed and `A` a `k`-algebra of
finite type. If every `k`-algebra map `ψ : A → k[ε]` is constant, that is, equals its base point
`A → k` followed by `k → k[ε]`, then `A` is formally unramified over `k`. -/
theorem formallyUnramified_of_forall_dualNumber [IsAlgClosed k] [Algebra k A] [FiniteType k A]
    (h : ∀ ψ : A →ₐ[k] DualNumber k, ψ = (ofId k (DualNumber k)).comp ((fstHom k k k).comp ψ)) :
    FormallyUnramified k A :=
  Algebra.FormallyUnramified.of_constant_tangent (k := k) fun ψ _ ↦ h ψ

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
