/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.PseudoCoherent.FiniteProjectiveDimension
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
public import TauCeti.RingTheory.Huber.StronglyNoetherian
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.RingTheory.Huber.FiniteModuleTopology
import TauCeti.RingTheory.Huber.LocalizationTopology.StronglyNoetherian
import TauCeti.RingTheory.Huber.LocalizationTopology.Trivial
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Strictly and stably pseudocoherent modules

Let `A` be a topological ring. An `A`-module `M` is *stably `m`-pseudocoherent* if it is
`m`-pseudocoherent and, for every rational localisation `A → A⟨T/s⟩` (numerators `T` generating
an open ideal), the algebraic base change `A⟨T/s⟩ ⊗[A] M` is complete and Hausdorff for its
natural topology as an `A⟨T/s⟩`-module (Kedlaya–Liu II, Definition 2.4.1). No completed tensor
product is formed: completeness of the algebraic one is the condition. The definition involves no
plus ring, which would only select which rational subsets occur. These are the modules for which
Kedlaya–Liu prove Tate acyclicity over a sheafy complete Tate ring: the presheaf
`U ↦ M ⊗[A] 𝒪(U)` on the rational subsets of `Spa(A, A⁺)` has exact Čech complexes for finite
rational coverings (Kedlaya–Liu II, Theorem 2.5.1).

The module is *strictly `m`-pseudocoherent* if it is `m`-pseudocoherent and itself naturally
complete over `A`, and *stably `m`-fpd* if it satisfies the definition of stable pseudocoherence
with "`m`-pseudocoherent" replaced by "`m`-fpd" (Kedlaya–Liu II, Definitions 1.2.13 and 2.4.1).
Over a complete Hausdorff Huber ring, stably pseudocoherent modules are strictly pseudocoherent,
because `A⟨1/1⟩` is `A`.

Two sources of examples are recorded here. Finite projective modules are stably pseudocoherent
over any topological ring: their base changes are finite projective over the complete Hausdorff
ring `A⟨T/s⟩`, hence naturally complete. Over a noetherian, strongly noetherian Tate ring every
finite module is stably pseudocoherent (Kedlaya–Liu II, remark after Definition 2.4.1): each
`A⟨T/s⟩` is again strongly noetherian, hence a complete noetherian Tate ring, over which every
finite module is naturally complete.

## Main definitions

* `TauCeti.Huber.IsStablyPseudoCoherent A M m`: `M` is stably `m`-pseudocoherent over `A`.
* `TauCeti.Huber.IsStrictlyPseudoCoherent A M m`: `M` is strictly `m`-pseudocoherent over `A`.
* `TauCeti.Huber.IsStablyFPD A M m`: `M` is stably `m`-fpd over `A`.

## Main results

* `TauCeti.Huber.PairOfDefinition.isNaturallyComplete_ratLoc_tensor`: over a strongly noetherian
  Tate ring, the base changes of a finite module to rational localisations are naturally complete.
* `TauCeti.Huber.IsStablyPseudoCoherent.mono`: stable `m`-pseudocoherence implies stable
  `m'`-pseudocoherence for `m' ≤ m`.
* `TauCeti.Huber.IsStablyPseudoCoherent.of_equiv`: it is invariant under linear equivalence.
* `TauCeti.Huber.IsStablyPseudoCoherent.of_projective`: finite projective modules are stably
  pseudocoherent.
* `TauCeti.Huber.IsStablyPseudoCoherent.of_isStronglyNoetherian`: over a noetherian, strongly
  noetherian Tate ring, finite modules are stably pseudocoherent.
* `TauCeti.Huber.IsStrictlyPseudoCoherent.of_projective`: over a complete Hausdorff ring, finite
  projective modules are strictly pseudocoherent.
* `TauCeti.Huber.IsStablyPseudoCoherent.isStrictlyPseudoCoherent`: over a complete Hausdorff Huber
  ring, stably pseudocoherent modules are strictly pseudocoherent.
* `TauCeti.Huber.IsStablyFPD.isStablyPseudoCoherent`: stably fpd modules are stably pseudocoherent.
* `TauCeti.Huber.IsStablyFPD.of_projective`: finite projective modules are stably `0`-fpd.
* `TauCeti.Huber.IsStablyFPD.of_isStronglyNoetherian`: over a strongly noetherian Tate ring,
  `m`-fpd modules are stably `m`-fpd.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*, §2.4,
  Definition 2.4.1 and the remark following it, and §2.5, Theorem 2.5.1; §1.2, Definition 1.2.13.
-/

public section

open scoped TensorProduct

namespace TauCeti.Huber

section Definition

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (M : Type*) [AddCommGroup M] [Module A M]

/-- The `A`-module `M` is *stably `m`-pseudocoherent* if it is `m`-pseudocoherent and, for every
rational localisation `A⟨T/s⟩` whose numerators `T` generate an open ideal, the algebraic base
change `A⟨T/s⟩ ⊗[A] M` is complete and Hausdorff for its natural topology (Kedlaya–Liu II,
Definition 2.4.1). -/
structure IsStablyPseudoCoherent (m : ℕ∞) : Prop where
  /-- `M` is `m`-pseudocoherent. -/
  isPseudoCoherentOver : IsPseudoCoherentOver A M m
  /-- Every base change of `M` to a rational localisation `A⟨T/s⟩` is naturally complete. -/
  isNaturallyComplete_tensor (P : PairOfDefinition A) (T : Finset A) (s : A)
    (hden : P.HasDenominatorPower T s (Localization.Away s))
    (hT : IsOpen ((Ideal.span (T : Set A) : Ideal A) : Set A)) :
    IsNaturallyComplete (ratLoc P T s hden) (ratLoc P T s hden ⊗[A] M)

end Definition

/-- **Over a strongly noetherian Tate ring, the base change of a finite module to a rational
localisation is naturally complete.** The ring `A⟨T/s⟩` is again strongly noetherian
(`TauCeti.Huber.PairOfDefinition.isStronglyNoetherian_completion`), so as a complete Hausdorff
strongly noetherian Tate ring it is noetherian, and a finite module over a complete noetherian Tate
ring is Hausdorff, hence naturally complete, for its natural topology. -/
theorem PairOfDefinition.isNaturallyComplete_ratLoc_tensor {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [IsStronglyNoetherian A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (hden : P.HasDenominatorPower T s (Localization.Away s))
    (hT : IsOpen ((Ideal.span (T : Set A) : Ideal A) : Set A)) :
    IsNaturallyComplete (ratLoc P T s hden) (ratLoc P T s hden ⊗[A] M) := by
  set B := ratLoc P T s hden
  -- the numerators span the unit ideal, so `A⟨T/s⟩` is strongly noetherian
  have hspan : Ideal.span (insert s (T : Set A)) = ⊤ :=
    eq_top_mono (Ideal.span_mono (Set.subset_insert s _)) (IsTateRing.eq_top_of_isOpen hT)
  have : IsStronglyNoetherian B := P.isStronglyNoetherian_completion T s _ hden hspan
  -- as a complete Hausdorff ring, `A⟨T/s⟩` is then noetherian
  have : IsNoetherianRing B := isNoetherianRing_of_isStronglyNoetherian <| by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  exact isNaturallyComplete_iff_t2Space.2 IsTateRing.t2Space_moduleTopology

namespace IsStablyPseudoCoherent

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {M : Type*} [AddCommGroup M] [Module A M] {m : ℕ∞}

/-- Stable `m`-pseudocoherence implies stable `m'`-pseudocoherence for `m' ≤ m`: the analytic
condition does not involve `m`. -/
theorem mono {m' : ℕ∞} (h : IsStablyPseudoCoherent A M m) (hm : m' ≤ m) :
    IsStablyPseudoCoherent A M m' :=
  ⟨h.isPseudoCoherentOver.mono hm, h.isNaturallyComplete_tensor⟩

/-- **Stable pseudocoherence is invariant under linear equivalence.** -/
theorem of_equiv {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N)
    (h : IsStablyPseudoCoherent A M m) : IsStablyPseudoCoherent A N m := by
  refine ⟨h.isPseudoCoherentOver.of_equiv e, fun P T s hden hT ↦ ?_⟩
  have : Module.Finite A M := h.isPseudoCoherentOver.finite
  have : Module.Finite A N := Module.Finite.equiv e
  -- `A⟨T/s⟩ ⊗ N` embeds into the naturally complete `A⟨T/s⟩ ⊗ M` by the base change of `e⁻¹`
  exact (h.isNaturallyComplete_tensor P T s hden hT).of_injective
    (f := (e.symm.baseChange A (ratLoc P T s hden) N M).toLinearMap)
    (e.symm.baseChange A (ratLoc P T s hden) N M).injective

/-- **Finite projective modules are stably pseudocoherent** (Kedlaya–Liu II, Definition 2.4.1 and
Remark 1.2.4): each base change `A⟨T/s⟩ ⊗[A] M` is finite projective over the complete Hausdorff
ring `A⟨T/s⟩`, hence naturally complete. -/
theorem of_projective [Module.Finite A M] [Module.Projective A M] :
    IsStablyPseudoCoherent A M ⊤ :=
  ⟨.of_projective, fun _ _ _ _ _ ↦ .of_projective⟩

/-- **Over a noetherian, strongly noetherian Tate ring, finite modules are stably
pseudocoherent** (Kedlaya–Liu II, remark after Definition 2.4.1). A finite module over a
noetherian ring is pseudocoherent, and its base changes to rational localisations are naturally
complete by `TauCeti.Huber.PairOfDefinition.isNaturallyComplete_ratLoc_tensor`. -/
theorem of_isStronglyNoetherian [IsTateRing A] [IsStronglyNoetherian A] [IsNoetherianRing A]
    [Module.Finite A M] : IsStablyPseudoCoherent A M ⊤ :=
  ⟨.of_isNoetherianRing, fun P T s hden hT ↦ P.isNaturallyComplete_ratLoc_tensor T s hden hT⟩

end IsStablyPseudoCoherent

section Strict

variable (A : Type*) [Ring A] [TopologicalSpace A]
  (M : Type*) [AddCommGroup M] [Module A M]

/-- The `A`-module `M` is *strictly `m`-pseudocoherent* if it is `m`-pseudocoherent and complete
and Hausdorff for its natural topology (Kedlaya–Liu II, Definition 1.2.13). -/
structure IsStrictlyPseudoCoherent (m : ℕ∞) : Prop where
  /-- `M` is `m`-pseudocoherent. -/
  isPseudoCoherentOver : IsPseudoCoherentOver A M m
  /-- `M` is naturally complete. -/
  isNaturallyComplete : IsNaturallyComplete A M

variable {A M} {m : ℕ∞}

/-- Strict `m`-pseudocoherence implies strict `m'`-pseudocoherence for `m' ≤ m`. -/
theorem IsStrictlyPseudoCoherent.mono {m' : ℕ∞} (h : IsStrictlyPseudoCoherent A M m)
    (hm : m' ≤ m) : IsStrictlyPseudoCoherent A M m' :=
  ⟨h.isPseudoCoherentOver.mono hm, h.isNaturallyComplete⟩

/-- Strict pseudocoherence is invariant under linear equivalence. -/
theorem IsStrictlyPseudoCoherent.of_equiv {N : Type*} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) (h : IsStrictlyPseudoCoherent A M m) : IsStrictlyPseudoCoherent A N m :=
  ⟨h.isPseudoCoherentOver.of_equiv e,
    h.isNaturallyComplete.of_semilinearEquiv (σ := RingHom.id A) (σ' := RingHom.id A)
      continuous_id continuous_id e⟩

/-- Over a complete Hausdorff ring, finite projective modules are strictly pseudocoherent. -/
theorem IsStrictlyPseudoCoherent.of_projective {A : Type*} [Ring A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M] :
    IsStrictlyPseudoCoherent A M ⊤ :=
  ⟨.of_projective, .of_projective⟩

end Strict

/-- **Stably pseudocoherent modules are strictly pseudocoherent** over a complete Hausdorff Huber
ring: the base change to the identity localisation `A⟨1/1⟩ ≃ A` is `M` itself. -/
theorem IsStablyPseudoCoherent.isStrictlyPseudoCoherent {A : Type*} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    {M : Type*} [AddCommGroup M] [Module A M] {m : ℕ∞} (h : IsStablyPseudoCoherent A M m) :
    IsStrictlyPseudoCoherent A M m := by
  refine ⟨h.isPseudoCoherentOver, ?_⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hden := P.hasDenominatorPower_denom_one ({1} : Finset A) (Localization.Away (1 : A))
  have hpb : ∀ t ∈ ({1} : Finset A), IsPowerBounded t := fun t ht ↦ by
    rw [Finset.mem_singleton.1 ht]
    exact isPowerBounded_one
  have hopen : IsOpen ((Ideal.span (({1} : Finset A) : Set A) : Ideal A) : Set A) := by simp
  -- the structure map `A → A⟨1/1⟩` is an isomorphism of topological rings
  let σ : A ≃+* ratLoc P {1} 1 hden :=
    P.toCompletionLocEquivDenomOne {1} hpb (Localization.Away (1 : A))
  have hσ (a : A) : σ a = algebraMap A (ratLoc P {1} 1 hden) a := by
    rw [algebraMap_ratLoc]
    exact P.toCompletionLocEquivDenomOne_apply {1} hpb _ a
  have hσc : Continuous σ := (continuous_algebraMap_ratLoc P {1} 1 hden).congr fun a ↦ (hσ a).symm
  have hσc' : Continuous σ.symm :=
    P.continuous_toCompletionLocEquivDenomOne_symm {1} hpb (Localization.Away (1 : A))
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.symm (σ : A →+* ratLoc P {1} 1 hden) σ.symm
  let g : M ≃ₛₗ[(σ : A →+* ratLoc P {1} 1 hden)] ratLoc P {1} 1 hden ⊗[A] M :=
    (TensorProduct.lid A M).symm.trans
      ((LinearEquiv.refl A M).baseChangeₛₗ (τ := (σ : A →+* ratLoc P {1} 1 hden))
        fun a ↦ by simp [hσ])
  exact (h.isNaturallyComplete_tensor P {1} 1 hden hopen).of_semilinearEquiv hσc' hσc g.symm

section FPD

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (M : Type*) [AddCommGroup M] [Module A M]

/-- The `A`-module `M` is *stably `m`-fpd* if it is `m`-fpd and, for every rational localisation
`A⟨T/s⟩` whose numerators `T` generate an open ideal, the algebraic base change `A⟨T/s⟩ ⊗[A] M`
is complete and Hausdorff for its natural topology (Kedlaya–Liu II, Definition 2.4.1). -/
structure IsStablyFPD (m : ℕ) : Prop where
  /-- `M` is `m`-fpd. -/
  isFPD : Module.IsFPD A M m
  /-- Every base change of `M` to a rational localisation `A⟨T/s⟩` is naturally complete. -/
  isNaturallyComplete_tensor (P : PairOfDefinition A) (T : Finset A) (s : A)
    (hden : P.HasDenominatorPower T s (Localization.Away s))
    (hT : IsOpen ((Ideal.span (T : Set A) : Ideal A) : Set A)) :
    IsNaturallyComplete (ratLoc P T s hden) (ratLoc P T s hden ⊗[A] M)

variable {A M} {m : ℕ}

namespace IsStablyFPD

/-- A stably `m`-fpd module is stably `m'`-fpd for `m ≤ m'`. -/
theorem mono {m' : ℕ} (h : IsStablyFPD A M m) (hm : m ≤ m') : IsStablyFPD A M m' :=
  ⟨h.isFPD.mono hm, h.isNaturallyComplete_tensor⟩

/-- **Stably fpd modules are stably pseudocoherent**, in every degree. -/
theorem isStablyPseudoCoherent (h : IsStablyFPD A M m) (n : ℕ∞) :
    IsStablyPseudoCoherent A M n :=
  ⟨h.isFPD.isPseudoCoherentOver.mono le_top, h.isNaturallyComplete_tensor⟩

/-- Stable finite projective dimension is invariant under linear equivalence. -/
theorem of_equiv {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N)
    (h : IsStablyFPD A M m) : IsStablyFPD A N m :=
  ⟨h.isFPD.of_equiv e, ((h.isStablyPseudoCoherent ⊤).of_equiv e).isNaturallyComplete_tensor⟩

/-- **Finite projective modules are stably `0`-fpd.** -/
theorem of_projective [Module.Finite A M] [Module.Projective A M] : IsStablyFPD A M 0 :=
  ⟨.of_projective, (IsStablyPseudoCoherent.of_projective (A := A)).isNaturallyComplete_tensor⟩

/-- Over a strongly noetherian Tate ring, `m`-fpd modules are stably `m`-fpd (Kedlaya–Liu II,
remark after Definition 2.4.1). -/
theorem of_isStronglyNoetherian [IsTateRing A] [IsStronglyNoetherian A]
    (h : Module.IsFPD A M m) : IsStablyFPD A M m :=
  have := h.isPseudoCoherentOver.finite
  ⟨h, fun P T s hden hT ↦ P.isNaturallyComplete_ratLoc_tensor T s hden hT⟩

end IsStablyFPD

end FPD

end TauCeti.Huber
