/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.Unramified
public import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale
public import TauCeti.RingTheory.Huber.Pair.Finite.Basic
import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Huber.ClosedSubmodule
import TauCeti.RingTheory.Huber.FiniteModuleTopology
import TauCeti.RingTheory.Huber.OpenMapping
import TauCeti.RingTheory.Huber.Pair.Finite.MonicRelation
import TauCeti.Topology.Algebra.Module.Finite
import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Infinitesimal lifting for morphisms of Huber pairs

Huber defines unramified, smooth and étale morphisms of adic spaces by infinitesimal lifting
(Huber 1996, Definition 1.6.5): for a morphism `φ : (A, A⁺) → (B, B⁺)` of Huber pairs, a test
pair `(C, C⁺)` and an ideal `I ⊆ C` of square zero, one asks whether every morphism
`(B, B⁺) → (C ⧸ I, (C ⧸ I)⁺)` under `(A, A⁺)` lifts to `(B, B⁺) → (C, C⁺)`, uniquely or at all.
This file records these three lifting conditions for a single morphism of Huber pairs. The test
pairs range over complete Hausdorff Huber rings `C` and closed ideals `I` of square zero, the
quotient `C ⧸ I` carrying the quotient pair `Pair.quotient`; a non-closed ideal would give a
non-Hausdorff quotient, which is not a test object for adic spaces. The test rings live in the
universe of `B`.

* `TauCeti.Huber.Pair.Hom.IsFormallyUnramified`: lifts are unique.
* `TauCeti.Huber.Pair.Hom.IsFormallySmooth`: lifts exist.
* `TauCeti.Huber.Pair.Hom.IsFormallyEtale`: lifts exist and are unique.

These are the affinoid cores of Huber's unramified, smooth and étale morphisms, which add a
finiteness condition (locally of finite type, respectively of finite presentation).

## Main results

* `TauCeti.Huber.Pair.Hom.isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth`: étale
  is smooth and unramified.
* `TauCeti.Huber.Pair.Hom.isFormallyEtale_id` and the composition lemmas
  `IsFormallyUnramified.comp`, `IsFormallySmooth.comp`, `IsFormallyEtale.comp`, with the
  cancellation lemmas `IsFormallyUnramified.of_comp` and `IsFormallyEtale.of_comp`.
* `TauCeti.Huber.Pair.Hom.isFormallyUnramified_of_surjective`: surjective morphisms, for instance
  quotient maps, are formally unramified.
* `TauCeti.Huber.Pair.Hom.not_isFormallySmooth_quotientHom`: the quotient of a complete Hausdorff
  Huber pair by a nonzero ideal of square zero is unramified but not formally smooth, since the
  identity does not factor through it.
* `TauCeti.Huber.Pair.Hom.isFormallyUnramified_of_formallyUnramified`: a morphism with formally
  unramified ring map is formally unramified.
* `TauCeti.Huber.Pair.Hom.IsFinite.isFormallyUnramified_iff`: the converse holds for finite
  morphisms of complete Hausdorff Huber pairs over a noetherian Tate ring.
* `TauCeti.Huber.Pair.Hom.IsFiniteEtale.isFormallyEtale`: finite étale morphisms of Huber pairs are
  formally étale.
* `TauCeti.Huber.Pair.Hom.isFormallyUnramified_ofDiscrete_iff`,
  `isFormallySmooth_ofDiscrete_iff`, `isFormallyEtale_ofDiscrete_iff`: on discrete Huber pairs
  the three conditions are Mathlib's `RingHom.FormallyUnramified`, `RingHom.FormallySmooth` and
  `RingHom.FormallyEtale`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of Mathematics
  E30 (1996), §1.6, Definition 1.6.5 and Proposition 1.6.6(i).
-/

public section

namespace TauCeti.Huber.Pair

universe u v

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  {B : Type v} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {S : Pair A} {T : Pair B}

namespace Hom

/-- A morphism `φ : (A, A⁺) → (B, B⁺)` of Huber pairs is *formally unramified* if lifts along
square-zero thickenings are unique: for every complete Hausdorff Huber pair `(C, C⁺)` and every
closed ideal `I ⊆ C` with `I² = 0`, two morphisms `(B, B⁺) → (C, C⁺)` that agree on `(A, A⁺)` and
after reduction to `(C ⧸ I, (C ⧸ I)⁺)` are equal (Huber 1996, Definition 1.6.5, for affinoid
test objects). -/
def IsFormallyUnramified (φ : Hom S T) : Prop :=
  ∀ (C : Type v) [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsHuberRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (I : Ideal C),
    IsClosed (I : Set C) → I ^ 2 = ⊥ → ∀ g₁ g₂ : Hom T U, g₁.comp φ = g₂.comp φ →
      (quotientHom U I).comp g₁ = (quotientHom U I).comp g₂ → g₁ = g₂

/-- A morphism `φ : (A, A⁺) → (B, B⁺)` of Huber pairs is *formally smooth* if lifts along
square-zero thickenings exist: for every complete Hausdorff Huber pair `(C, C⁺)`, every closed ideal
`I ⊆ C` with `I² = 0`, every `a : (A, A⁺) → (C, C⁺)` and every `b : (B, B⁺) → (C ⧸ I, (C ⧸ I)⁺)`
with `b ∘ φ` the reduction of `a`, there is `g : (B, B⁺) → (C, C⁺)` with `g ∘ φ = a` reducing to
`b` (Huber 1996, Definition 1.6.5, for affinoid test objects). -/
def IsFormallySmooth (φ : Hom S T) : Prop :=
  ∀ (C : Type v) [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsHuberRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (I : Ideal C),
    IsClosed (I : Set C) → I ^ 2 = ⊥ → ∀ (a : Hom S U) (b : Hom T (U.quotient I)),
      b.comp φ = (quotientHom U I).comp a →
        ∃ g : Hom T U, g.comp φ = a ∧ (quotientHom U I).comp g = b

/-- A morphism `φ : (A, A⁺) → (B, B⁺)` of Huber pairs is *formally étale* if lifts along
square-zero thickenings exist and are unique, in the sense of `Pair.Hom.IsFormallySmooth` (Huber
1996, Definition 1.6.5, for affinoid test objects). -/
def IsFormallyEtale (φ : Hom S T) : Prop :=
  ∀ (C : Type v) [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsHuberRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (I : Ideal C),
    IsClosed (I : Set C) → I ^ 2 = ⊥ → ∀ (a : Hom S U) (b : Hom T (U.quotient I)),
      b.comp φ = (quotientHom U I).comp a →
        ∃! g : Hom T U, g.comp φ = a ∧ (quotientHom U I).comp g = b

variable {φ : Hom S T}

/-- Unfolding lemma for `Pair.Hom.IsFormallyUnramified`. -/
theorem isFormallyUnramified_iff : φ.IsFormallyUnramified ↔
    ∀ (C : Type v) [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
      [IsHuberRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (I : Ideal C),
      IsClosed (I : Set C) → I ^ 2 = ⊥ → ∀ g₁ g₂ : Hom T U, g₁.comp φ = g₂.comp φ →
        (quotientHom U I).comp g₁ = (quotientHom U I).comp g₂ → g₁ = g₂ :=
  Iff.rfl

/-- Unfolding lemma for `Pair.Hom.IsFormallySmooth`. -/
theorem isFormallySmooth_iff : φ.IsFormallySmooth ↔
    ∀ (C : Type v) [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
      [IsHuberRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (I : Ideal C),
      IsClosed (I : Set C) → I ^ 2 = ⊥ → ∀ (a : Hom S U) (b : Hom T (U.quotient I)),
        b.comp φ = (quotientHom U I).comp a →
          ∃ g : Hom T U, g.comp φ = a ∧ (quotientHom U I).comp g = b :=
  Iff.rfl

/-- Unfolding lemma for `Pair.Hom.IsFormallyEtale`. -/
theorem isFormallyEtale_iff : φ.IsFormallyEtale ↔
    ∀ (C : Type v) [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
      [IsHuberRing C] [CompleteSpace C] [T2Space C] (U : Pair C) (I : Ideal C),
      IsClosed (I : Set C) → I ^ 2 = ⊥ → ∀ (a : Hom S U) (b : Hom T (U.quotient I)),
        b.comp φ = (quotientHom U I).comp a →
          ∃! g : Hom T U, g.comp φ = a ∧ (quotientHom U I).comp g = b :=
  Iff.rfl

variable {C : Type v} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsHuberRing C] [CompleteSpace C] [T2Space C] {U : Pair C} {I : Ideal C}

/-- Uniqueness of lifts for a formally unramified morphism. -/
theorem IsFormallyUnramified.eq_of_sqZero_quotient (hφ : φ.IsFormallyUnramified)
    (hIc : IsClosed (I : Set C)) (hI : I ^ 2 = ⊥) {g₁ g₂ : Hom T U}
    (h₁ : g₁.comp φ = g₂.comp φ) (h₂ : (quotientHom U I).comp g₁ = (quotientHom U I).comp g₂) :
    g₁ = g₂ :=
  hφ C U I hIc hI g₁ g₂ h₁ h₂

/-- Existence of lifts for a formally smooth morphism. -/
theorem IsFormallySmooth.exists_of_sqZero_quotient (hφ : φ.IsFormallySmooth)
    (hIc : IsClosed (I : Set C)) (hI : I ^ 2 = ⊥) (a : Hom S U) (b : Hom T (U.quotient I))
    (hab : b.comp φ = (quotientHom U I).comp a) :
    ∃ g : Hom T U, g.comp φ = a ∧ (quotientHom U I).comp g = b :=
  hφ C U I hIc hI a b hab

/-- Existence and uniqueness of lifts for a formally étale morphism. -/
theorem IsFormallyEtale.existsUnique_of_sqZero_quotient (hφ : φ.IsFormallyEtale)
    (hIc : IsClosed (I : Set C)) (hI : I ^ 2 = ⊥) (a : Hom S U) (b : Hom T (U.quotient I))
    (hab : b.comp φ = (quotientHom U I).comp a) :
    ∃! g : Hom T U, g.comp φ = a ∧ (quotientHom U I).comp g = b :=
  hφ C U I hIc hI a b hab

/-- **Formally étale is formally unramified and formally smooth.** -/
theorem isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth :
    φ.IsFormallyEtale ↔ φ.IsFormallyUnramified ∧ φ.IsFormallySmooth := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu, hs⟩ ↦ ?_⟩
  · intro C _ _ _ _ _ _ _ U I hIc hI g₁ g₂ h₁ h₂
    exact (h.existsUnique_of_sqZero_quotient hIc hI (g₁.comp φ) ((quotientHom U I).comp g₁)
      (by rw [comp_assoc])).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
  · intro C _ _ _ _ _ _ _ U I hIc hI a b hab
    exact (h.existsUnique_of_sqZero_quotient hIc hI a b hab).exists
  · intro C _ _ _ _ _ _ _ U I hIc hI a b hab
    obtain ⟨g, hg⟩ := hs.exists_of_sqZero_quotient hIc hI a b hab
    exact ⟨g, hg, fun g' hg' ↦ hu.eq_of_sqZero_quotient hIc hI (hg'.1.trans hg.1.symm)
      (hg'.2.trans hg.2.symm)⟩

/-- A formally étale morphism is formally unramified. -/
theorem IsFormallyEtale.isFormallyUnramified (hφ : φ.IsFormallyEtale) :
    φ.IsFormallyUnramified :=
  (isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth.mp hφ).1

/-- A formally étale morphism is formally smooth. -/
theorem IsFormallyEtale.isFormallySmooth (hφ : φ.IsFormallyEtale) : φ.IsFormallySmooth :=
  (isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth.mp hφ).2

/-- **The identity of a Huber pair is formally étale**: the unique lift is `a` itself. -/
theorem isFormallyEtale_id (T : Pair B) : (Hom.id T).IsFormallyEtale := by
  intro C _ _ _ _ _ _ _ U I _ _ a b hab
  exact ⟨a, ⟨comp_id a, by simpa using hab.symm⟩, fun g hg ↦ by simpa using hg.1⟩

/-- **Surjective morphisms are formally unramified**: a morphism out of `(B, B⁺)` is determined by
its composite with a surjection onto `B`. -/
theorem isFormallyUnramified_of_surjective (hφ : Function.Surjective φ.toRingHom) :
    φ.IsFormallyUnramified := by
  intro C _ _ _ _ _ _ _ U I _ _ g₁ g₂ h₁ _
  exact Hom.ext <| (RingHom.cancel_right hφ).mp (by simpa using congrArg Hom.toRingHom h₁)

/-- The quotient map of a Huber pair is formally unramified. -/
theorem isFormallyUnramified_quotientHom (J : Ideal B) : (quotientHom T J).IsFormallyUnramified :=
  isFormallyUnramified_of_surjective <| by
    rw [toRingHom_quotientHom]
    exact Ideal.Quotient.mk_surjective

/-- A morphism of Huber pairs whose underlying ring map is formally unramified is formally
unramified. -/
theorem isFormallyUnramified_of_formallyUnramified (hφ : φ.toRingHom.FormallyUnramified) :
    φ.IsFormallyUnramified :=
  fun _ _ _ _ _ _ _ _ _ _ _ hI _ _ ↦ eq_of_sqZero_quotient_of_formallyUnramified hφ hI

section Comp

variable {D : Type v} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  {V : Pair D} {ψ : Hom T V}

/-- **Composites of formally unramified morphisms are formally unramified.** -/
theorem IsFormallyUnramified.comp (hψ : ψ.IsFormallyUnramified) (hφ : φ.IsFormallyUnramified) :
    (ψ.comp φ).IsFormallyUnramified := by
  intro C _ _ _ _ _ _ _ U I hIc hI g₁ g₂ h₁ h₂
  refine hψ.eq_of_sqZero_quotient hIc hI (hφ.eq_of_sqZero_quotient hIc hI ?_ ?_) h₂
  · simpa only [comp_assoc] using h₁
  · simp only [← comp_assoc, h₂]

/-- **Composites of formally smooth morphisms are formally smooth**: lift first along `φ`, then
along `ψ`. -/
theorem IsFormallySmooth.comp (hψ : ψ.IsFormallySmooth) (hφ : φ.IsFormallySmooth) :
    (ψ.comp φ).IsFormallySmooth := by
  intro C _ _ _ _ _ _ _ U I hIc hI a b hab
  obtain ⟨g, hgφ, hgb⟩ :=
    hφ.exists_of_sqZero_quotient hIc hI a (b.comp ψ) (by rw [comp_assoc, hab])
  obtain ⟨h, hhψ, hhb⟩ := hψ.exists_of_sqZero_quotient hIc hI g b hgb.symm
  exact ⟨h, by rw [← comp_assoc, hhψ, hgφ], hhb⟩

/-- **Composites of formally étale morphisms are formally étale.** -/
theorem IsFormallyEtale.comp (hψ : ψ.IsFormallyEtale) (hφ : φ.IsFormallyEtale) :
    (ψ.comp φ).IsFormallyEtale :=
  isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth.mpr
    ⟨hψ.isFormallyUnramified.comp hφ.isFormallyUnramified,
    hψ.isFormallySmooth.comp hφ.isFormallySmooth⟩

/-- If `ψ ∘ φ` is formally unramified, so is `ψ`. -/
theorem IsFormallyUnramified.of_comp (h : (ψ.comp φ).IsFormallyUnramified) :
    ψ.IsFormallyUnramified := by
  intro C _ _ _ _ _ _ _ U I hIc hI g₁ g₂ h₁ h₂
  exact h.eq_of_sqZero_quotient hIc hI (by simp only [← comp_assoc, h₁]) h₂

/-- If `ψ ∘ φ` is formally étale and `φ` is formally unramified, then `ψ` is formally étale: the
lift along `ψ ∘ φ` of `a ∘ φ` is a lift of `a` along `ψ`, because two morphisms out of `(B, B⁺)`
agreeing on `(A, A⁺)` and modulo `I` agree. -/
theorem IsFormallyEtale.of_comp (h : (ψ.comp φ).IsFormallyEtale) (hφ : φ.IsFormallyUnramified) :
    ψ.IsFormallyEtale := by
  intro C _ _ _ _ _ _ _ U I hIc hI a b hab
  obtain ⟨g, ⟨hgφ, hgb⟩, hg⟩ := h.existsUnique_of_sqZero_quotient hIc hI (a.comp φ) b
    (by rw [← comp_assoc, hab, comp_assoc])
  have hgψ : g.comp ψ = a := hφ.eq_of_sqZero_quotient hIc hI (by rw [comp_assoc, hgφ])
    (by rw [← comp_assoc, hgb, hab])
  exact ⟨g, ⟨hgψ, hgb⟩, fun g' hg' ↦ hg g' ⟨by rw [← comp_assoc, hg'.1], hg'.2⟩⟩

end Comp

/-- **Finite étale morphisms of Huber pairs are formally étale**
(`Pair.Hom.IsFiniteEtale.existsUnique_of_sqZero_quotient`). -/
theorem IsFiniteEtale.isFormallyEtale (hφ : φ.IsFiniteEtale) : φ.IsFormallyEtale := by
  intro C _ _ _ _ _ _ _ U I _ hI a b hab
  exact hφ.existsUnique_of_sqZero_quotient hI a b hab

section Quotient

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsHuberRing R] [CompleteSpace R] [T2Space R]

/-- **The quotient by a nonzero ideal of square zero is not formally smooth.** For a complete
Hausdorff Huber pair `(R, R⁺)` and an ideal `J ≠ 0` with `J² = 0`, the quotient morphism
`(R, R⁺) → (R ⧸ J, (R ⧸ J)⁺)` is not formally smooth: the identity of `(R, R⁺)` has no lift
along it. -/
theorem not_isFormallySmooth_quotientHom (S : Pair R) {J : Ideal R} (hJ : J ^ 2 = ⊥)
    (hJ0 : J ≠ ⊥) : ¬ (quotientHom S J).IsFormallySmooth := by
  intro h
  let b : Hom (S.quotient J) (S.quotient J.closure) :=
    (quotientHom S J.closure).quotientLift J (by
      rw [toRingHom_quotientHom, Ideal.mk_ker]
      intro x hx
      rw [← SetLike.mem_coe, Ideal.coe_closure]
      exact subset_closure hx)
  obtain ⟨g, hg, -⟩ := h.exists_of_sqZero_quotient
    (by rw [Ideal.coe_closure]; exact isClosed_closure) (Ideal.closure_pow_eq_bot hJ) (Hom.id S) b
    (by rw [quotientLift_comp_quotientHom, comp_id])
  refine hJ0 (eq_bot_iff.mpr fun x hx ↦ ?_)
  have hx' := congr(($hg).toRingHom x)
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_quotientHom, toRingHom_id,
    RingHom.id_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero] at hx'
  exact Ideal.mem_bot.mpr hx'.symm

/-- The quotient by a nonzero ideal of square zero is not formally étale. -/
theorem not_isFormallyEtale_quotientHom (S : Pair R) {J : Ideal R} (hJ : J ^ 2 = ⊥)
    (hJ0 : J ≠ ⊥) : ¬ (quotientHom S J).IsFormallyEtale :=
  fun h ↦ not_isFormallySmooth_quotientHom S hJ hJ0 h.isFormallySmooth

end Quotient

section Finite

open KaehlerDifferential TensorProduct

/-- If `b ⊗ 1` and `1 ⊗ b` agree modulo the square of the kernel of the multiplication
`B ⊗[A] B → B` for every `b`, then every differential `D b` vanishes, so `B` is formally unramified
over `A`. -/
private theorem formallyUnramified_of_mk_tmul_one_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (h : ∀ b : B, Ideal.Quotient.mk (KaehlerDifferential.ideal A B ^ 2) (b ⊗ₜ[A] 1) =
      Ideal.Quotient.mk (KaehlerDifferential.ideal A B ^ 2) (1 ⊗ₜ[A] b)) :
    Algebra.FormallyUnramified A B := by
  have hD : Set.range (D A B) ⊆ {0} := by
    rintro _ ⟨b, rfl⟩
    rw [Set.mem_singleton_iff, D_apply]
    -- `Ω[B⁄A]` is by definition the cotangent space of the ideal `KaehlerDifferential.ideal A B`.
    exact (Ideal.toCotangent_eq_zero _ _).mpr (Ideal.Quotient.eq.mp (h b).symm)
  refine ⟨subsingleton_of_forall_eq 0 fun ω ↦ ?_⟩
  have hω : ω ∈ Submodule.span B (Set.range (D A B)) := by
    simp only [span_range_derivation, Submodule.mem_top]
  rwa [Submodule.span_eq_bot.mpr hD, Submodule.mem_bot] at hω

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [IsNoetherianRing A] [CompleteSpace A] [T2Space A]
  {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsHuberRing B] [CompleteSpace B] [T2Space B] {S : Pair A} {T : Pair B} {φ : Hom S T}

/-- **The finite comparison.** A finite morphism of complete Hausdorff Huber pairs over a
noetherian Tate ring is formally unramified if and only if its ring map is formally unramified. -/
theorem IsFinite.isFormallyUnramified_iff (hφ : φ.IsFinite) :
    φ.IsFormallyUnramified ↔ φ.toRingHom.FormallyUnramified := by
  refine ⟨fun h ↦ ?_, isFormallyUnramified_of_formallyUnramified⟩
  let _ := φ.toRingHom.toAlgebra
  have : Module.Finite A B := hφ.finite
  have : ContinuousSMul A B := continuousSMul_of_algebraMap A B φ.continuous_toRingHom
  have : (uniformity B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : IsModuleTopology A B := IsTateRing.isModuleTopology
  -- The test ring is `C = (B ⊗[A] B) ⧸ J²`, with `J` the kernel of the multiplication.
  let J : Ideal (B ⊗[A] B) := KaehlerDifferential.ideal A B
  let C := (B ⊗[A] B) ⧸ J ^ 2
  let _ : TopologicalSpace C := moduleTopology A C
  have : IsModuleTopology A C := ⟨rfl⟩
  have : IsTopologicalRing C := IsModuleTopology.isTopologicalRing A C
  have : IsTateRing C := IsTateRing.of_isModuleTopology (A := A) (B := C)
  let _ : UniformSpace C := IsTopologicalAddGroup.rightUniformSpace C
  have : IsUniformAddGroup C := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace C := completeSpace_of_isModuleTopology (A := A)
  have : T2Space C := IsTateRing.t2Space_moduleTopology (A := A) (M := C)
  have : IsNoetherianRing C := IsNoetherianRing.of_finite A C
  -- `T` is the Huber pair of the finite algebra `B`, so `A`-algebra maps out of `B` lift.
  let e : Hom T (S.finiteAlgebra B) :=
    { toRingHom := RingHom.id B
      continuous_toRingHom := continuous_id
      map_mem_plus := fun b hb ↦ (S.mem_finiteAlgebra_plus B).mpr (hφ.isIntegral_plus b hb) }
  let g (f : B →ₐ[A] C) : Hom T (S.finiteAlgebra C) :=
    (finiteAlgebra.lift (finiteAlgebra.algebraHom S C) (finiteAlgebra.algebraHom_toRingHom ..)
      f).comp e
  let f₁ : B →ₐ[A] C := (Ideal.Quotient.mkₐ A (J ^ 2)).comp Algebra.TensorProduct.includeLeft
  let f₂ : B →ₐ[A] C := (Ideal.Quotient.mkₐ A (J ^ 2)).comp Algebra.TensorProduct.includeRight
  have hf₁ (b : B) : f₁ b = Ideal.Quotient.mk (J ^ 2) (b ⊗ₜ 1) := by simp [f₁]
  have hf₂ (b : B) : f₂ b = Ideal.Quotient.mk (J ^ 2) (1 ⊗ₜ b) := by simp [f₂]
  have hgv (f : B →ₐ[A] C) (b : B) : (g f).toRingHom b = f b := by simp [g, e]
  have hg : g f₁ = g f₂ := by
    refine h C (S.finiteAlgebra C) J.cotangentIdeal
      ((isNoetherianRing_iff_forall_isClosed (A := C)).mp ‹_› _) J.cotangentIdeal_square
      _ _ (Hom.ext (RingHom.ext fun a ↦ ?_)) (Hom.ext (RingHom.ext fun b ↦ ?_))
    · simp only [toRingHom_comp, RingHom.comp_apply, hgv]
      rw [← RingHom.algebraMap_toAlgebra φ.toRingHom, f₁.commutes, f₂.commutes]
    · simp only [toRingHom_comp, toRingHom_quotientHom, RingHom.comp_apply, hgv]
      rw [Ideal.Quotient.eq, hf₁, hf₂, ← map_sub, Ideal.mk_mem_cotangentIdeal, ← neg_sub]
      exact J.neg_mem (one_smul_sub_smul_one_mem_ideal A b)
  refine formallyUnramified_of_mk_tmul_one_eq fun b ↦ ?_
  have hgb := congr(($hg).toRingHom b)
  rwa [hgv, hgv, hf₁, hf₂] at hgb

end Finite

section Discrete

/-! ### Discrete Huber pairs

On discrete Huber pairs `(A, A)` and `(B, B)`, the three lifting conditions are the algebraic ones:
every ring map out of a discrete ring is continuous, a lift of a morphism into a quotient pair
carries `B⁺ = B` into `C⁺` because the square-zero ideal lies in `C⁺` (`Pair.Hom.liftQuotient`),
and conversely every square-zero thickening of rings is a test object once given the discrete
topology. -/

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A] [CommRing B]
  [TopologicalSpace B] [DiscreteTopology B]

/-- Every ring map into a quotient by an ideal is a morphism of Huber pairs from a discrete pair
into the quotient of the discrete pair. -/
private def ofDiscreteQuotient {E : Type*} [CommRing E] [TopologicalSpace E] [DiscreteTopology E]
    (I : Ideal E) (f : B →+* E ⧸ I) :
    Hom (discrete B) ((discrete E).quotient I) where
  toRingHom := f
  continuous_toRingHom := continuous_of_discreteTopology
  map_mem_plus b _ := by
    obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (f b)
    have := (quotientHom (discrete E) I).map_mem_plus e
      (by rw [discrete_plus]; exact Subring.mem_top e)
    rwa [toRingHom_quotientHom, he] at this

/-- On discrete Huber pairs, formal unramifiedness is Mathlib's `Algebra.FormallyUnramified`. -/
private theorem isFormallyUnramified_ofDiscrete_algebraMap_iff [Algebra A B] :
    (Hom.ofDiscrete (algebraMap A B)).IsFormallyUnramified ↔ Algebra.FormallyUnramified A B := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  refine ⟨fun h E _ _ I hI f₁ f₂ hf ↦ ?_, fun h ↦ ?_⟩
  · -- a square-zero thickening of rings is a test object once given the discrete topology
    let _ : UniformSpace E := ⊥
    have := h.eq_of_sqZero_quotient (U := discrete E) (isClosed_discrete _) hI
      (g₁ := Hom.ofDiscrete f₁.toRingHom) (g₂ := Hom.ofDiscrete f₂.toRingHom)
      (Hom.ext (by ext; simp)) (Hom.ext (RingHom.ext fun b ↦ by simpa using AlgHom.congr_fun hf b))
    exact AlgHom.ext fun b ↦ by simpa using congr(($this).toRingHom b)
  · refine isFormallyUnramified_of_formallyUnramified ?_
    simpa using RingHom.formallyUnramified_algebraMap.mpr
      (Algebra.FormallyUnramified.iff_comp_injective.mpr h)

private theorem isFormallySmooth_ofDiscrete_algebraMap_iff [Algebra A B] :
    (Hom.ofDiscrete (algebraMap A B)).IsFormallySmooth ↔ Algebra.FormallySmooth A B := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  refine ⟨fun h E _ _ I hI f ↦ ?_, fun h ↦ ?_⟩
  · -- a square-zero thickening of rings is a test object once given the discrete topology
    let _ : UniformSpace E := ⊥
    obtain ⟨g, hgφ, hgb⟩ := h.exists_of_sqZero_quotient (U := discrete E) (isClosed_discrete _) hI
      (Hom.ofDiscrete (algebraMap A E)) (ofDiscreteQuotient I f.toRingHom)
      (Hom.ext (by ext; simp [ofDiscreteQuotient]))
    have hg (x : A) : g.toRingHom (algebraMap A B x) = algebraMap A E x := by
      simpa using congr(($hgφ).toRingHom x)
    refine ⟨{ toRingHom := g.toRingHom, commutes' := hg }, AlgHom.ext fun x ↦ ?_⟩
    simpa [ofDiscreteQuotient] using congr(($hgb).toRingHom x)
  · -- lift algebraically, then upgrade the lift to a morphism of Huber pairs
    intro C _ _ _ _ _ _ _ U I _ hI a b hab
    let _ := a.toRingHom.toAlgebra
    have hf (x : A) : b.toRingHom (algebraMap A B x) = algebraMap A (C ⧸ I) x := by
      rw [IsScalarTower.algebraMap_apply A C (C ⧸ I), Ideal.Quotient.algebraMap_eq,
        RingHom.algebraMap_toAlgebra]
      simpa using congr(($hab).toRingHom x)
    obtain ⟨g, hg⟩ := h I hI { toRingHom := b.toRingHom, commutes' := hf }
    refine ⟨b.liftQuotient (coe_subset_plus_of_sq_eq_bot U hI) g.toRingHom
      continuous_of_discreteTopology (RingHom.ext fun x ↦ by simpa using AlgHom.congr_fun hg x),
      Hom.ext (RingHom.ext fun x ↦ ?_), by simp⟩
    simp only [toRingHom_comp, toRingHom_liftQuotient, toRingHom_ofDiscrete, RingHom.comp_apply]
    exact g.commutes x

/-- On discrete Huber pairs, formal unramifiedness of `Pair.Hom.ofDiscrete φ` is Mathlib's
`RingHom.FormallyUnramified φ`. -/
theorem isFormallyUnramified_ofDiscrete_iff (φ : A →+* B) :
    (Hom.ofDiscrete φ).IsFormallyUnramified ↔ φ.FormallyUnramified := by
  let _ := φ.toAlgebra
  rw [← φ.algebraMap_toAlgebra, RingHom.formallyUnramified_algebraMap]
  exact isFormallyUnramified_ofDiscrete_algebraMap_iff

/-- On discrete Huber pairs, formal smoothness of `Pair.Hom.ofDiscrete φ` is Mathlib's
`RingHom.FormallySmooth φ`. This is the lifting-level form of the comparison over a discrete base
in Huber 1996, Proposition 1.6.6(i). -/
theorem isFormallySmooth_ofDiscrete_iff (φ : A →+* B) :
    (Hom.ofDiscrete φ).IsFormallySmooth ↔ φ.FormallySmooth := by
  let _ := φ.toAlgebra
  rw [← φ.algebraMap_toAlgebra, RingHom.formallySmooth_algebraMap]
  exact isFormallySmooth_ofDiscrete_algebraMap_iff

/-- On discrete Huber pairs, formal étaleness of `Pair.Hom.ofDiscrete φ` is Mathlib's
`RingHom.FormallyEtale φ`. -/
theorem isFormallyEtale_ofDiscrete_iff (φ : A →+* B) :
    (Hom.ofDiscrete φ).IsFormallyEtale ↔ φ.FormallyEtale := by
  let _ := φ.toAlgebra
  rw [isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth,
    isFormallyUnramified_ofDiscrete_iff, isFormallySmooth_ofDiscrete_iff,
    ← φ.algebraMap_toAlgebra, RingHom.formallyUnramified_algebraMap,
    RingHom.formallySmooth_algebraMap, RingHom.formallyEtale_algebraMap,
    Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth]

end Discrete

end Hom

end TauCeti.Huber.Pair
