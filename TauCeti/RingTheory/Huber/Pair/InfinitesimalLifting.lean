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

* `TauCeti.Huber.Pair.comap_quotient_plus`: if `I ⊆ C⁺`, the plus ring of `(C ⧸ I, (C ⧸ I)⁺)`
  pulls back to `C⁺`. In particular a continuous ring map lifting a morphism into the quotient pair
  along a square-zero ideal is a morphism of Huber pairs (`Pair.Hom.liftQuotient`).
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

section QuotientPlus

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]

/-- If `I ⊆ C⁺`, an element of `C` lies in `C⁺` exactly when its image lies in the plus ring of the
quotient pair `(C ⧸ I, (C ⧸ I)⁺)`. This applies to every ideal of square zero
(`Pair.coe_subset_plus_of_sq_eq_bot`). -/
theorem comap_quotient_plus (U : Pair C) {I : Ideal C} (hI : (I : Set C) ⊆ U.plus) :
    (U.quotient I).plus.comap (Ideal.Quotient.mk I) = U.plus := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa using (quotientHom U I).map_mem_plus x hx⟩
  rcases subsingleton_or_nontrivial (C ⧸ I) with hC | hC
  · -- `I = ⊤`, so `C⁺ = C`
    exact hI (Ideal.Quotient.subsingleton_iff.mp hC ▸ Submodule.mem_top)
  rw [Subring.mem_comap, quotient_plus, Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx
  have := U.isRingOfIntegralElements.isIntegrallyClosedIn
  refine Subring.isIntegrallyClosedIn_iff.mp this ?_
  -- lift a monic equation `p(mk x) = 0` over the image of `C⁺` to a monic `q` over `C⁺`
  let R' := U.plus.map (Ideal.Quotient.mk I)
  let ψ : U.plus →+* R' := ((Ideal.Quotient.mk I).comp U.plus.subtype).codRestrict R'
    fun y ↦ Subring.mem_map.mpr ⟨y, y.property, rfl⟩
  have hψ : Function.Surjective ψ := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have : Nontrivial C := (Ideal.Quotient.mk I).domain_nontrivial
  obtain ⟨p, hpm, hp⟩ := hx
  obtain ⟨q, hqp, -, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective hψ p) hpm
  -- `y = q(x)` maps to `p(mk x) = 0`, so it lies in `I ⊆ C⁺`
  set y := q.eval₂ U.plus.subtype x with hy_def
  have hmk : Ideal.Quotient.mk I y = 0 := by
    have hcomp : (algebraMap R' (C ⧸ I)).comp ψ = (Ideal.Quotient.mk I).comp U.plus.subtype :=
      RingHom.ext fun _ ↦ rfl
    rw [hy_def, Polynomial.hom_eval₂, ← hcomp, ← Polynomial.eval₂_map, hqp, hp]
  have hyI : y ∈ U.plus := hI (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  have hq0 : q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hqm h0, Polynomial.eval₂_one] at hy_def
    rw [hy_def, map_one] at hmk
    exact one_ne_zero hmk
  -- so `x` is a root of the monic polynomial `q - q(x)` over `C⁺`
  refine ⟨q - Polynomial.C ⟨y, hyI⟩, hqm.sub_of_left ?_, ?_⟩
  · exact (Polynomial.degree_C_le).trans_lt
      (by rwa [Polynomial.degree_eq_natDegree hqm.ne_zero, Nat.cast_pos, Nat.pos_iff_ne_zero])
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_C]
    exact sub_eq_zero.mpr hy_def.symm

/-- An ideal of square zero consists of nilpotent elements, so it lies in every ring of integral
elements. -/
theorem coe_subset_plus_of_sq_eq_bot (U : Pair C) {I : Ideal C} (hI : I ^ 2 = ⊥) :
    (I : Set C) ⊆ U.plus := fun x hx ↦ by
  have hx2 : x ^ 2 = 0 := by
    rw [← Ideal.mem_bot, ← hI]
    exact Ideal.pow_mem_pow hx 2
  exact U.isRingOfIntegralElements.mem_of_pow_mem two_pos (hx2 ▸ U.plus.zero_mem)

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  {T : Pair B} {U : Pair C} {I : Ideal C}

/-- A continuous ring map `g : B → C` lifting a morphism `b : (B, B⁺) → (C ⧸ I, (C ⧸ I)⁺)` along an
ideal `I ⊆ C⁺` is a morphism of Huber pairs `(B, B⁺) → (C, C⁺)`: by `Pair.comap_quotient_plus`, it
carries `B⁺` into `C⁺`. -/
def Hom.liftQuotient (b : Hom T (U.quotient I)) (hI : (I : Set C) ⊆ U.plus) (g : B →+* C)
    (hg : Continuous g) (hgb : (Ideal.Quotient.mk I).comp g = b.toRingHom) : Hom T U where
  toRingHom := g
  continuous_toRingHom := hg
  map_mem_plus t ht := by
    rw [← comap_quotient_plus U hI, Subring.mem_comap, ← RingHom.comp_apply, hgb]
    exact b.map_mem_plus t ht

/-- The ring map underlying `Pair.Hom.liftQuotient` is the given lift. -/
@[simp]
theorem Hom.toRingHom_liftQuotient (b : Hom T (U.quotient I)) (hI : (I : Set C) ⊆ U.plus)
    (g : B →+* C) (hg : Continuous g) (hgb : (Ideal.Quotient.mk I).comp g = b.toRingHom) :
    (b.liftQuotient hI g hg hgb).toRingHom = g := (rfl)

/-- The lift `Pair.Hom.liftQuotient` recovers the morphism into the quotient pair. -/
@[simp]
theorem Hom.quotientHom_comp_liftQuotient (b : Hom T (U.quotient I))
    (hI : (I : Set C) ⊆ U.plus) (g : B →+* C) (hg : Continuous g)
    (hgb : (Ideal.Quotient.mk I).comp g = b.toRingHom) :
    (quotientHom U I).comp (b.liftQuotient hI g hg hgb) = b :=
  Hom.ext (by simpa using hgb)

end QuotientPlus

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
  refine ⟨fun h ↦ ⟨fun C _ _ _ _ _ _ _ U I hIc hI g₁ g₂ h₁ h₂ ↦ ?_,
    fun C _ _ _ _ _ _ _ U I hIc hI a b hab ↦ (h C U I hIc hI a b hab).exists⟩,
    fun ⟨hu, hs⟩ C _ _ _ _ _ _ _ U I hIc hI a b hab ↦ ?_⟩
  · exact (h C U I hIc hI (g₁.comp φ) ((quotientHom U I).comp g₁)
      (by rw [comp_assoc])).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
  · obtain ⟨g, hg⟩ := hs C U I hIc hI a b hab
    exact ⟨g, hg, fun g' hg' ↦ hu C U I hIc hI g' g (hg'.1.trans hg.1.symm)
      (hg'.2.trans hg.2.symm)⟩

/-- A formally étale morphism is formally unramified. -/
theorem IsFormallyEtale.isFormallyUnramified (hφ : φ.IsFormallyEtale) :
    φ.IsFormallyUnramified :=
  (isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth.mp hφ).1

/-- A formally étale morphism is formally smooth. -/
theorem IsFormallyEtale.isFormallySmooth (hφ : φ.IsFormallyEtale) : φ.IsFormallySmooth :=
  (isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth.mp hφ).2

/-- **The identity is formally étale**: the unique lift of `b` is `b` itself, read through `a`. -/
theorem isFormallyEtale_id (T : Pair B) : (Hom.id T).IsFormallyEtale :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ a b hab ↦ ⟨a, ⟨comp_id a, by simpa using hab.symm⟩,
    fun g hg ↦ by simpa using hg.1⟩

/-- **Surjective morphisms are formally unramified**: a morphism out of `(B, B⁺)` is determined by
its composite with a surjection onto `B`. -/
theorem isFormallyUnramified_of_surjective (hφ : Function.Surjective φ.toRingHom) :
    φ.IsFormallyUnramified := fun _ _ _ _ _ _ _ _ _ _ _ _ g₁ g₂ h₁ _ ↦
  Hom.ext <| (RingHom.cancel_right hφ).mp (by simpa using congrArg Hom.toRingHom h₁)

/-- The quotient map of a Huber pair is formally unramified. -/
theorem isFormallyUnramified_quotientHom (J : Ideal B) : (quotientHom T J).IsFormallyUnramified :=
  isFormallyUnramified_of_surjective <| by
    rw [toRingHom_quotientHom]
    exact Ideal.Quotient.mk_surjective

section Comp

variable {D : Type v} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  {V : Pair D} {ψ : Hom T V}

/-- **Composites of formally unramified morphisms are formally unramified.** -/
theorem IsFormallyUnramified.comp (hψ : ψ.IsFormallyUnramified) (hφ : φ.IsFormallyUnramified) :
    (ψ.comp φ).IsFormallyUnramified := fun C _ _ _ _ _ _ _ U I hIc hI g₁ g₂ h₁ h₂ ↦ by
  refine hψ C U I hIc hI g₁ g₂ (hφ C U I hIc hI _ _ ?_ ?_) h₂
  · simpa only [comp_assoc] using h₁
  · simp only [← comp_assoc, h₂]

/-- **Composites of formally smooth morphisms are formally smooth**: lift first along `φ`, then
along `ψ`. -/
theorem IsFormallySmooth.comp (hψ : ψ.IsFormallySmooth) (hφ : φ.IsFormallySmooth) :
    (ψ.comp φ).IsFormallySmooth := fun C _ _ _ _ _ _ _ U I hIc hI a b hab ↦ by
  obtain ⟨g, hgφ, hgb⟩ := hφ C U I hIc hI a (b.comp ψ) (by rw [comp_assoc, hab])
  obtain ⟨h, hhψ, hhb⟩ := hψ C U I hIc hI g b hgb.symm
  exact ⟨h, by rw [← comp_assoc, hhψ, hgφ], hhb⟩

/-- **Composites of formally étale morphisms are formally étale.** -/
theorem IsFormallyEtale.comp (hψ : ψ.IsFormallyEtale) (hφ : φ.IsFormallyEtale) :
    (ψ.comp φ).IsFormallyEtale :=
  isFormallyEtale_iff_isFormallyUnramified_and_isFormallySmooth.mpr
    ⟨hψ.isFormallyUnramified.comp hφ.isFormallyUnramified,
    hψ.isFormallySmooth.comp hφ.isFormallySmooth⟩

/-- If `ψ ∘ φ` is formally unramified, so is `ψ`. -/
theorem IsFormallyUnramified.of_comp (h : (ψ.comp φ).IsFormallyUnramified) :
    ψ.IsFormallyUnramified := fun C _ _ _ _ _ _ _ U I hIc hI g₁ g₂ h₁ h₂ ↦
  h C U I hIc hI g₁ g₂ (by simp only [← comp_assoc, h₁]) h₂

/-- If `ψ ∘ φ` is formally étale and `φ` is formally unramified, then `ψ` is formally étale: the
lift along `ψ ∘ φ` of `a ∘ φ` is a lift of `a` along `ψ`, because two morphisms out of `(B, B⁺)`
agreeing on `(A, A⁺)` and modulo `I` agree. -/
theorem IsFormallyEtale.of_comp (h : (ψ.comp φ).IsFormallyEtale) (hφ : φ.IsFormallyUnramified) :
    ψ.IsFormallyEtale := fun C _ _ _ _ _ _ _ U I hIc hI a b hab ↦ by
  obtain ⟨g, ⟨hgφ, hgb⟩, hg⟩ := h C U I hIc hI (a.comp φ) b (by rw [← comp_assoc, hab, comp_assoc])
  have hgψ : g.comp ψ = a := hφ C U I hIc hI _ _ (by rw [comp_assoc, hgφ])
    (by rw [← comp_assoc, hgb, hab])
  exact ⟨g, ⟨hgψ, hgb⟩, fun g' hg' ↦ hg g' ⟨by rw [← comp_assoc, hg'.1], hg'.2⟩⟩

end Comp

/-- **Finite étale morphisms of Huber pairs are formally étale**
(`Pair.Hom.IsFiniteEtale.existsUnique_of_sqZero_quotient`). -/
theorem IsFiniteEtale.isFormallyEtale (hφ : φ.IsFiniteEtale) : φ.IsFormallyEtale :=
  fun _ _ _ _ _ _ _ _ _ _ _ hI a b hab ↦ hφ.existsUnique_of_sqZero_quotient hI a b hab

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
  obtain ⟨g, hg, -⟩ := h R S J.closure (by rw [Ideal.coe_closure]; exact isClosed_closure)
    (Ideal.closure_pow_eq_bot hJ) (Hom.id S) b (by rw [quotientLift_comp_quotientHom, comp_id])
  refine hJ0 (eq_bot_iff.mpr fun x hx ↦ ?_)
  have hx' := congrArg (fun f : Hom S S ↦ f.toRingHom x) hg
  simp only [toRingHom_comp, RingHom.comp_apply, toRingHom_quotientHom, toRingHom_id,
    RingHom.id_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero] at hx'
  exact Ideal.mem_bot.mpr hx'.symm

/-- The quotient by a nonzero ideal of square zero is not formally étale. -/
theorem not_isFormallyEtale_quotientHom (S : Pair R) {J : Ideal R} (hJ : J ^ 2 = ⊥)
    (hJ0 : J ≠ ⊥) : ¬ (quotientHom S J).IsFormallyEtale :=
  fun h ↦ not_isFormallySmooth_quotientHom S hJ hJ0 h.isFormallySmooth

end Quotient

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
  refine ⟨fun h E _ _ I hI f₁ f₂ hf ↦ ?_, fun h C _ _ _ _ _ _ _ U I _ hI g₁ g₂ h₁ h₂ ↦ ?_⟩
  · -- a square-zero thickening of rings is a test object once given the discrete topology
    let _ : UniformSpace E := ⊥
    have := h E (discrete E) I (isClosed_discrete _) hI (Hom.ofDiscrete f₁.toRingHom)
      (Hom.ofDiscrete f₂.toRingHom) (Hom.ext (by ext; simp))
      (Hom.ext (RingHom.ext fun b ↦ by simpa using AlgHom.congr_fun hf b))
    exact AlgHom.ext fun b ↦ by simpa using congrArg (fun g ↦ Hom.toRingHom g b) this
  · let _ := (g₁.toRingHom.comp (algebraMap A B)).toAlgebra
    have hg (x : A) : g₂.toRingHom (algebraMap A B x) = algebraMap A C x := by
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
      simpa using (RingHom.congr_fun (congrArg Hom.toRingHom h₁) x).symm
    have := h I hI (a₁ := { toRingHom := g₁.toRingHom, commutes' := fun _ ↦ rfl })
      (a₂ := { toRingHom := g₂.toRingHom, commutes' := hg })
      (AlgHom.ext fun b ↦ by simpa using RingHom.congr_fun (congrArg Hom.toRingHom h₂) b)
    exact Hom.ext (RingHom.ext fun b ↦ AlgHom.congr_fun this b)

/-- On discrete Huber pairs, formal smoothness is Mathlib's `Algebra.FormallySmooth`. -/
private theorem isFormallySmooth_ofDiscrete_algebraMap_iff [Algebra A B] :
    (Hom.ofDiscrete (algebraMap A B)).IsFormallySmooth ↔ Algebra.FormallySmooth A B := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  refine ⟨fun h E _ _ I hI f ↦ ?_, fun h C _ _ _ _ _ _ _ U I _ hI a b hab ↦ ?_⟩
  · -- a square-zero thickening of rings is a test object once given the discrete topology
    let _ : UniformSpace E := ⊥
    obtain ⟨g, hgφ, hgb⟩ := h E (discrete E) I (isClosed_discrete _) hI
      (Hom.ofDiscrete (algebraMap A E)) (ofDiscreteQuotient I f.toRingHom)
      (Hom.ext (by ext; simp [ofDiscreteQuotient]))
    have hg (x : A) : g.toRingHom (algebraMap A B x) = algebraMap A E x := by
      simpa using RingHom.congr_fun (congrArg Hom.toRingHom hgφ) x
    refine ⟨{ toRingHom := g.toRingHom, commutes' := hg }, AlgHom.ext fun x ↦ ?_⟩
    simpa [ofDiscreteQuotient] using RingHom.congr_fun (congrArg Hom.toRingHom hgb) x
  · -- lift algebraically, then upgrade the lift to a morphism of Huber pairs
    let _ := a.toRingHom.toAlgebra
    have hf (x : A) : b.toRingHom (algebraMap A B x) = algebraMap A (C ⧸ I) x := by
      rw [IsScalarTower.algebraMap_apply A C (C ⧸ I), Ideal.Quotient.algebraMap_eq,
        RingHom.algebraMap_toAlgebra]
      simpa using RingHom.congr_fun (congrArg Hom.toRingHom hab) x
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
