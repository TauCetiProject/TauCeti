/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Algebra.Prod
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Valuation.Extension
import TauCeti.RingTheory.Valuation.PrimeSplitting

/-!
# Arc-covers of rings

A ring homomorphism `f : A →+* B` is an *arc-cover* when every homomorphism `A →+* V` to a
valuation domain of rank at most one lifts along `f`, after an injective local homomorphism
`V →+* W` to another valuation domain of rank at most one. On spectra this is the arc-cover
condition of Bhatt and Mathew for `Spec B → Spec A`; the test rings live in the universe of `A`
and `B`. Unlike the v-topology, only valuation rings of rank at most one are tested.

The main theorem is that a Milnor square gives an arc-cover: if `f : A →+* B` carries an ideal
`I` of `A` bijectively onto an ideal of `B`, then `A →+* A ⧸ I × B` is an arc-cover. A map
`A →+* V` either kills `I`, and factors through `A ⧸ I`, or it extends along `f`; the extension
stays inside `V` because a rank-one valuation is archimedean. Milnor squares are the source of
arc-covers that are not v-covers, and they are the squares on which the excision criterion for
arc-sheaves is tested.

Every v-cover is an arc-cover, since an extension of valuation domains `V →+* W` with `V` of rank
at most one can be followed by a homomorphism to a valuation domain of rank at most one which is
still an extension. Over a valuation domain `V` of rank at most one the converse holds: lifting the
identity of `V` factors an extension of `V`, which is faithfully flat and hence a v-cover, through
the arc-cover. Thus `V →+* B` is an arc-cover exactly when the specialization from the generic to
the closed point of `Spec V` lifts to `Spec B`, and after base change to such a `V` every arc-cover
becomes a v-cover. For a prime `p` of a valuation domain `V`, the Milnor square
`V, V ⧸ p, V_p, κ(p)` gives the arc-cover `V →+* V ⧸ p × V_p`; when `p` is neither zero nor
maximal, as for the middle prime of a valuation domain of rank two, it is not a v-cover.

Arc-covers are detected by purity. Out of a valuation domain `V` of rank at most one, a
homomorphism is an arc-cover exactly when it is pure, that is, universally injective as a map of
`V`-modules. Hence `f : A →+* B` is an arc-cover exactly when every base change
`V →+* V ⊗[A] B` to a valuation domain of rank at most one is pure. Plain injectivity does not
suffice: for a nonfield `V` of rank one, `V →+* Frac V` is injective but neither pure nor an
arc-cover.

## Main definitions

* `RingHom.HasArcLift`: one test homomorphism lifts, up to an extension of valuation domains of rank
  at most one; `RingHom.hasArcLift_iff` characterizes it by the data of a lift.
* `RingHom.IsArcCover`: the rank-at-most-one valuative lifting property of a ring homomorphism.

## Main results

* `RingHom.HasArcLift.of_comp`, `RingHom.HasArcLift.comp`, `RingHom.HasArcLift.tensorProduct`:
  restriction, composition and base change of a single lift.
* `RingHom.isArcCover_iff_forall_hasArcLift`: an arc-cover is a homomorphism along which every test
  homomorphism lifts.
* `RingHom.IsArcCover.id`, `RingHom.IsArcCover.comp`, `RingHom.IsArcCover.of_comp`: identities
  are arc-covers, arc-covers compose, and a map through which an arc-cover factors is one.
* `RingHom.IsArcCover.of_comp_eq_id`, `RingHom.IsArcCover.of_bijective`: a homomorphism with a
  retraction, in particular a bijective one, is an arc-cover.
* `RingHom.IsArcCover.respectsIso`, `RingHom.IsArcCover.isStableUnderBaseChange`: arc-covers
  respect isomorphisms and are stable under base change.
* `RingHom.IsArcCover.of_surjective_of_ker_le_nilradical`: a surjection with nil kernel is an
  arc-cover, although it need not be flat.
* `RingHom.IsArcCover.comap_surjective`: an arc-cover is surjective on prime spectra.
* `RingHom.exists_comp_eq_of_injOn`: a homomorphism to a valuation domain of rank at most one
  which does not kill `I` extends along a map carrying `I` bijectively onto an ideal.
* `RingHom.isArcCover_quotientMk_prod`: a Milnor square gives an arc-cover.
* `RingHom.IsVCover.isArcCover`: every v-cover is an arc-cover.
* `RingHom.isArcCover_iff_isVCover`: out of a valuation domain of rank at most one, arc-covers and
  v-covers agree; `RingHom.IsArcCover.isVCover_algebraMap_tensorProduct` is the base-changed form.
* `RingHom.isArcCover_iff_exists_isPrime_le_of_valuationRing`: out of a valuation domain of rank
  at most one, a homomorphism is an arc-cover if and only if the generic-to-closed specialization
  lifts.
* `RingHom.isArcCover_iff_isPure`: out of a valuation domain of rank at most one, a homomorphism
  is an arc-cover if and only if it is pure.
* `RingHom.isArcCover_iff_forall_isPure`: a homomorphism is an arc-cover if and only if its base
  change to every valuation domain of rank at most one is pure.
* `TauCeti.ValuationRing.isArcCover_quotientMk_prod_algebraMap` and
  `TauCeti.ValuationRing.not_isVCover_quotientMk_prod_algebraMap`: the prime-splitting cover of a
  valuation domain is an arc-cover, and not a v-cover when the prime is neither zero nor maximal.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Forum Math. Pi 9 (2021), Definition 1.2,
  Example 1.3, Proposition 2.1, Lemma 2.3, Lemma 2.4, Corollary 2.5, Lemma 2.7,
  Corollary 2.9 and Proposition 2.11.
-/

public section


universe u

namespace RingHom

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- The homomorphism `φ : A →+* V` lifts along `f : A →+* B` *up to an extension of valuation
domains of rank at most one*: there are an injective local homomorphism `e : V →+* W` to a valuation
domain `W` of rank at most one and `ψ : B →+* W` with `ψ ∘ f = e ∘ φ`. This is the condition that
arc-covers, and their variants with fewer tests, impose on each test homomorphism `φ`. -/
def HasArcLift (f : A →+* B) {V : Type u} [CommRing V] (φ : A →+* V) : Prop :=
  ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
    (_ : Ring.KrullDimLE 1 W) (e : V →+* W) (ψ : B →+* W),
    Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ

/-- A lift of `φ` along `f` consists of a valuation domain `W` of rank at most one, an injective
local homomorphism `e : V →+* W` and a homomorphism `ψ : B →+* W` with `ψ ∘ f = e ∘ φ`. -/
theorem hasArcLift_iff {f : A →+* B} {V : Type u} [CommRing V] {φ : A →+* V} :
    f.HasArcLift φ ↔
      ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
        (_ : Ring.KrullDimLE 1 W) (e : V →+* W) (ψ : B →+* W),
        Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ :=
  Iff.rfl

namespace HasArcLift

variable {V : Type u} [CommRing V]

/-- A homomorphism that extends along `f` without enlarging the valuation domain lifts. -/
theorem of_comp_eq [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V] {f : A →+* B}
    {φ : A →+* V} (ψ : B →+* V) (h : ψ.comp f = φ) : f.HasArcLift φ :=
  hasArcLift_iff.mpr ⟨V, ‹_›, ‹_›, ‹_›, ‹_›, RingHom.id V, ψ, Function.injective_id, inferInstance,
    by simpa using h⟩

/-- Restriction of lifts: a homomorphism that lifts along `g ∘ f` lifts along `f`. -/
theorem of_comp {f : A →+* B} {g : B →+* C} {φ : A →+* V} (h : (g.comp f).HasArcLift φ) :
    f.HasArcLift φ := by
  obtain ⟨W, i₁, i₂, i₃, i₄, e, ψ, he, he', hψ⟩ := hasArcLift_iff.mp h
  exact hasArcLift_iff.mpr
    ⟨W, i₁, i₂, i₃, i₄, e, ψ.comp g, he, he', by rw [RingHom.comp_assoc, hψ]⟩

/-- Composition of lifts: if `φ` lifts along `f` and each such lift `ψ` lifts along `g`, then `φ`
lifts along `g ∘ f`. -/
protected theorem comp {f : A →+* B} {g : B →+* C} {φ : A →+* V} (hf : f.HasArcLift φ)
    (hg : ∀ (W : Type u) [CommRing W] [IsDomain W] [ValuationRing W] [Ring.KrullDimLE 1 W]
      (e : V →+* W) (ψ : B →+* W), Function.Injective e → IsLocalHom e → ψ.comp f = e.comp φ →
        g.HasArcLift ψ) :
    (g.comp f).HasArcLift φ := by
  obtain ⟨W₁, _, _, _, _, e₁, ψ₁, he₁, he₁', hψ₁⟩ := hasArcLift_iff.mp hf
  obtain ⟨W₂, i₁, i₂, i₃, i₄, e₂, ψ₂, he₂, _, hψ₂⟩ :=
    hasArcLift_iff.mp (hg W₁ e₁ ψ₁ he₁ he₁' hψ₁)
  refine hasArcLift_iff.mpr
    ⟨W₂, i₁, i₂, i₃, i₄, e₂.comp e₁, ψ₂, he₂.comp he₁, inferInstance, ?_⟩
  rw [← RingHom.comp_assoc, hψ₂, RingHom.comp_assoc, hψ₁, RingHom.comp_assoc]

open scoped TensorProduct in
/-- Base change of lifts: if the restriction of `φ : C →+* V` to `A` lifts along `A →+* B`, then `φ`
lifts along `C →+* C ⊗[A] B`. -/
theorem tensorProduct [Algebra A B] [Algebra A C] {φ : C →+* V}
    (h : (algebraMap A B).HasArcLift (φ.comp (algebraMap A C))) :
    (algebraMap C (C ⊗[A] B)).HasArcLift φ := by
  obtain ⟨W, i₁, i₂, i₃, i₄, e, ψ, he, he', hψ⟩ := hasArcLift_iff.mp h
  refine hasArcLift_iff.mpr ⟨W, i₁, i₂, i₃, i₄, e, Algebra.TensorProduct.liftRingHom (e.comp φ) ψ
    (by rw [hψ, RingHom.comp_assoc]), he, he', ?_⟩
  ext c
  simp [Algebra.TensorProduct.algebraMap_apply]

end HasArcLift

/-- A ring homomorphism `f : A →+* B` is an *arc-cover* if every homomorphism `φ : A →+* V` to
a valuation domain `V` of rank at most one lifts along `f` after an injective local homomorphism
`e : V →+* W` to a valuation domain `W` of rank at most one: there is `ψ : B →+* W` with
`ψ ∘ f = e ∘ φ`. The test rings live in the universe of `A` and `B`. -/
def IsArcCover (f : A →+* B) : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (φ : A →+* V), f.HasArcLift φ

/-- Unfolding `RingHom.IsArcCover`. -/
theorem isArcCover_iff (f : A →+* B) :
    f.IsArcCover ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
        (φ : A →+* V),
        ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
          (_ : Ring.KrullDimLE 1 W) (e : V →+* W) (ψ : B →+* W),
          Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ := by
  simp only [IsArcCover, hasArcLift_iff]

/-- A homomorphism `f : A →+* B` is an arc-cover if and only if every homomorphism from `A` to a
valuation domain of rank at most one lifts along `f` in the sense of `RingHom.HasArcLift`. -/
theorem isArcCover_iff_forall_hasArcLift (f : A →+* B) :
    f.IsArcCover ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
        (φ : A →+* V), f.HasArcLift φ := by
  simp only [isArcCover_iff, hasArcLift_iff]

namespace IsArcCover

/-- If every test homomorphism lifts along `f` without enlarging the valuation ring, then `f` is
an arc-cover. -/
theorem of_forall_exists_comp_eq {f : A →+* B}
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
      (φ : A →+* V), ∃ ψ : B →+* V, ψ.comp f = φ) :
    f.IsArcCover := by
  intro V _ _ _ _ φ
  obtain ⟨ψ, hψ⟩ := h V φ
  exact .of_comp_eq ψ hψ

/-- The identity is an arc-cover. -/
protected theorem id : (RingHom.id A).IsArcCover :=
  of_forall_exists_comp_eq fun _ _ _ _ _ φ => ⟨φ, rfl⟩

/-- Arc-covers compose. -/
protected theorem comp {f : A →+* B} {g : B →+* C} (hf : f.IsArcCover) (hg : g.IsArcCover) :
    (g.comp f).IsArcCover :=
  fun V _ _ _ _ φ ↦ (hf V φ).comp fun W _ _ _ _ _ ψ _ _ _ ↦ hg W ψ

/-- If a composite `g ∘ f` is an arc-cover, then so is `f`: restrict a lift along `g ∘ f`. -/
theorem of_comp {f : A →+* B} {g : B →+* C} (h : (g.comp f).IsArcCover) :
    f.IsArcCover :=
  fun V _ _ _ _ φ ↦ (h V φ).of_comp

/-- A ring homomorphism with a retraction is an arc-cover; on spectra, a morphism with a section
is an arc-cover. -/
theorem of_comp_eq_id {f : A →+* B} (g : B →+* A) (h : g.comp f = RingHom.id A) :
    f.IsArcCover :=
  of_comp (g := g) (h ▸ IsArcCover.id)

/-- Bijective ring homomorphisms are arc-covers. -/
theorem of_bijective {f : A →+* B} (hf : Function.Bijective f) : f.IsArcCover :=
  of_comp_eq_id (RingEquiv.ofBijective f hf).symm.toRingHom
    (by
      ext x
      simpa [RingEquiv.ofBijective_apply] using (RingEquiv.ofBijective f hf).symm_apply_apply x)

/-- Identities are arc-covers, in the form used by Mathlib's ring-homomorphism properties. -/
theorem containsIdentities : ContainsIdentities IsArcCover := fun _ _ => IsArcCover.id

/-- Arc-covers are stable under composition. -/
theorem stableUnderComposition : StableUnderComposition IsArcCover := by
  introv R hf hg
  exact hf.comp hg

/-- Arc-covers respect ring isomorphisms of the source and target. -/
theorem respectsIso : RespectsIso IsArcCover :=
  stableUnderComposition.respectsIso fun e => of_bijective e.bijective

/-- Arc-covers are stable under base change: if `R →+* T` is an arc-cover, then so is
`S →+* S ⊗[R] T` for every `R`-algebra `S`. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange IsArcCover := by
  refine IsStableUnderBaseChange.mk respectsIso ?_
  introv h
  exact fun V _ _ _ _ φ ↦ (h V _).tensorProduct

/-- A surjective ring homomorphism whose kernel consists of nilpotent elements is an arc-cover,
since every homomorphism to a domain kills nilpotent elements. For instance the reduction
`k[ε]/(ε²) →+* k` is an arc-cover, although it is not flat. -/
theorem of_surjective_of_ker_le_nilradical {f : A →+* B}
    (hf : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical A) : f.IsArcCover := by
  refine of_forall_exists_comp_eq fun V _ _ _ _ φ => ?_
  have hle : RingHom.ker f ≤ RingHom.ker φ := fun a ha =>
    (RingHom.mem_ker).mpr ((mem_nilradical.mp (hker ha)).map φ).eq_zero
  exact ⟨f.liftOfSurjective hf ⟨φ, hle⟩, f.liftOfSurjective_comp hf ⟨φ, hle⟩⟩

/-- An arc-cover is surjective on prime spectra: test it against the residue field of a prime. -/
theorem comap_surjective {f : A →+* B} (h : f.IsArcCover) :
    Function.Surjective (PrimeSpectrum.comap f) := by
  intro p
  obtain ⟨W, _, _, _, _, e, ψ, he, _, hψ⟩ :=
    hasArcLift_iff.mp (h p.asIdeal.ResidueField (algebraMap A _))
  refine ⟨⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩, PrimeSpectrum.ext ?_⟩
  -- The preimage of `ker ψ` is `ker (ψ ∘ f) = ker (e ∘ φ) = ker φ = p`, as `e` is injective.
  rw [PrimeSpectrum.comap_asIdeal, RingHom.comap_ker, hψ, RingHom.ker_comp_of_injective _ he,
    Ideal.ker_algebraMap_residueField]

end IsArcCover

section Milnor

/-- Let `f : A →+* B` carry the ideal `I` bijectively onto an ideal of `B`. Then every
homomorphism `φ : A →+* V` to a valuation domain of rank at most one which does not kill `I`
extends along `f`. -/
theorem exists_comp_eq_of_injOn {A B V : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {I : Ideal A} [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (hinj : Set.InjOn f I) (himage : (I.map f : Set B) ⊆ f '' I)
    (φ : A →+* V) {x : A} (hxI : x ∈ I) (hx : φ x ≠ 0) :
    ∃ ψ : B →+* V, ψ.comp f = φ := by
  -- Fix `x ∈ I` with `φ x ≠ 0`. For `b : B`, write `b * f x = f y` with `y ∈ I`; the extension
  -- sends `b` to `φ y / φ x`, which lies in `V` because a rank-one valuation is archimedean.
  have hg : ∀ b : B, ∃ y ∈ I, f y = b * f x := fun b =>
    himage (Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem f hxI))
  choose g hgI hgf using hg
  -- `g b` is the unique `y ∈ I` with `f y = b * f x`.
  have hg_eq : ∀ b y, y ∈ I → f y = b * f x → g b = y := fun b y hy h =>
    hinj (hgI b) hy ((hgf b).trans h.symm)
  -- `φ x` divides `φ (g b)`; otherwise `φ x = φ (g b) * t` for a nonunit `t`, and then every
  -- power of `t` divides `φ x`.
  have hdvd : ∀ b, φ x ∣ φ (g b) := by
    intro b
    obtain h | ⟨t, ht⟩ := ValuationRing.dvd_total (φ x) (φ (g b))
    · exact h
    by_cases htu : IsUnit t
    · exact ⟨↑htu.unit⁻¹, by rw [ht, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
    refine absurd (FiniteMultiplicity.of_not_isUnit_of_krullDimLE_one htu hx)
      (FiniteMultiplicity.not_iff_forall.mpr fun n => ?_)
    have hpow : g b ^ n * x = g (b ^ n) * x ^ n :=
      hinj (I.mul_mem_left _ hxI) (I.mul_mem_right _ (hgI _))
        (by simp only [map_mul, map_pow, hgf]; ring)
    have hφ : φ x ^ n * φ x = φ x ^ n * (t ^ n * φ (g (b ^ n))) := by
      have := congr(φ $hpow)
      simp only [map_mul, map_pow] at this
      calc φ x ^ n * φ x = (φ (g b) * t) ^ n * φ x := by rw [← ht]
        _ = φ x ^ n * (t ^ n * φ (g (b ^ n))) := by linear_combination t ^ n * this
    exact ⟨φ (g (b ^ n)), mul_left_cancel₀ (pow_ne_zero n hx) hφ⟩
  choose q hq using hdvd
  have hq' : ∀ b c, φ (g b) = φ x * c → q b = c := fun b c h =>
    mul_left_cancel₀ hx ((hq b).symm.trans h)
  refine ⟨{ toFun := q, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · exact hq' 1 1 (by rw [hg_eq 1 x hxI (one_mul _).symm, mul_one])
  · intro b c
    have hbc : g (b * c) * x = g b * g c :=
      hinj (I.mul_mem_right _ (hgI _)) (I.mul_mem_right _ (hgI _))
        (by simp only [map_mul, hgf]; ring)
    refine hq' _ _ (mul_right_cancel₀ hx ?_)
    rw [← map_mul, hbc, map_mul, hq, hq]
    ring
  · exact hq' 0 0 (by rw [hg_eq 0 0 I.zero_mem (by simp), map_zero, mul_zero])
  · intro b c
    refine hq' _ _ ?_
    rw [hg_eq _ _ (I.add_mem (hgI b) (hgI c)) (by simp [hgf, add_mul]), map_add, hq, hq,
      mul_add]
  · ext a
    refine hq' _ _ ?_
    rw [hg_eq _ _ (I.mul_mem_left a hxI) (map_mul f a x), map_mul, mul_comm]

variable (f : A →+* B) {I : Ideal A}

/-- A Milnor square gives an arc-cover: if `f : A →+* B` carries the ideal `I` bijectively onto
an ideal of `B`, then `A →+* A ⧸ I × B` is an arc-cover. On spectra,
`Spec (A ⧸ I) ⊔ Spec B → Spec A` is an arc-cover, and no enlargement of the valuation ring is
needed. -/
theorem isArcCover_quotientMk_prod (hinj : Set.InjOn f I) (himage : (I.map f : Set B) ⊆ f '' I) :
    ((Ideal.Quotient.mk I).prod f).IsArcCover := by
  refine IsArcCover.of_forall_exists_comp_eq fun V _ _ _ _ φ => ?_
  -- A test map that kills `I` factors through `A ⧸ I`, and any other extends along `f`.
  by_cases h : ∀ x ∈ I, φ x = 0
  · exact ⟨(Ideal.Quotient.lift I φ h).comp (RingHom.fst _ _), by ext a; simp⟩
  · push Not at h
    obtain ⟨x, hxI, hx⟩ := h
    obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_injOn f hinj himage φ hxI hx
    exact ⟨ψ.comp (RingHom.snd _ _), by rw [RingHom.comp_assoc, RingHom.snd_comp_prod, hψ]⟩

end Milnor

section VCover

open scoped TensorProduct

/-- Every v-cover is an arc-cover: a lift through an extension of valuation domains of arbitrary
rank is cut down to an extension of rank at most one. -/
theorem IsVCover.isArcCover {f : A →+* B} (hf : f.IsVCover) : f.IsArcCover := by
  intro V _ _ _ _ φ
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ := (isVCover_iff f).mp hf V φ
  obtain ⟨W', i₁, i₂, i₃, i₄, g, hg, hg'⟩ := exists_krullDimLE_one_injective_isLocalHom_comp e he
  exact hasArcLift_iff.mpr ⟨W', i₁, i₂, i₃, i₄, g.comp e, g.comp ψ, hg, hg',
    by rw [RingHom.comp_assoc, hψ, RingHom.comp_assoc]⟩

variable [IsDomain A] [ValuationRing A] [Ring.KrullDimLE 1 A]

/-- An arc-cover out of a valuation domain of rank at most one is a v-cover. -/
theorem IsArcCover.isVCover {f : A →+* B} (hf : f.IsArcCover) : f.IsVCover := by
  -- Lifting the identity of `A` factors an extension `A →+* W`, which is a v-cover, through `f`.
  obtain ⟨W, _, _, _, _, e, ψ, he, _, hψ⟩ := hasArcLift_iff.mp (hf A (RingHom.id A))
  rw [RingHom.comp_id] at hψ
  exact IsVCover.of_comp (g := ψ) (hψ ▸ IsVCover.of_injective_of_isLocalHom he)

/-- Out of a valuation domain of rank at most one, arc-covers and v-covers agree. -/
theorem isArcCover_iff_isVCover (f : A →+* B) : f.IsArcCover ↔ f.IsVCover :=
  ⟨IsArcCover.isVCover, IsVCover.isArcCover⟩

/-- A ring homomorphism `f : A →+* B` out of a valuation domain of rank at most one is an
arc-cover if and only if some prime of `B` lying over the zero ideal of `A` is contained in a prime
lying over the maximal ideal of `A`. On spectra: the specialization from the generic to the closed
point of `Spec A` lifts to `Spec B`. When `A` is a field this says that `B` is nonzero. -/
theorem isArcCover_iff_exists_isPrime_le_of_valuationRing (f : A →+* B) :
    f.IsArcCover ↔ ∃ P Q : Ideal B, P.IsPrime ∧ Q.IsPrime ∧ P ≤ Q ∧ P.comap f = ⊥ ∧
      Q.comap f = IsLocalRing.maximalIdeal A :=
  (isArcCover_iff_isVCover f).trans (isVCover_iff_exists_isPrime_le_of_valuationRing f)

omit [IsDomain A] [ValuationRing A] [Ring.KrullDimLE 1 A] in
/-- After base change to a valuation domain of rank at most one, an arc-cover becomes a
v-cover. -/
theorem IsArcCover.isVCover_algebraMap_tensorProduct [Algebra A B]
    (hf : (algebraMap A B).IsArcCover) (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    [Ring.KrullDimLE 1 V] [Algebra A V] : (algebraMap V (V ⊗[A] B)).IsVCover :=
  (IsArcCover.isStableUnderBaseChange.tensorProduct V hf).isVCover

end VCover

section Pure

open scoped TensorProduct

variable [IsDomain A] [ValuationRing A] [Ring.KrullDimLE 1 A]

/-- A pure homomorphism out of a valuation domain of rank at most one is an arc-cover. -/
theorem IsPure.isArcCover {f : A →+* B} (hf : f.IsPure) : f.IsArcCover := by
  rw [isArcCover_iff_exists_isPrime_le_of_valuationRing]
  by_cases hm : IsLocalRing.maximalIdeal A = ⊥
  · -- `A` is a field and `B` is nonzero, so any maximal ideal of `B` serves as both primes.
    have : Nontrivial B := ⟨⟨1, 0, by simpa using hf.injective.ne one_ne_zero⟩⟩
    obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
    have hQ' : Q.comap f = ⊥ :=
      le_bot_iff.mp (hm ▸ IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top f hQ.ne_top))
    exact ⟨Q, Q, hQ.isPrime, hQ.isPrime, le_rfl, hQ', hQ'.trans hm.symm⟩
  · -- Otherwise a nonzero `t` of the maximal ideal separates the two points of `Spec A`: a prime
    -- of `A` contains `t` exactly when it is maximal.
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
    obtain ⟨P, Q, _, _, hPQ, htP, htQ⟩ :=
      hf.exists_isPrime_le_of_not_isUnit ((IsLocalRing.mem_maximalIdeal t).mp ht) ht0
    refine ⟨P, Q, ‹_›, ‹_›, hPQ, ?_, ?_⟩
    · by_contra hP
      have hPm := IsLocalRing.eq_maximalIdeal ((P.comap f).isMaximal_of_isPrime_of_ne_bot hP)
      exact htP (Ideal.mem_comap.mp (hPm ▸ ht))
    · refine IsLocalRing.eq_maximalIdeal ((Q.comap f).isMaximal_of_isPrime_of_ne_bot fun hQ ↦ ?_)
      exact ht0 ((Submodule.mem_bot A).mp (hQ ▸ Ideal.mem_comap.mpr htQ))

/-- Out of a valuation domain of rank at most one, a homomorphism is an arc-cover if and only if
it is pure: universally injective as a map of modules. -/
theorem isArcCover_iff_isPure (f : A →+* B) : f.IsArcCover ↔ f.IsPure :=
  ⟨fun hf ↦ hf.isVCover.isPure, IsPure.isArcCover⟩

omit [IsDomain A] [ValuationRing A] [Ring.KrullDimLE 1 A] in
/-- **Affine arc-cover criterion.** A homomorphism `f : A →+* B` is an arc-cover if and only if,
for every homomorphism `A →+* V` to a valuation domain of rank at most one, the base change
`V →+* V ⊗[A] B` is pure: for every `V`-module `M`, the map `M → M ⊗[V] (V ⊗[A] B)` is
injective. -/
theorem isArcCover_iff_forall_isPure (f : A →+* B) :
    f.IsArcCover ↔ ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      [Ring.KrullDimLE 1 V] (φ : A →+* V),
      letI := φ.toAlgebra
      letI := f.toAlgebra
      (algebraMap V (V ⊗[A] B)).IsPure := by
  refine ⟨fun hf V _ _ _ _ φ ↦ ?_, fun h V _ _ _ _ φ ↦ ?_⟩
  · let := φ.toAlgebra
    let := f.toAlgebra
    rw [← isArcCover_iff_isPure]
    exact IsArcCover.isStableUnderBaseChange.tensorProduct V (by rwa [algebraMap_toAlgebra])
  · -- Lift the identity of `V` along `V →+* V ⊗[A] B` and restrict the lift to `B`.
    let := φ.toAlgebra
    let := f.toAlgebra
    obtain ⟨W, i₁, i₂, i₃, i₄, e, ψ, he, he', hψ⟩ :=
      hasArcLift_iff.mp ((h V φ).isArcCover V (RingHom.id V))
    refine hasArcLift_iff.mpr ⟨W, i₁, i₂, i₃, i₄, e,
      ψ.comp Algebra.TensorProduct.includeRight.toRingHom, he, he', RingHom.ext fun a ↦ ?_⟩
    have := RingHom.congr_fun hψ (φ a)
    simp only [RingHom.comp_apply, RingHom.id_apply] at this ⊢
    rw [← this]
    congr 1
    -- The structure maps of `f.toAlgebra` and `φ.toAlgebra` are `f` and `φ`.
    exact (Algebra.TensorProduct.includeRight.commutes a).trans
      (IsScalarTower.algebraMap_apply A V (V ⊗[A] B) a)

end Pure

end RingHom

namespace TauCeti.ValuationRing

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] (p : Ideal V) [p.IsPrime]

/-- The prime-splitting arc-cover: for a prime `p` of a valuation domain `V`, the homomorphism
`V →+* V ⧸ p × V_p` is an arc-cover. On spectra, `Spec V` is covered by the two closed intervals
`Spec (V ⧸ p)` and `Spec V_p` meeting at `p`. -/
theorem isArcCover_quotientMk_prod_algebraMap :
    ((Ideal.Quotient.mk p).prod (algebraMap V (Localization.AtPrime p))).IsArcCover := by
  -- `V →+* V_p` carries `p` bijectively onto `p V_p`.
  refine RingHom.isArcCover_quotientMk_prod _
    (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors).injOn fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := PreValuationRing.exists_mem_algebraMap_eq_of_mem_map le_rfl hz
  exact ⟨x, hx, rfl⟩

/-- If the prime `p` of a valuation domain `V` is neither zero nor maximal, then the
prime-splitting arc-cover `V →+* V ⧸ p × V_p` is not a v-cover: the identity of `V` lifts through
neither factor after an extension of valuation domains. For instance, for the middle prime of a
valuation domain of rank two, this cover separates the arc-topology from the v-topology. -/
theorem not_isVCover_quotientMk_prod_algebraMap (hp0 : p ≠ ⊥)
    (hpm : p ≠ IsLocalRing.maximalIdeal V) :
    ¬((Ideal.Quotient.mk p).prod (algebraMap V (Localization.AtPrime p))).IsVCover := by
  intro h
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ := (RingHom.isVCover_iff _).mp h V (RingHom.id V)
  have hψx (x : V) : ψ (Ideal.Quotient.mk p x, algebraMap V _ x) = e x := RingHom.congr_fun hψ x
  -- As `W` is a domain, `ψ` factors through one of the two projections.
  rcases ψ.exists_eq_comp_fst_or_snd with ⟨φ, rfl⟩ | ⟨φ, rfl⟩
  · -- Then `ψ` only sees `V ⧸ p`, so it kills the image of `p ≠ 0`, contradicting injectivity.
    obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    refine hx0 (he ?_)
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr hxp] using (hψx x).symm
  · -- Then `ψ` only sees `V_p`, so the image of an element `s` of the maximal ideal outside `p`,
    -- a unit of `V_p`, is a unit of `W`.
    obtain ⟨s, hsm, hsp⟩ := exists_mem_notMem_of_lt
      ((IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)).lt_of_ne hpm)
    have hunit : IsUnit (e s) := hψx s ▸
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p s).mpr hsp).map φ
    exact (IsLocalRing.mem_maximalIdeal s).mp hsm (hunit.of_map e)

end TauCeti.ValuationRing
