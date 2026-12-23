/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.RingTheory.Derivation.DerivationIdeal
import TauCeti.RingTheory.Derivation.Ideal

/-!
# Derivations of a localization

Let `T` be a localization of a commutative ring `A` at a submonoid `S`, and let `N` be a
`T`-module. Every `R`-derivation `A → N` extends uniquely to an `R`-derivation `T → N`, by the
quotient rule `D (a / s) = (s • D a - a • D s) / s ^ 2`.

Uniqueness is elementary: if `t * s = a` in `T` with `s ∈ S`, the Leibniz rule gives
`s • D t = D a - t • D s`, and `s` acts invertibly on `N`. The uniqueness statement only
needs commutative semirings, left cancellative addition in `N`, and a multiplicative action of `T`.
Existence goes through Kähler differentials: `Ω[T⁄R]` is the localization of `Ω[A⁄R]` at `S`
(`KaehlerDifferential.isLocalizedModule_map`), so the `A`-linear map `Ω[A⁄R] → N` classifying a
derivation of `A` extends to a `T`-linear map `Ω[T⁄R] → N`.

Extending global derivations unconditionally shows that the pushforward of a derivative ideal into
a localization is contained in the derivative ideal of the pushforward
(`Ideal.map_derivativeIdeal_le`), with no finiteness hypothesis.

Conversely, when `Ω[R⁄k]` is finitely presented over `R`, for any `k`-derivation `D` of a
localization `A` of `R` at `S` there exist `s ∈ S` and a global `k`-derivation `δ` of `R` such that
the extension of `δ` to `A` equals `algebraMap R A s • D`: lifting `Ω[R⁄k] →ₗ[R] A` via
`Module.FinitePresentation.exists_lift_of_isLocalizedModule` produces an `R`-linear map
`Ω[R⁄k] →ₗ[R] R` matching `s • D` on `R`, and uniqueness on localizations
(`IsLocalization.eq_of_leibniz`) identifies the extension of `δ` with `algebraMap R A s • D` on
`A`. Under the same finite-presentation hypothesis on `Ω[R⁄k]`, taking derivative ideals therefore
commutes with localization (`Ideal.map_derivativeIdeal`).

Likewise, a compatible pair in `Derivation.couple k R S` (derivations of `S` and `R`
compatible with `algebraMap R S`) extends uniquely to a localization `T` of `S` with the
same base derivation on `R`, preserving addition, `k`-scalars, Lie brackets, and iterated
localization.

## Main declarations

* `IsLocalization.eq_of_leibniz`: two maps `T → N` satisfying the Leibniz rule and agreeing on
  the image of `A` are equal;
* `Derivation.extendOfIsLocalization`: the extension of a derivation of `A` to `T`, with
  `Derivation.extendOfIsLocalization_algebraMap`, `Derivation.eq_extendOfIsLocalization`,
  `Derivation.extendOfIsLocalization_trans`, and
  `Derivation.extendOfIsLocalization_smul_apply`;
* `Derivation.Compatible.extendOfIsLocalization`,
  `Derivation.Compatible.eq_extendOfIsLocalization`, and
  `Derivation.Compatible.extendOfIsLocalization_trans`: unique extension and transitivity
  for compatible derivation pairs;
* `Derivation.exists_extendOfIsLocalization_eq_smul`: when `Ω[R⁄k]` is finitely presented over
  `R`, for every derivation `D` of a localization `A` of `R`, there exist `s ∈ S` and a global
  derivation `δ` of `R` whose extension to `A` equals `algebraMap R A s • D`;
* `Ideal.map_derivativeIdeal_le`, `Ideal.map_derivativeIdeal`: unconditional inclusion and
  (under `[Module.FinitePresentation R Ω[R⁄k]]`) equality for derivative ideals under localization;
* `Derivation.algebraMap_notMem_maximalIdeal_sq`: if `D f ∉ Q` for a prime `Q` of `A`, then the
  image of `f` in `A_Q` does not lie in the square of its maximal ideal.
-/

public section

open scoped KaehlerDifferential

/-- Two maps from a localization `T` of a commutative semiring `A` to a type with left
cancellative addition and a multiplicative `T`-action that satisfy the Leibniz rule are equal
once they agree on the image of `A`. In particular a derivation of `T` is determined by its
values on `A`. -/
theorem IsLocalization.eq_of_leibniz {A T N : Type*} [CommSemiring A] [CommSemiring T]
    [Algebra A T] [Add N] [IsLeftCancelAdd N] [MulAction T N]
    (S : Submonoid A) [IsLocalization S T]
    {δ₁ δ₂ : T → N} (h₁ : ∀ x y, δ₁ (x * y) = x • δ₁ y + y • δ₁ x)
    (h₂ : ∀ x y, δ₂ (x * y) = x • δ₂ y + y • δ₂ x)
    (h : ∀ a : A, δ₁ (algebraMap A T a) = δ₂ (algebraMap A T a)) : δ₁ = δ₂ := by
  funext t
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S t
  apply (IsLocalization.map_units T s).smul_left_cancel.mp
  have hm : t • δ₁ (algebraMap A T s) + algebraMap A T s • δ₁ t =
      t • δ₂ (algebraMap A T s) + algebraMap A T s • δ₂ t := by
    rw [← h₁, ← h₂, hs, h]
  exact add_left_cancel (by simpa only [h] using hm)

namespace Derivation

section Extend

variable {R A T N : Type*} [CommRing R] [CommRing A] [CommRing T] [Algebra R T] [Algebra A T]
  [AddCommGroup N] [Module T N] [Module R N] [Algebra R A] [IsScalarTower R A T] [Module A N]
  [IsScalarTower A T N] [IsScalarTower R A N]

/-- The extension of an `R`-derivation `D : A → N` to an `R`-derivation of the localization `T`
of `A` at `S`, for `N` a `T`-module. By `IsLocalization.eq_of_leibniz` it is the only derivation
of `T` agreeing with `D` on `A`. -/
noncomputable def extendOfIsLocalization (S : Submonoid A) [IsLocalization S T]
    (D : Derivation R A N) : Derivation R T N :=
  haveI := IsScalarTower.to₁₃₄ R A T N
  letI := isLocalizedModule_id S N T
  let f := IsLocalizedModule.lift S (KaehlerDifferential.map R R A T) D.liftKaehlerDifferential
    (IsLocalizedModule.map_units (LinearMap.id : N →ₗ[A] N))
  (f.extendScalarsOfIsLocalization S T).compDer (KaehlerDifferential.D R T)

/-- The extension of `D` to the localization `T` agrees with `D` on the image of `A`. -/
@[simp]
theorem extendOfIsLocalization_algebraMap (S : Submonoid A) [IsLocalization S T]
    (D : Derivation R A N) (a : A) :
    D.extendOfIsLocalization S (algebraMap A T a) = D a := by
  simp only [extendOfIsLocalization, coe_comp, LinearMap.comp_apply, coeFn_coe]
  rw [← KaehlerDifferential.map_D R R A T]
  -- Keep the differential in the image of `map` so the localization lift simplifies.
  simp [-KaehlerDifferential.map_D]

/-- Extension of derivations to the localization `T` commutes with multiplication by elements of
`A`. -/
@[simp]
theorem extendOfIsLocalization_smul_apply (S : Submonoid A) [IsLocalization S T] (a : A)
    (D : Derivation R A N) (t : T) :
    (a • D).extendOfIsLocalization S t = algebraMap A T a • D.extendOfIsLocalization S t :=
  congrFun (IsLocalization.eq_of_leibniz (T := T) S
    (δ₁ := ⇑((a • D).extendOfIsLocalization (T := T) S))
    (δ₂ := fun t ↦ algebraMap A T a • D.extendOfIsLocalization (T := T) S t)
    (fun x y ↦ leibniz _ x y)
    (fun x y ↦ by rw [leibniz, smul_add, smul_comm _ x, smul_comm _ y])
    fun r ↦ by simp [algebraMap_smul]) t

/-- If a derivation `D` of `A` maps `f` outside the prime ideal `Q`, then the image of `f` in the
local ring `A_Q` does not lie in the square of its maximal ideal. -/
theorem algebraMap_notMem_maximalIdeal_sq (D : Derivation R A A) {Q : Ideal A} [Q.IsPrime]
    {f : A} (hf : D f ∉ Q) :
    algebraMap A (Localization.AtPrime Q) f ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  -- the extension of `D` to `A_Q` maps the square of the maximal ideal into the maximal ideal
  intro h
  have h' := (((Algebra.linearMap A (Localization.AtPrime Q)).compDer D).extendOfIsLocalization
    Q.primeCompl).apply_mem_smul_top_of_mem_sq h
  rw [extendOfIsLocalization_algebraMap, smul_eq_mul, Ideal.mul_top] at h'
  exact hf ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).mp h')

end Extend

/-- On a localization `A` of a `k`-algebra `R` with finitely presented Kähler differentials
`Ω[R⁄k]`, for every `k`-derivation `D` of `A` there exist `s ∈ S` and a global `k`-derivation `δ`
of `R` such that the extension of `δ` to `A` equals `algebraMap R A s • D`. -/
theorem exists_extendOfIsLocalization_eq_smul {k R A : Type*} [CommRing k] [CommRing R]
    [CommRing A] [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [Module.FinitePresentation R Ω[R⁄k]]
    (S : Submonoid R) [IsLocalization S A] (D : Derivation k A A) :
    ∃ (s : S) (δ : Derivation k R R),
      ((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S = algebraMap R A s • D := by
  let f : Ω[R⁄k] →ₗ[R] A :=
    D.liftKaehlerDifferential.restrictScalars R ∘ₗ KaehlerDifferential.map k k R A
  obtain ⟨g, s, hg⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S (Algebra.linearMap R A) f
  let δ : Derivation k R R := g.compDer (KaehlerDifferential.D k R)
  have hf (r : R) : f (KaehlerDifferential.D k R r) = D (algebraMap R A r) := by
    simp only [f, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
  have hδ (r : R) :
      ((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S (algebraMap R A r) =
        (Algebra.linearMap R A ∘ₗ g) (KaehlerDifferential.D k R r) := by
    simp only [extendOfIsLocalization_algebraMap, δ, coe_comp, LinearMap.comp_apply, coeFn_coe,
      LinearMap.coe_restrictScalars]
  refine ⟨s, δ, Derivation.ext fun a ↦ congrFun (IsLocalization.eq_of_leibniz S
    (δ₁ := ((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S)
    (δ₂ := algebraMap R A s • D)
    (fun x y ↦ (((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S).leibniz x y)
    (fun x y ↦ (algebraMap R A s • D).leibniz x y)
    fun r ↦ ?_) a⟩
  have hg_r := LinearMap.congr_fun hg (KaehlerDifferential.D k R r)
  rw [LinearMap.smul_apply, hf, Submonoid.smul_def, Algebra.smul_def] at hg_r
  exact (hδ r).trans hg_r

section UniqueTrans

/-- Uniqueness of the extension of an `R`-derivation `D : A → N` to a localization `T` of `A`
at `S`: any `R`-derivation `E : T → N` agreeing with `D` on `algebraMap A T` equals
`D.extendOfIsLocalization S`. -/
theorem eq_extendOfIsLocalization {R A T N : Type*} [CommRing R] [CommRing A] [CommRing T]
    [Algebra R T] [Algebra A T] [AddCommGroup N] [Module T N] [Module R N] [Algebra R A]
    [IsScalarTower R A T] [Module A N] [IsScalarTower A T N] [IsScalarTower R A N]
    (S : Submonoid A) [IsLocalization S T] {D : Derivation R A N} {E : Derivation R T N}
    (h : ∀ a : A, E (algebraMap A T a) = D a) : E = D.extendOfIsLocalization S :=
  Derivation.ext fun t ↦ congrFun
    (IsLocalization.eq_of_leibniz (A := A) (T := T) S E.leibniz
      (D.extendOfIsLocalization S).leibniz fun a ↦ by
        rw [extendOfIsLocalization_algebraMap, h a]) t

/-- Repeated localization of a single derivation `D : Derivation k S S` from `S` to `T₁` and then
to `T₂` agrees with direct localization from `S` to `T₂`. -/
theorem extendOfIsLocalization_trans {k S T₁ T₂ : Type*} [CommRing k] [CommRing S] [CommRing T₁]
    [CommRing T₂] [Algebra k S] [Algebra k T₁] [Algebra S T₁] [IsScalarTower k S T₁]
    [Algebra k T₂] [Algebra S T₂] [Algebra T₁ T₂] [IsScalarTower k S T₂] [IsScalarTower k T₁ T₂]
    [IsScalarTower S T₁ T₂] (M₁ : Submonoid S) (M₂ : Submonoid T₁) (M₁₂ : Submonoid S)
    [IsLocalization M₁ T₁] [IsLocalization M₂ T₂] [IsLocalization M₁₂ T₂]
    (D : Derivation k S S) :
    ((Algebra.linearMap T₁ T₂).compDer
        (((Algebra.linearMap S T₁).compDer D).extendOfIsLocalization M₁)).extendOfIsLocalization
        M₂ =
      ((Algebra.linearMap S T₂).compDer D).extendOfIsLocalization (T := T₂) M₁₂ :=
  Derivation.eq_extendOfIsLocalization (T := T₂) M₁₂ fun s ↦ by
    simp [IsScalarTower.algebraMap_apply S T₁ T₂]

end UniqueTrans

section Compatible

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [Algebra S T]
  [IsScalarTower k S T] [IsScalarTower R S T] [IsScalarTower k R T]

/-- Extend a compatible derivation pair `P : Derivation.couple k R S` to a localization `T` of `S`
at a submonoid `M`, keeping the same base derivation on `R`. -/
noncomputable def Compatible.extendOfIsLocalization (M : Submonoid S) (T : Type*) [CommRing T]
    [Algebra k T] [Algebra R T] [Algebra S T]
    [IsScalarTower k S T] [IsScalarTower R S T] [IsScalarTower k R T]
    [IsLocalization M T] (P : Derivation.couple k R S) : Derivation.couple k R T :=
  Compatible.mk
    (Derivation.extendOfIsLocalization M ((Algebra.linearMap S T).compDer P.val.1))
    P.val.2 <| funext fun r ↦ by
      have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := by
        simpa only [Algebra.ofId_apply] using Compatible.apply P r
      simp [IsScalarTower.algebraMap_apply R S T, hP]

/-- The upper component of `Compatible.extendOfIsLocalization M T P` is
`Derivation.extendOfIsLocalization M ((Algebra.linearMap S T).compDer P.val.1)`. -/
theorem Compatible.extendOfIsLocalization_left (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) :
    (Compatible.extendOfIsLocalization M T P).val.1 =
      Derivation.extendOfIsLocalization M ((Algebra.linearMap S T).compDer P.val.1) :=
  Compatible.mk_left _ _ _

/-- The upper derivation of `Compatible.extendOfIsLocalization M T P` agrees with `P.val.1` on the
image of `S`. -/
@[simp]
theorem Compatible.extendOfIsLocalization_left_algebraMap (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) (s : S) :
    (Compatible.extendOfIsLocalization M T P).val.1 (algebraMap S T s) =
      algebraMap S T (P.val.1 s) := by
  rw [Compatible.extendOfIsLocalization_left, extendOfIsLocalization_algebraMap]
  rfl

/-- `Compatible.extendOfIsLocalization M T P` has the same base derivation on `R` as `P`. -/
@[simp]
theorem Compatible.extendOfIsLocalization_right (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) :
    (Compatible.extendOfIsLocalization M T P).val.2 = P.val.2 :=
  Compatible.mk_right _ _ _

/-- Uniqueness of the localized compatible derivation pair: any compatible pair `Q` over `T`
extending `P.val.1` on `S` and having the same base derivation `P.val.2` equals
`Compatible.extendOfIsLocalization M T P`. -/
theorem Compatible.eq_extendOfIsLocalization (M : Submonoid S) [IsLocalization M T]
    (P : Derivation.couple k R S) {Q : Derivation.couple k R T}
    (h₁ : ∀ s : S, Q.val.1 (algebraMap S T s) = algebraMap S T (P.val.1 s))
    (h₂ : Q.val.2 = P.val.2) :
    Q = Compatible.extendOfIsLocalization M T P := by
  apply Subtype.ext
  apply Prod.ext
  · rw [Compatible.extendOfIsLocalization_left]
    exact Derivation.eq_extendOfIsLocalization M fun s ↦ h₁ s
  · simpa [extendOfIsLocalization_right] using h₂

/-- Repeated localization of a compatible derivation pair agrees with a single localization. -/
theorem Compatible.extendOfIsLocalization_trans {T₁ T₂ : Type*} [CommRing T₁] [CommRing T₂]
    [Algebra k T₁] [Algebra R T₁] [Algebra S T₁]
    [IsScalarTower k S T₁] [IsScalarTower R S T₁] [IsScalarTower k R T₁]
    [Algebra k T₂] [Algebra R T₂] [Algebra S T₂] [Algebra T₁ T₂]
    [IsScalarTower k S T₂] [IsScalarTower R S T₂] [IsScalarTower k R T₂]
    [IsScalarTower k T₁ T₂] [IsScalarTower R T₁ T₂] [IsScalarTower S T₁ T₂]
    (M₁ : Submonoid S) (M₂ : Submonoid T₁) (M₁₂ : Submonoid S)
    [IsLocalization M₁ T₁] [IsLocalization M₂ T₂] [IsLocalization M₁₂ T₂]
    (P : Derivation.couple k R S) :
    Compatible.extendOfIsLocalization M₂ T₂ (Compatible.extendOfIsLocalization M₁ T₁ P) =
      Compatible.extendOfIsLocalization M₁₂ T₂ P := by
  apply Subtype.ext
  apply Prod.ext
  · simp only [Compatible.extendOfIsLocalization_left]
    exact Derivation.extendOfIsLocalization_trans M₁ M₂ M₁₂ P.val.1
  · simp

/-- Localization of compatible derivation pairs preserves addition. -/
@[simp]
theorem Compatible.extendOfIsLocalization_add (M : Submonoid S) [IsLocalization M T]
    (P Q : Derivation.couple k R S) :
    Compatible.extendOfIsLocalization M T (P + Q) =
      Compatible.extendOfIsLocalization M T P + Compatible.extendOfIsLocalization M T Q :=
  (Compatible.eq_extendOfIsLocalization M (P + Q) (fun s ↦ by simp) (by simp)).symm

/-- Localization of compatible derivation pairs preserves `k`-scalar multiplication. -/
@[simp]
theorem Compatible.extendOfIsLocalization_smul (M : Submonoid S) [IsLocalization M T]
    (c : k) (P : Derivation.couple k R S) :
    Compatible.extendOfIsLocalization M T (c • P) =
      c • Compatible.extendOfIsLocalization M T P :=
  (Compatible.eq_extendOfIsLocalization M (c • P)
    (fun s ↦ by simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k S T]) (by simp)).symm

/-- Localization of compatible derivation pairs preserves the Lie bracket. -/
@[simp]
theorem Compatible.extendOfIsLocalization_lie (M : Submonoid S) [IsLocalization M T]
    (P Q : Derivation.couple k R S) :
    Compatible.extendOfIsLocalization M T ⁅P, Q⁆ =
      ⁅Compatible.extendOfIsLocalization M T P, Compatible.extendOfIsLocalization M T Q⁆ :=
  (Compatible.eq_extendOfIsLocalization M ⁅P, Q⁆
    (fun s ↦ by simp [Derivation.commutator_apply]) (by simp)).symm

end Compatible

end Derivation

namespace Ideal

/-- Extending global derivations shows that the pushforward of a derivative ideal into a
localization is contained in the derivative ideal of the pushforward. -/
theorem map_derivativeIdeal_le (k : Type*) {R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (S : Submonoid R) [IsLocalization S A] (I : Ideal R) :
    (I.derivativeIdeal k).map (algebraMap R A) ≤ (I.map (algebraMap R A)).derivativeIdeal k := by
  rw [Ideal.map_le_iff_le_comap, Ideal.derivativeIdeal_le_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mp (Ideal.le_derivativeIdeal k _), fun δ f hf ↦ ?_⟩
  rw [Ideal.mem_comap]
  have hmem := Ideal.apply_mem_derivativeIdeal k
    (((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S)
    (Ideal.mem_map_of_mem (algebraMap R A) hf)
  rw [Derivation.extendOfIsLocalization_algebraMap] at hmem
  exact hmem

/-- When `Ω[R⁄k]` is finitely presented over `R`, taking derivative ideals commutes with
localization. -/
theorem map_derivativeIdeal (k : Type*) {R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [Module.FinitePresentation R Ω[R⁄k]]
    (S : Submonoid R) [IsLocalization S A] (I : Ideal R) :
    (I.derivativeIdeal k).map (algebraMap R A) = (I.map (algebraMap R A)).derivativeIdeal k := by
  refine le_antisymm (map_derivativeIdeal_le k S I) ?_
  conv_lhs => rw [← Ideal.span_eq I, Ideal.map_span, Ideal.derivativeIdeal_span]
  refine Ideal.span_le.mpr (Set.union_subset ?_ ?_)
  · exact Set.image_subset_iff.mpr fun r hr ↦
      Ideal.mem_map_of_mem _ (Ideal.le_derivativeIdeal k I hr)
  · rintro _ ⟨_, ⟨D, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨s, δ, hδ⟩ := Derivation.exists_extendOfIsLocalization_eq_smul S D
    have hD : algebraMap R A s * D (algebraMap R A r) = algebraMap R A (δ r) := by
      simpa [Submonoid.smul_def, Algebra.smul_def] using
        (congrArg (fun d : Derivation k A A ↦ d (algebraMap R A r)) hδ).symm
    refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A s)).mp ?_
    rw [mul_comm, hD]
    exact Ideal.mem_map_of_mem _ (Ideal.apply_mem_derivativeIdeal k δ hr)

end Ideal
