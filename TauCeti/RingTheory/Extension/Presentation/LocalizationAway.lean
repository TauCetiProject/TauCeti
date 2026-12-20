/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Extension.Cotangent.LocalizationAway

/-!
# Presentations of away localizations from generic generation of the kernel

Let `ϕ : R[V] → A` be a surjection of `R`-algebras, `g ∈ R[V]`, and `T` a localization of `A`
away from `ϕ g`. Suppose `k` is a family in `R[V]` whose elements vanish in `T` and which
generates `ker ϕ` after inverting `g`, in the sense that every element of `ker ϕ` lies in
`Ideal.span (Set.range k)` after multiplying by some power of `g`. Then `T` is presented over `R`
by one generator inverting `ϕ g` together with the variables `V`, subject to the relation
`g * Y - 1` and the relations `k`.

## Main definitions

* `Algebra.Presentation.localizationAwayOfSurjective`: the resulting presentation of `T` over `R`
  with generators indexed by `Unit ⊕ V` and relations indexed by `Unit ⊕ τ`.
-/

public section

open MvPolynomial

namespace Algebra.Presentation

variable {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
variable (T : Type*) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]

private theorem aeval_localizationAwayOfSurjective_surjective {V : Type*}
    {ϕ : MvPolynomial V R →ₐ[R] A} (hϕ : Function.Surjective ϕ) (g : MvPolynomial V R)
    [IsLocalization.Away (ϕ g) T] :
    Function.Surjective (aeval (R := R)
      (Sum.elim (fun _ : Unit ↦ IsLocalization.Away.invSelf (S := T) (ϕ g))
        (fun v ↦ algebraMap A T (ϕ (X v))))) := by
  have hcomp : aeval (R := R) (fun v ↦ algebraMap A T (ϕ (X v))) =
      (IsScalarTower.toAlgHom R A T).comp ϕ := by ext v; simp
  intro t
  obtain ⟨⟨a, _, n, rfl⟩, ht⟩ := IsLocalization.surj (.powers (ϕ g)) t
  obtain ⟨p, rfl⟩ := hϕ a
  refine ⟨rename Sum.inr p * X (Sum.inl ()) ^ n, ?_⟩
  rw [map_mul, aeval_rename, Sum.elim_comp_inr, hcomp, map_pow, aeval_X, Sum.elim_inl]
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  rw [← ht, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

private theorem span_range_localizationAwayOfSurjective_eq_ker {V τ : Type*}
    {ϕ : MvPolynomial V R →ₐ[R] A} (g : MvPolynomial V R) [IsLocalization.Away (ϕ g) T]
    (k : τ → MvPolynomial V R) (hk : ∀ l, algebraMap A T (ϕ (k l)) = 0)
    (hg : ∀ x ∈ RingHom.ker (ϕ : MvPolynomial V R →+* A),
      ∃ n : ℕ, g ^ n * x ∈ Ideal.span (Set.range k)) :
    Ideal.span (Set.range (Sum.elim (fun _ : Unit ↦ rename Sum.inr g * X (Sum.inl ()) - 1)
        (fun l ↦ rename Sum.inr (k l)))) =
      RingHom.ker (aeval (R := R)
        (Sum.elim (fun _ : Unit ↦ IsLocalization.Away.invSelf (S := T) (ϕ g))
          (fun v ↦ algebraMap A T (ϕ (X v)))) : MvPolynomial (Unit ⊕ V) R →+* T) := by
  let J := Ideal.span (Set.range k)
  let g' := Ideal.Quotient.mk J g
  let ψ : MvPolynomial V R →ₐ[R] T := (IsScalarTower.toAlgHom R A T).comp ϕ
  let ρ : (MvPolynomial V R ⧸ J) →ₐ[R] T :=
    Ideal.Quotient.liftₐ J ψ fun x hx ↦ RingHom.mem_ker.mp <|
      (Ideal.span_le (I := RingHom.ker (ψ : MvPolynomial V R →+* T))).mpr
        (Set.range_subset_iff.mpr fun l ↦ RingHom.mem_ker.mpr (hk l)) hx
  have hρ (p) : ρ (Ideal.Quotient.mk J p) = algebraMap A T (ϕ p) := Ideal.Quotient.lift_mk J _ _
  let L := Localization.Away g'
  let ι : L →ₐ[R] T :=
    IsLocalization.liftAlgHom (M := .powers g') (f := ρ) fun ⟨_, n, rfl⟩ ↦ by
      simpa [g', map_pow, hρ] using (IsLocalization.Away.algebraMap_isUnit (S := T) (ϕ g)).pow n
  have hι_mk (p) : ι (algebraMap (MvPolynomial V R ⧸ J) L (Ideal.Quotient.mk J p)) =
      algebraMap A T (ϕ p) := by simp [ι, hρ]
  have hι : Function.Injective (ι : L →+* T) := (injective_iff_map_eq_zero _).mpr fun z hz ↦ by
    obtain ⟨⟨x, _, r, rfl⟩, hzx⟩ := IsLocalization.surj (.powers g') z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.coe_coe] at hz
    have h0 : algebraMap A T (ϕ p) = 0 := by simpa [hz, hι_mk] using (congrArg ι hzx).symm
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (.powers (ϕ g)) T _).mp h0
    obtain ⟨n, hn⟩ := hg (g ^ m * p) (by simpa [RingHom.mem_ker] using hm)
    have hp0 : algebraMap (MvPolynomial V R ⧸ J) L (Ideal.Quotient.mk J p) = 0 :=
      (IsLocalization.map_eq_zero_iff (.powers g') L _).mpr ⟨⟨g' ^ (n + m), n + m, rfl⟩, by
        simpa [g', ← map_pow, ← map_mul, pow_add, mul_assoc, Ideal.Quotient.eq_zero_iff_mem]
          using hn⟩
    exact ((IsLocalization.Away.algebraMap_isUnit (S := L) g').pow r).mul_left_eq_zero.mp
      (by simpa [map_pow, hp0] using hzx)
  let P := Generators.naive (R := R) (I := J)
  let Q := Generators.localizationAway (R := MvPolynomial V R ⧸ J) L g'
  have haeval : aeval (R := R)
      (Sum.elim (fun _ : Unit ↦ IsLocalization.Away.invSelf (S := T) (ϕ g))
        (fun v ↦ algebraMap A T (ϕ (X v)))) = ι.comp (aeval (Q.comp P).val) := by
    ext (_ | v)
    · apply (IsLocalization.Away.algebraMap_isUnit (S := T) (ϕ g)).mul_left_cancel
      simp only [aeval_X, Sum.elim_inl, AlgHom.comp_apply, Generators.comp_val, Q,
        Generators.localizationAway_val]
      rw [IsLocalization.Away.mul_invSelf, ← hι_mk g, ← map_mul,
        IsLocalization.Away.mul_invSelf, map_one]
    · simp [P, hι_mk]
  have htoComp : (Q.toComp P).toAlgHom = rename Sum.inr := by ext i; simp [Generators.Hom.toAlgHom]
  rw [haeval, AlgHom.comp_toRingHom, RingHom.ker_comp_of_injective _ hι,
    ← Generators.ker_eq_ker_aeval_val,
    Generators.comp_localizationAway_ker g' P g
      (RingHom.congr_fun (Ideal.Quotient.algebraMap_eq J) g),
    Generators.ker_naive, Ideal.map_span, htoComp, Set.Sum.elim_range, Ideal.span_union,
    Set.range_const, sup_comm]
  simp [← Set.range_comp, Function.comp_def]

/-- If `ϕ : R[V] → A` is a surjective `R`-algebra homomorphism, `T` is a localization of `A` away
from `ϕ g`, and `k : τ → R[V]` is a family vanishing in `T` such that every element of `ker ϕ`
lies in `Ideal.span (Set.range k)` after multiplying by some power of `g`, then `T` is presented
over `R` by one generator inverting `ϕ g` together with the images of the variables `X v`, subject
to the relation `g * Y - 1` and the relations `k`. -/
noncomputable def localizationAwayOfSurjective {V τ : Type*} {ϕ : MvPolynomial V R →ₐ[R] A}
    (hϕ : Function.Surjective ϕ) (g : MvPolynomial V R) [IsLocalization.Away (ϕ g) T]
    (k : τ → MvPolynomial V R) (hk : ∀ l, algebraMap A T (ϕ (k l)) = 0)
    (hg : ∀ x ∈ RingHom.ker (ϕ : MvPolynomial V R →+* A),
      ∃ n : ℕ, g ^ n * x ∈ Ideal.span (Set.range k)) :
    Presentation R T (Unit ⊕ V) (Unit ⊕ τ) where
  toGenerators := Generators.ofSurjective
    (Sum.elim (fun _ ↦ IsLocalization.Away.invSelf (ϕ g)) (fun v ↦ algebraMap A T (ϕ (X v))))
    (aeval_localizationAwayOfSurjective_surjective T hϕ g)
  relation :=
    Sum.elim (fun _ ↦ rename Sum.inr g * X (Sum.inl ()) - 1) (fun l ↦ rename Sum.inr (k l))
  span_range_relation_eq_ker := by
    rw [Generators.ker_eq_ker_aeval_val]
    exact span_range_localizationAwayOfSurjective_eq_ker T g k hk hg

/-- The generators of `localizationAwayOfSurjective` are the inverse of `ϕ g` and the images of
the variables `X v`. -/
@[simp]
theorem localizationAwayOfSurjective_val {V τ : Type*} {ϕ : MvPolynomial V R →ₐ[R] A}
    (hϕ : Function.Surjective ϕ) (g : MvPolynomial V R) [IsLocalization.Away (ϕ g) T]
    (k : τ → MvPolynomial V R) (hk : ∀ l, algebraMap A T (ϕ (k l)) = 0)
    (hg : ∀ x ∈ RingHom.ker (ϕ : MvPolynomial V R →+* A),
      ∃ n : ℕ, g ^ n * x ∈ Ideal.span (Set.range k)) :
    (localizationAwayOfSurjective T hϕ g k hk hg).val =
      Sum.elim (fun _ ↦ IsLocalization.Away.invSelf (ϕ g))
        (fun v ↦ algebraMap A T (ϕ (X v))) := (rfl)

/-- The relations of `localizationAwayOfSurjective` are `g * Y - 1` and the relations `k l`. -/
@[simp]
theorem localizationAwayOfSurjective_relation {V τ : Type*} {ϕ : MvPolynomial V R →ₐ[R] A}
    (hϕ : Function.Surjective ϕ) (g : MvPolynomial V R) [IsLocalization.Away (ϕ g) T]
    (k : τ → MvPolynomial V R) (hk : ∀ l, algebraMap A T (ϕ (k l)) = 0)
    (hg : ∀ x ∈ RingHom.ker (ϕ : MvPolynomial V R →+* A),
      ∃ n : ℕ, g ^ n * x ∈ Ideal.span (Set.range k)) :
    (localizationAwayOfSurjective T hϕ g k hk hg).relation =
      Sum.elim (fun _ ↦ rename Sum.inr g * X (Sum.inl ()) - 1)
        (fun l ↦ rename Sum.inr (k l)) := (rfl)

end Algebra.Presentation
