/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Algebra.Epi
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Epi algebras and formally unramified algebras

Whether an `R`-algebra `T` is formally unramified depends only on the image of `R` in `T`, and
enlarging this image preserves formal unramifiedness.

An epi `R`-algebra `A` (`Algebra.IsEpi R A`) is formally unramified: two `R`-algebra maps out of
`A` into any commutative `R`-algebra agree as soon as they agree on the image of `R`, which they
always do. In particular a monomorphism of affine schemes is formally unramified.

Conversely, let `A` be a formally unramified `R`-algebra, essentially of finite type and integral,
such that the elements `1 ⊗ a - a ⊗ 1` of `A ⊗[R] A` are nilpotent. Then `A` is epi and finite, so
`R → A` is surjective. This applies when every element of `A` is a scalar up to a nilpotent, and,
if a prime `p` vanishes in `A`, when every element of `A` has a `p`-power which is a scalar. By the
first case, a ring homomorphism out of a formally unramified `S`-algebra, essentially of finite
type, that carries `S` into a subring, and takes values in the subring up to nilpotents, takes
values in the subring. The condition on the type is needed: if `P` is the perfection of `𝔽_p[x]`,
then `P / x` is formally unramified over `𝔽_p`, and its elements are constants up to nilpotents, but
not all of them are constants.

## Main results

* `Algebra.FormallyUnramified.of_range_le`: if `T` is formally unramified over `R'` and the image
  of `R` in `T` contains that of `R'`, then `T` is formally unramified over `R`.
* `Algebra.FormallyUnramified.of_isEpi`: an epi algebra is formally unramified.
* `Algebra.FormallyUnramified.surjective_algebraMap_of_forall_isNilpotent_tmul_sub`: a formally
  unramified integral algebra `A`, essentially of finite type, in which all `1 ⊗ a - a ⊗ 1` are
  nilpotent is a quotient of the base ring.
* `Algebra.FormallyUnramified.surjective_algebraMap_of_forall_exists_isNilpotent_sub`,
  `Algebra.FormallyUnramified.surjective_algebraMap_of_forall_exists_pow_mem_range`: the cases of an
  algebra whose elements are scalars up to nilpotents, respectively have `p`-powers that are scalars.
* `RingHom.map_mem_of_formallyUnramified_of_forall_exists_isNilpotent_sub`: the statement on
  subrings.
-/

public section

open scoped TensorProduct

namespace Algebra.FormallyUnramified

/-- **Enlarging the image of the base.** If `T` is formally unramified over `R'` and the image of
`R` in `T` contains the image of `R'`, then `T` is formally unramified over `R`. No map between `R`
and `R'` is needed. -/
theorem of_range_le {R R' T : Type*} [CommRing R] [CommRing R'] [CommRing T] [Algebra R T]
    [Algebra R' T] [Algebra.FormallyUnramified R' T]
    (h : (algebraMap R' T).range ≤ (algebraMap R T).range) : Algebra.FormallyUnramified R T := by
  -- Factor `R → T` through its image `A`, over which `T` is unramified since `R' → T` factors
  -- through `A` as well.
  let A := (algebraMap R T).range
  let := (algebraMap R T).rangeRestrict.toAlgebra
  let := ((algebraMap R' T).codRestrict A fun r ↦ h ⟨r, rfl⟩).toAlgebra
  have : IsScalarTower R A T := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R' A T := .of_algebraMap_eq fun _ ↦ rfl
  have : FormallyUnramified A T := .of_restrictScalars R' A T
  have : FormallyUnramified R A :=
    .of_surjective (Algebra.ofId R A) (algebraMap R T).rangeRestrict_surjective
  exact .comp R A T

/-- An epi algebra is formally unramified: algebra maps out of it are determined by the structure
map. -/
instance of_isEpi {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsEpi R A] :
    Algebra.FormallyUnramified R A :=
  iff_comp_injective.mpr fun _ _ _ _ _ _ _ _ ↦ AlgHom.toRingHom_injective <|
    Algebra.IsEpi.ringHom_ext <| (AlgHom.comp_algebraMap _).trans (AlgHom.comp_algebraMap _).symm

/-- Let `A` be a formally unramified integral `R`-algebra, essentially of finite type. If
`1 ⊗ a - a ⊗ 1` is nilpotent in `A ⊗[R] A` for every `a` in `A`, then `R → A` is surjective.
Integrality is needed, as localizations of `R` show. -/
theorem surjective_algebraMap_of_forall_isNilpotent_tmul_sub
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] [Algebra.IsIntegral R A]
    (h : ∀ a : A, IsNilpotent ((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A))) :
    Function.Surjective (algebraMap R A) := by
  -- `A` is a localization of a subalgebra of finite type at elements that are units in `A`. By
  -- integrality they are units in the subalgebra, so the subalgebra is `A`.
  have hu : EssFiniteType.submonoid R A ≤ IsUnit.submonoid (EssFiniteType.subalgebra R A) :=
    fun _ ↦ Subalgebra.isUnit_iff_isUnit_val_of_isIntegral.2
  have : Algebra.FiniteType R A := .of_surjective (EssFiniteType.subalgebra R A).val
    (IsLocalization.atUnits _ (EssFiniteType.submonoid R A) (S := A) hu).surjective
  have : Module.Finite R A := Algebra.IsIntegral.finite
  -- The kernel of `A ⊗ A → A` is finitely generated by nilpotents, hence nilpotent.
  have hK : IsNilpotent (KaehlerDifferential.ideal R A) := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical (KaehlerDifferential.ideal_fg R A)).2 ?_
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le, Set.range_subset_iff]
    exact h
  refine Algebra.isEpi_iff_surjective_algebraMap_of_finite.1 <|
    (Algebra.isEpi_iff_forall_one_tmul_eq R A).2 <| AlgHom.congr_fun <|
      FormallyUnramified.ext (g₁ := Algebra.TensorProduct.includeRight)
        (g₂ := Algebra.TensorProduct.includeLeft) _ hK fun a ↦ Ideal.Quotient.eq.2 ?_
  exact KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a

/-- Let `A` be a formally unramified `R`-algebra, essentially of finite type. If every element of
`A` differs from a scalar by a nilpotent, then `R → A` is surjective. -/
theorem surjective_algebraMap_of_forall_exists_isNilpotent_sub
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] (h : ∀ a, ∃ r, IsNilpotent (a - algebraMap R A r)) :
    Function.Surjective (algebraMap R A) := by
  -- If `(a - r) ^ n = 0`, then `a` is a root of the monic polynomial `(X - r) ^ n`.
  have : Algebra.IsIntegral R A := ⟨fun a ↦ by
    obtain ⟨r, n, hn⟩ := h a
    exact ⟨(.X - .C r) ^ n, (Polynomial.monic_X_sub_C r).pow n, by simp [hn]⟩⟩
  refine surjective_algebraMap_of_forall_isNilpotent_tmul_sub fun a ↦ ?_
  obtain ⟨r, hr⟩ := h a
  have key := (Commute.all _ _).isNilpotent_sub
    (hr.map (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A))
    (hr.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A))
  rwa [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_sub_sub_cancel_right] at key

/-- Let `A` be a formally unramified `R`-algebra, essentially of finite type, in which the prime `p`
vanishes. If every element of `A` has a `p`-power in the image of `R`, then `R → A` is surjective.
Unramifiedness is needed: `𝔽_p[t ^ p] → 𝔽_p[t]` is not surjective. -/
theorem surjective_algebraMap_of_forall_exists_pow_mem_range
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] {p : ℕ} [Fact p.Prime] (hp : (p : A) = 0)
    (h : ∀ a : A, ∃ n, a ^ p ^ n ∈ (algebraMap R A).range) :
    Function.Surjective (algebraMap R A) := by
  have : Algebra.IsIntegral R A := ⟨fun a ↦ by
    obtain ⟨n, r, hr⟩ := h a
    exact .of_pow (pow_pos (Fact.out : p.Prime).pos n) (hr ▸ isIntegral_algebraMap)⟩
  have hp' : (p : A ⊗[R] A) = 0 := by
    rw [← map_natCast (algebraMap A (A ⊗[R] A)), hp, map_zero]
  refine surjective_algebraMap_of_forall_isNilpotent_tmul_sub fun a ↦ ?_
  obtain ⟨n, r, hr⟩ := h a
  refine ⟨p ^ n, ?_⟩
  rw [← TauCeti.iterate_powRingHom hp', iterate_map_sub, TauCeti.iterate_powRingHom,
    TauCeti.iterate_powRingHom, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    one_pow, ← hr, Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]

end Algebra.FormallyUnramified

/-- **Unramified algebras do not see nilpotent corrections.** Let `T` be a formally unramified
`S`-algebra, essentially of finite type, and `f : T →+* A` a ring homomorphism that carries `S` into
a subring `B`. If every value of `f` differs from an element of `B` by a nilpotent, then every value
of `f` lies in `B`. -/
theorem RingHom.map_mem_of_formallyUnramified_of_forall_exists_isNilpotent_sub
    {S T A : Type*} [CommRing S] [CommRing T] [Algebra S T] [Algebra.FormallyUnramified S T]
    [Algebra.EssFiniteType S T] [CommRing A] (f : T →+* A) (B : Subring A)
    (hS : ∀ s, f (algebraMap S T s) ∈ B) (hT : ∀ t, ∃ b ∈ B, IsNilpotent (f t - b)) (t : T) :
    f t ∈ B := by
  let _ : Algebra S B := ((f.comp (algebraMap S T)).codRestrict B hS).toAlgebra
  let _ : Algebra S A := (f.comp (algebraMap S T)).toAlgebra
  have : IsScalarTower S B A := .of_algebraMap_eq fun _ ↦ rfl
  -- The image `C` of `B ⊗ T` is an unramified `B`-algebra, essentially of finite type.
  let φ : B ⊗[S] T →ₐ[B] A :=
    Algebra.TensorProduct.lift (Algebra.ofId B A) { f with commutes' := fun _ ↦ rfl }
      fun _ _ ↦ .all _ _
  have hφ (b : B) (t : T) : φ (b ⊗ₜ t) = b * f t := Algebra.TensorProduct.lift_tmul ..
  have : Algebra.FormallyUnramified B φ.range :=
    .of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have : Algebra.EssFiniteType B φ.range :=
    .of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have h (x : B ⊗[S] T) : ∃ b : B, IsNilpotent (φ x - b) := by
    induction x with
    | tmul b t =>
      obtain ⟨b', hb', h⟩ := hT t
      refine ⟨b * ⟨b', hb'⟩, ?_⟩
      rw [hφ, Subring.coe_mul, ← mul_sub]
      exact (Commute.all _ _).isNilpotent_mul_left h
    | add x y hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨b', hb'⟩ := hy
      refine ⟨b + b', ?_⟩
      rw [map_add, Subring.coe_add, add_sub_add_comm]
      exact (Commute.all _ _).isNilpotent_add hb hb'
  have hsurj : Function.Surjective (algebraMap B φ.range) := by
    refine Algebra.FormallyUnramified.surjective_algebraMap_of_forall_exists_isNilpotent_sub ?_
    rintro ⟨_, x, rfl⟩
    obtain ⟨b, hb⟩ := h x
    exact ⟨b, (IsNilpotent.map_iff (f := φ.range.val) Subtype.val_injective).1 hb⟩
  obtain ⟨b, hb⟩ := hsurj ⟨f t, 1 ⊗ₜ t, by simp [hφ]⟩
  have hb : (b : A) = f t := congrArg Subtype.val hb
  exact hb ▸ b.property
