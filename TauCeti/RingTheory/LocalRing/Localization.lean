/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Localization at the maximal ideal of a local ring and at its preimages, and local lifts

Every element of a local ring `S` outside its maximal ideal is a unit, so the localization of `S`
at its maximal ideal inverts only units and is `S` itself (Mathlib `IsLocalization.atUnits`).
This file names that equivalence, as an isomorphism of `R`-algebras for any `R`-algebra
structure on `S`, so that statements about `Localization.AtPrime (maximalIdeal S)` transfer to
`S` along a single map.

More generally, if a prime ideal `q` of an `R`-algebra `S` lies over the maximal ideal of a local
ring `R`, then the algebra map from `R` to any localization of `S` at `q` is local. Likewise, a ring
homomorphism `f : A →+* R` to a local ring extends to a local homomorphism from any localization of
`A` at the preimage `f⁻¹(𝔪_R)`. Hence an element whose image under `f` lies outside `𝔪_Rⁿ` stays
outside the `n`-th power of the maximal ideal of that localization.
For `f` the constant coefficient map of a polynomial ring over `R`, this says that a polynomial
whose constant coefficient lies outside `𝔪_R²` does not lie in the square of the maximal ideal of
the polynomial ring localized at `(𝔪_R, X_i)`.

A homomorphism `ψ : R →+* T` to a local ring which inverts the complement of a prime
`p` and maps `p` into the maximal ideal lifts to a local homomorphism from the localization of `R`
at `p`. For instance, a homomorphism to a field factors locally through the localization at its
kernel.

A homomorphism from a domain to a local ring therefore extends to a local domain that contains the
domain. It follows that every prime ideal in the kernel of a homomorphism `A → k` to a local ring is
the kernel of a homomorphism from `A` to a local domain that surjects onto `k` over `A`.

## Main results

* `IsLocalRing.algEquivLocalizationAtMaximalIdeal R S`: the `R`-algebra isomorphism from a local
  ring `S` to its localization at its maximal ideal.
* `IsLocalization.AtPrime.isLocalHom_lift`: the lift of a homomorphism to a local ring along the
  localization at a prime mapped into the maximal ideal is local.
* `IsLocalization.AtPrime.exists_algebra_isScalarTower_isLocalHom_of_liesOver`: a local `R`-algebra
  whose maximal ideal lies over `p` is a local algebra over the localization of `R` at `p`.
* `IsLocalization.AtPrime.exists_algebra_isScalarTower_isLocalHom`: a semifield `R`-algebra whose
  structure map has kernel `p` is a local algebra over the localization of `R` at `p`.
* `IsLocalization.AtPrime.isLocalHom_algebraMap_of_liesOver` and
  `Localization.AtPrime.isLocalHom_algebraMap_of_liesOver`: if `q` lies over `maximalIdeal R`, the
  algebra map from `R` to a localization at `q` is local.
* `TauCeti.algebraMap_notMem_maximalIdeal_pow`: an element whose image under `f : A →+* R` is not
  in `𝔪_Rⁿ` does not lie in the `n`-th power of the maximal ideal of a localization of `A` at
  `f⁻¹(𝔪_R)`.
* `AlgHom.exists_isLocalRing_comp_eq`: a homomorphism from a domain to a local ring extends to a
  local domain that contains the domain.
* `Ideal.exists_isLocalRing_ker_algebraMap_eq`: a prime ideal in the kernel of `A → k` is the kernel
  of `A → R` for a local domain `R` over `A` that surjects onto the local ring `k`.
-/

public section

universe u

namespace IsLocalRing

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [IsLocalRing S]

/-- A local `R`-algebra `S` is isomorphic, as an `R`-algebra, to its localization at its maximal
ideal: that localization inverts only units. -/
noncomputable def algEquivLocalizationAtMaximalIdeal :
    S ≃ₐ[R] Localization.AtPrime (maximalIdeal S) :=
  (IsLocalization.atUnits S (maximalIdeal S).primeCompl
    fun _ hx ↦ notMem_maximalIdeal.mp hx).restrictScalars R

/-- The local-ring equivalence maps an element to its image in the localization. -/
@[simp]
theorem algEquivLocalizationAtMaximalIdeal_apply (s : S) :
    algEquivLocalizationAtMaximalIdeal R S s =
      algebraMap S (Localization.AtPrime (maximalIdeal S)) s := by
  simpa only [algEquivLocalizationAtMaximalIdeal, AlgEquiv.restrictScalars_apply,
    Algebra.algebraMap_self_apply] using
    (IsLocalization.atUnits S (maximalIdeal S).primeCompl
      fun _ hx ↦ notMem_maximalIdeal.mp hx).commutes s

end IsLocalRing

namespace IsLocalization.AtPrime

open IsLocalRing

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] [Algebra R S]
  [IsLocalRing T] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]

/-- Let `ψ : R →+* T` be a homomorphism to a local ring which inverts the complement of a prime `p`
and maps `p` into the maximal ideal. Its lift to the localization `S` of `R` at `p` is a local
homomorphism. For `T` a field, `p` can be the kernel of `ψ`. -/
theorem isLocalHom_lift {ψ : R →+* T} (hψ : ∀ y : p.primeCompl, IsUnit (ψ y))
    (hp : p ≤ (maximalIdeal T).comap ψ) : IsLocalHom (IsLocalization.lift hψ : S →+* T) := by
  have := isLocalRing S p
  -- The maximal ideal of `S` is generated by `p`, which the lift sends to `ψ(p) ⊆ 𝔪_T`.
  refine ((local_hom_tfae _).out 1 3).mpr ?_
  rw [← map_eq_maximalIdeal p S, Ideal.map_map, IsLocalization.lift_comp]
  exact Ideal.map_le_iff_le_comap.mpr hp

variable (T) in
/-- Let `T` be a local `R`-algebra whose maximal ideal lies over the prime `p`. Then `T` is an
algebra over the localization `S` of `R` at `p`, compatibly with its `R`-algebra structure, and the
structure map `S →+* T` is local. -/
theorem exists_algebra_isScalarTower_isLocalHom_of_liesOver [Algebra R T]
    [(maximalIdeal T).LiesOver p] :
    ∃ _ : Algebra S T, IsScalarTower R S T ∧ IsLocalHom (algebraMap S T) := by
  have hunit (s : p.primeCompl) : IsUnit (algebraMap R T s) :=
    notMem_maximalIdeal.mp fun h ↦ s.property ((Ideal.mem_of_liesOver (maximalIdeal T) p _).mpr h)
  let : Algebra S T := (IsLocalization.lift hunit).toAlgebra
  exact ⟨this, .of_algebraMap_eq' (IsLocalization.lift_comp hunit).symm,
    isLocalHom_lift p hunit (Ideal.over_def (maximalIdeal T) p).le⟩

/-- Let `F` be a semifield `R`-algebra whose structure map has kernel the prime `p`. Then `F` is an
algebra over the localization `S` of `R` at `p`, compatibly with its `R`-algebra structure, and the
structure map `S →+* F` is local. -/
theorem exists_algebra_isScalarTower_isLocalHom (F : Type*) [Semifield F] [Algebra R F]
    (hp : RingHom.ker (algebraMap R F) = p) :
    ∃ _ : Algebra S F, IsScalarTower R S F ∧ IsLocalHom (algebraMap S F) := by
  have : IsLocalRing F := .of_isUnit_or_isUnit_of_isUnit_add fun a b h ↦ by
    rw [isUnit_iff_ne_zero] at h ⊢
    rw [isUnit_iff_ne_zero]
    contrapose! h
    rw [h.1, h.2, add_zero]
  have : (maximalIdeal F).LiesOver p := ⟨by
    -- The nonunits of `F` are zero, so their preimage in `R` is the kernel.
    ext r
    simp [← hp, RingHom.mem_ker, Ideal.mem_comap]⟩
  exact exists_algebra_isScalarTower_isLocalHom_of_liesOver F p

/-- If `q` is a prime ideal of an `R`-algebra `S` lying over the maximal ideal of the local ring
`R`, then the algebra map from `R` to any localization `T` of `S` at `q` is local. -/
theorem isLocalHom_algebraMap_of_liesOver {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalRing R] (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime T q]
    [q.LiesOver (maximalIdeal R)] :
    IsLocalHom (algebraMap R T) := by
  have := isLocalRing T q
  -- `𝔪_T` lies over `q`, which lies over `𝔪_R`.
  refine ((local_hom_tfae _).out 1 5).mpr ?_
  rw [← Ideal.under_def, ← Ideal.under_under (B := S), under_maximalIdeal T q,
    ← q.over_def (maximalIdeal R)]

end IsLocalization.AtPrime

namespace Localization.AtPrime

/-- If `q` is a prime ideal of an `R`-algebra `S` lying over the maximal ideal of the local ring
`R`, then `algebraMap R (Localization.AtPrime q)` is a local homomorphism. -/
theorem isLocalHom_algebraMap_of_liesOver {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [IsLocalRing R] (q : Ideal S) [q.IsPrime]
    [q.LiesOver (IsLocalRing.maximalIdeal R)] :
    IsLocalHom (algebraMap R (Localization.AtPrime q)) :=
  IsLocalization.AtPrime.isLocalHom_algebraMap_of_liesOver q

end Localization.AtPrime

namespace TauCeti

open _root_.IsLocalRing Ideal

variable {A R : Type*} [CommSemiring A] [CommSemiring R] [IsLocalRing R]

/-- Let `f : A →+* R` be a ring homomorphism to a local ring. An element of `A` whose image under
`f` is not in `𝔪_Rⁿ` does not lie in the `n`-th power of the maximal ideal of a localization `L` of
`A` at `f⁻¹(𝔪_R)`: `f` extends to a local homomorphism `L →+* R`. -/
theorem algebraMap_notMem_maximalIdeal_pow {L : Type*} [CommSemiring L] [Algebra A L]
    {f : A →+* R} [IsLocalization.AtPrime L ((maximalIdeal R).comap f)] [IsLocalRing L]
    {n : ℕ} {a : A} (ha : f a ∉ maximalIdeal R ^ n) :
    algebraMap A L a ∉ maximalIdeal L ^ n := by
  have hf (s : ((maximalIdeal R).comap f).primeCompl) : IsUnit (f s) :=
    notMem_maximalIdeal.mp s.property
  -- The extension `L →+* R` of `f` is local, so it maps `𝔪_Lⁿ` into `𝔪_Rⁿ`.
  have := IsLocalization.AtPrime.isLocalHom_lift (S := L) _ hf le_rfl
  refine fun h ↦ ha ?_
  rw [← IsLocalization.lift_eq (S := L) hf a]
  exact le_comap_pow _ n (maximalIdeal_comap (IsLocalization.lift (S := L) hf) ▸ h)

end TauCeti

/-- A homomorphism of algebras from a domain `R` to a local ring `k` extends to a local domain that
contains `R`: the localization of `R` at the preimage of the maximal ideal of `k`. -/
theorem AlgHom.exists_isLocalRing_comp_eq {A k : Type*} {R : Type u} [CommRing A] [CommRing R]
    [IsDomain R] [CommRing k] [IsLocalRing k] [Algebra A R] [Algebra A k] (f : R →ₐ[A] k) :
    ∃ (L : Type u) (_ : CommRing L) (_ : IsDomain L) (_ : IsLocalRing L) (_ : Algebra A L)
      (i : R →ₐ[A] L) (g : L →ₐ[A] k), Function.Injective i ∧ g.comp i = f := by
  let P : Ideal R := (IsLocalRing.maximalIdeal k).comap f
  let g : Localization.AtPrime P →ₐ[A] k :=
    IsLocalization.liftAlgHom (M := P.primeCompl) (f := f) fun y ↦
      IsLocalRing.notMem_maximalIdeal.1 y.property
  exact ⟨Localization.AtPrime P, inferInstance,
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors, inferInstance,
    inferInstance, IsScalarTower.toAlgHom A R _, g,
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors, AlgHom.ext fun x ↦ by simp [g]⟩

/-- Let `k` be a local ring over `A`. Every prime ideal `𝔮` of `A` in the kernel of `A → k` is the
kernel of the structure map of a local domain over `A` that surjects onto `k`. -/
theorem Ideal.exists_isLocalRing_ker_algebraMap_eq {A k : Type u} [CommRing A] [CommRing k]
    [IsLocalRing k] [Algebra A k] {𝔮 : Ideal A} [𝔮.IsPrime]
    (h𝔮 : 𝔮 ≤ RingHom.ker (algebraMap A k)) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R) (_ : Algebra A R)
      (f : R →ₐ[A] k), Function.Surjective f ∧ RingHom.ker (algebraMap A R) = 𝔮 := by
  -- localize the polynomial ring over `A ⧸ 𝔮` in one variable for each element of `k`
  let f : MvPolynomial k (A ⧸ 𝔮) →ₐ[A] k :=
    MvPolynomial.aevalTower (Ideal.Quotient.liftₐ 𝔮 (Algebra.ofId A k) h𝔮) id
  obtain ⟨L, _, _, _, _, i, g, hi, hg⟩ := f.exists_isLocalRing_comp_eq
  refine ⟨L, _, inferInstance, inferInstance, _, g, fun x ↦ ⟨i (.X x), ?_⟩, ?_⟩
  · rw [← AlgHom.comp_apply, hg]
    simp [f]
  · rw [← i.comp_algebraMap, IsScalarTower.algebraMap_eq A (A ⧸ 𝔮)]
    exact (RingHom.ker_comp_of_injective _ hi).trans
      ((RingHom.ker_comp_of_injective _ (MvPolynomial.C_injective _ _)).trans 𝔮.mk_ker)
