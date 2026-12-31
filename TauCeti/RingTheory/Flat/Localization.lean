/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Tensor
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.Localization.Module.TensorProduct

/-!
# Flatness and localization

For an `R`-algebra `S` and primes `q` of `S` and `p = q ∩ R` of `R`, the local homomorphism
`R_p → S_q` is flat iff `S_q` is flat over `R`: flatness over `R_p` and over `R` agree for an
`R_p`-module, by Mathlib's `Module.flat_iff_of_isLocalization`. Stalk maps of morphisms of affine
schemes are such local homomorphisms, so this is how flatness is read off from a stalk.

When `S` is flat over `R`, the local homomorphism `R_p → S_q` is moreover faithfully flat, so
extending an ideal of `R` to `S_q` and contracting it back to `R` gives the same ideal as doing so
through `R_p`.

Localization also commutes with a principal quotient, and hence preserves the flatness
condition on that quotient.

Mathlib's `Module.Flat.of_isLocalizedModule` shows that a localization `M'` of a flat `S`-module
`M` at a submonoid `T` is flat over the localized ring; then `M'` is also flat over `S` itself,
since the localized ring is flat over `S`.

## Main results

* `Algebra.flat_localizedModule_quotient_span_singleton_iff`: the two presentations of a
  localized principal quotient have equivalent flatness.
* `Localization.flat_localRingHom_iff`: the local homomorphism `R_p → S_q` is flat iff `S_q` is
  flat over `R`.
* `Ideal.comap_map_localization_atPrime_of_flat`: for `S` flat over `R`, an ideal `I` of `R` and a
  prime `q` of `S` over `p`, an element of `R` lies in `I S_q` iff it lies in `I R_p`.
* `Module.Flat.baseChange_localizedModule_of_flat_comap`: flatness at the contracted prime
  implies flatness of the localized base change.
* `Module.Flat.of_isLocalization_of_le`: for submonoids `M ≤ N` of `S`, if the localization at `M`
  is flat over `R`, then the localization at `N` is flat over `R`.
* `Module.Flat.localization_atPrime_of_le`: if `S_m` is flat over `R`, then `S_q` is flat over `R`
  for each prime `q ≤ m`.
* `Module.Flat.localization_atPrime_tensorProduct`: for a prime `q` of `R' ⊗[R] S` over `q₀` in `S`
  with `S_{q₀}` flat over `R`, the local ring at `q` is flat over `R'`.
* `Module.Flat.of_isLocalization_atPrime_of_flat`: if a local ring `T` is flat over `R` and over an
  `R`-algebra `S`, and lies over the prime `q` of `S`, then `S_q` is flat over `R`.
* `IsLocalizedModule.flat`: a localization of a flat module is flat over the base ring.
* `Module.Flat.baseChange_of_isUnit_algebraMap`: if the localization of `M` at a submonoid is flat,
  the base change of `M` to every algebra in which the submonoid becomes invertible is flat.
* `IsLocalization.exists_algebra_isScalarTower_flat`: a flat `R`-algebra in which a submonoid `M`
  becomes invertible is a flat algebra over the localization of `R` at `M`.
-/

public section

namespace Localization

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The local homomorphism `R_p → S_q` at primes `q` over `p` is flat iff `S_q` is flat over
`R`. -/
theorem flat_localRingHom_iff (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (h : p = q.comap (algebraMap R S)) :
    (localRingHom p q (algebraMap R S) h).Flat ↔ Module.Flat R (Localization.AtPrime q) := by
  have : q.LiesOver p := ⟨h⟩
  let := AtPrime.algebraOfLiesOver p q
  rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl]
  exact RingHom.flat_algebraMap_iff

end Localization

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- For a flat `R`-algebra `S` and a prime `q` of `S` over `p`, an ideal `I` of `R` has the same
saturation at `q` as at `p`: an element of `R` lies in `I S_q` iff it lies in `I R_p`, since
`R_p → S_q` is faithfully flat. -/
theorem comap_map_localization_atPrime_of_flat [Module.Flat R S] (I : Ideal R) (q : Ideal S)
    [q.IsPrime] :
    (I.map (algebraMap R (Localization.AtPrime q))).comap
        (algebraMap R (Localization.AtPrime q)) =
      (I.map (algebraMap R (Localization.AtPrime (q.comap (algebraMap R S))))).comap
        (algebraMap R (Localization.AtPrime (q.comap (algebraMap R S)))) := by
  have : q.LiesOver (q.comap (algebraMap R S)) := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver (q.comap (algebraMap R S)) q
  rw [IsScalarTower.algebraMap_eq R (Localization.AtPrime (q.comap (algebraMap R S)))
    (Localization.AtPrime q), ← Ideal.map_map, ← Ideal.comap_comap,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

end Ideal

namespace Algebra

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- The localized quotient by one equation is flat over `R` if and only if the quotient of
the localized algebra by the image of the equation is flat over `R`. -/
theorem flat_localizedModule_quotient_span_singleton_iff (b : B)
    (P : Submonoid B) (C : Type*) [CommRing C] [Algebra B C] [Algebra R C]
    [IsScalarTower R B C] [IsLocalization P C] :
    Module.Flat R (LocalizedModule P (B ⧸ Ideal.span {b})) ↔
      Module.Flat R (C ⧸ Ideal.span {algebraMap B C b}) := by
  let ψ := (Ideal.span {b} : Submodule B B).toLocalizedQuotient' C P (Algebra.linearMap B C)
  let e := IsLocalizedModule.iso P ψ
  have hloc : (Ideal.span {b} : Submodule B B).localized' C P (Algebra.linearMap B C) =
      Ideal.span {algebraMap B C b} := by
    rw [Submodule.localized'_span, Set.image_singleton, Algebra.linearMap_apply]
  let e' := (e.restrictScalars R).trans
    ((Submodule.quotEquivOfEq _ _ hloc).restrictScalars R)
  exact ⟨fun _ ↦ Module.Flat.of_linearEquiv e'.symm,
    fun _ ↦ Module.Flat.of_linearEquiv e'⟩

end Algebra

namespace Module.Flat

open TensorProduct LinearMap Algebra.TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {R A B S M : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  [Algebra R A] [Algebra R B] [Algebra R S] [AddCommGroup M] [Module R M] [Module S M]
  [IsScalarTower R S M]

/-- Flatness of a module localized at the contracted prime ascends to the localization
of its base change at the original prime. -/
theorem baseChange_localizedModule_of_flat_comap (f : A →ₐ[R] B)
    (q : Ideal (B ⊗[R] S)) [q.IsPrime]
    (h : Flat A (LocalizedModule
      (q.comap (Algebra.TensorProduct.map f (AlgHom.id R S)).toRingHom).primeCompl
      ((A ⊗[R] S) ⊗[S] M))) :
    Flat B (LocalizedModule q.primeCompl ((B ⊗[R] S) ⊗[S] M)) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  apply (Flat.iff_lTensor_injective' (R := B)
    (M := LocalizedModule q.primeCompl ((B ⊗[R] S) ⊗[S] M))).mpr
  intro J
  let : Module A J := Module.compHom J (algebraMap A B)
  let : IsScalarTower A B J := IsScalarTower.of_compHom A B J
  let : IsScalarTower R A J := IsScalarTower.to₁₂₄ R A B J
  apply q.lTensor_injective_localizedModule_tensor_of_comap (R := R) (A := A) J.subtype
  have hf : IsScalarTower.toAlgHom R A B = f :=
    AlgHom.ext fun a ↦ by simp [IsScalarTower.toAlgHom_apply, RingHom.algebraMap_toAlgebra]
  rw [hf]
  exact h.lTensor_preserves_injective_linearMap _ Subtype.val_injective

end Module.Flat

namespace Module.Flat

open TensorProduct

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Let `M ≤ N` be submonoids of an `R`-algebra `S`. If the localization `B` of `S` at `M` is flat
over `R`, then the localization `C` of `S` at `N` is flat over `R`, as a localization of `B`. -/
theorem of_isLocalization_of_le {M N : Submonoid S} (h : M ≤ N) (B C : Type*) [CommSemiring B]
    [CommSemiring C] [Algebra S B] [Algebra S C] [Algebra R B] [Algebra R C] [IsScalarTower R S B]
    [IsScalarTower R S C] [IsLocalization M B] [IsLocalization N C] [Module.Flat R B] :
    Module.Flat R C := by
  let := IsLocalization.localizationAlgebraOfSubmonoidLe B C M N h
  have := IsLocalization.localization_isScalarTower_of_submonoid_le B C M N h
  have := IsLocalization.isLocalization_of_submonoid_le B C M N h
  have : Module.Flat B C := IsLocalization.flat _ (N.map (algebraMap S B))
  have : IsScalarTower R B C := .to₁₃₄ _ S _ _
  exact .trans R B C

/-- Let `q ≤ m` be primes of an `R`-algebra `S`. If `S_m` is flat over `R`, then its localization
`S_q` is flat over `R`. -/
theorem localization_atPrime_of_le {q m : Ideal S} [q.IsPrime] [m.IsPrime] (h : q ≤ m)
    [Module.Flat R (Localization.AtPrime m)] : Module.Flat R (Localization.AtPrime q) :=
  have hle : m.primeCompl ≤ q.primeCompl := fun _ hx hq ↦ hx (h hq)
  of_isLocalization_of_le hle (Localization.AtPrime m) (Localization.AtPrime q)

/-- Let `q` be a prime of the base change `R' ⊗[R] S`, and `q₀` its preimage in `S`. If `S_{q₀}` is
flat over `R`, then the local ring of `R' ⊗[R] S` at `q` is flat over `R'`, as a localization of
`R' ⊗[R] S_{q₀}`. -/
theorem localization_atPrime_tensorProduct {R' : Type*} [CommSemiring R'] [Algebra R R']
    (q : Ideal (R' ⊗[R] S)) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime
      (q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom))] :
    Module.Flat R' (Localization.AtPrime q) := by
  let q₀ := q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom
  let L := Localization.AtPrime q₀
  let M := q₀.primeCompl.map (Algebra.TensorProduct.includeRight (R := R) (A := R'))
  have : Module.Flat R' (Localization M) := .of_linearEquiv
    (IsLocalization.tensorProductEquivOfMapIncludeRight R R' q₀.primeCompl L
      (Localization M)).symm.toLinearEquiv
  have hle : M ≤ q.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact of_isLocalization_of_le hle (Localization M) (Localization.AtPrime q)

/-- **Flatness of a local ring descends along a flat map out of it.** Let `T` be a local ring over
an `R`-algebra `S`, flat over both `R` and `S`, whose maximal ideal lies over the prime `q` of `S`.
Then `S_q` is flat over `R`, because the local homomorphism `S_q → T` is faithfully flat. -/
theorem of_isLocalization_atPrime_of_flat (R S T : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [IsLocalRing T] [Flat R T]
    [Flat S T] (q : Ideal S) [q.IsPrime] [(IsLocalRing.maximalIdeal T).LiesOver q] (K : Type*)
    [CommRing K] [Algebra S K] [Algebra R K] [IsScalarTower R S K] [IsLocalization.AtPrime K q] :
    Flat R K := by
  have : IsLocalRing K := IsLocalization.AtPrime.isLocalRing K q
  have hu (s : q.primeCompl) : IsUnit (algebraMap S T s) := by
    by_contra h
    exact s.property ((Ideal.mem_of_liesOver (IsLocalRing.maximalIdeal T) q _).2 h)
  let : Algebra K T := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower S K T := .of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  have : IsScalarTower R K T := .to₁₃₄ R S K T
  have : Flat K T := (Module.flat_iff_of_isLocalization K q.primeCompl T).2 ‹_›
  have : IsLocalHom (algebraMap K T) :=
    IsLocalization.AtPrime.isLocalHom_lift q hu (Ideal.over_def (IsLocalRing.maximalIdeal T) q).le
  have : Module.FaithfullyFlat K T := .of_flat_of_isLocalHom
  exact .of_faithfullyFlat_of_flat R K T

end Module.Flat

namespace IsLocalizedModule

/-- A localization of a flat module is flat over the same ring. -/
theorem flat {S M M' : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M] [AddCommMonoid M']
    [Module S M'] [Module.Flat S M] (T : Submonoid S) (f : M →ₗ[S] M') [IsLocalizedModule T f] :
    Module.Flat S M' :=
  have : Module.Flat S (LocalizedModule T M) := .trans S (Localization T) _
  .of_linearEquiv (IsLocalizedModule.iso T f).symm

end IsLocalizedModule

/-- Let `S` be the localization of `R` at a submonoid `M`. A flat `R`-algebra `T` in which the
elements of `M` are invertible is a flat `S`-algebra, compatibly with the `R`-algebra structures. -/
theorem IsLocalization.exists_algebra_isScalarTower_flat {R : Type*} [CommSemiring R]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] {T : Type*}
    [CommSemiring T] [Algebra R T] [Module.Flat R T] (hM : ∀ m : M, IsUnit (algebraMap R T m)) :
    ∃ _ : Algebra S T, IsScalarTower R S T ∧ Module.Flat S T := by
  let : Algebra S T := (IsLocalization.lift hM).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' (IsLocalization.lift_comp hM).symm
  exact ⟨_, ‹_›, (Module.flat_iff_of_isLocalization S M T).mpr ‹_›⟩

open scoped TensorProduct in
/-- Let `T` be a submonoid of `A`. If the localization `M'` of the `A`-module `M` at `T` is flat
over the localization `A'` of `A` at `T`, then the base change of `M` to any `A`-algebra `B` in
which the elements of `T` are invertible is flat over `B`. -/
theorem Module.Flat.baseChange_of_isUnit_algebraMap {A : Type*} [CommSemiring A] (T : Submonoid A)
    (A' : Type*) [CommSemiring A'] [Algebra A A'] [IsLocalization T A']
    {M M' : Type*} [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module A' M']
    [IsScalarTower A A' M'] (f : M →ₗ[A] M') [IsLocalizedModule T f] [Module.Flat A' M']
    (B : Type*) [CommSemiring B] [Algebra A B] (hT : ∀ t : T, IsUnit (algebraMap A B t)) :
    Module.Flat B (B ⊗[A] M) := by
  let : Algebra A' B := (IsLocalization.lift hT).toAlgebra
  have : IsScalarTower A A' B := .of_algebraMap_eq' (IsLocalization.lift_comp hT).symm
  have : Module.Flat A' (A' ⊗[A] M) :=
    .of_linearEquiv (IsLocalizedModule.isBaseChange T A' f).equiv
  exact .of_linearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange A A' B B M).symm
