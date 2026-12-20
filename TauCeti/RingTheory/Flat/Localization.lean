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
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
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

## Main results

* `Algebra.flat_localizedModule_quotient_span_singleton_iff`: the two presentations of a
  localized principal quotient have equivalent flatness.
* `Localization.flat_localRingHom_iff`: the local homomorphism `R_p → S_q` is flat iff `S_q` is
  flat over `R`.
* `Ideal.comap_map_localization_atPrime_of_flat`: for `S` flat over `R`, an ideal `I` of `R` and a
  prime `q` of `S` over `p`, an element of `R` lies in `I S_q` iff it lies in `I R_p`.
* `Module.Flat.baseChange_localizedModule_of_flat_comap`: flatness at the contracted prime
  implies flatness of the localized base change.
* `Module.Flat.localization_atPrime_of_le`: if `S_m` is flat over `R`, then `S_q` is flat over `R`
  for each prime `q ≤ m`.
* `Module.Flat.localization_atPrime_tensorProduct`: for a prime `q` of `R' ⊗[R] S` over `q₀` in `S`
  with `S_{q₀}` flat over `R`, the local ring at `q` is flat over `R'`.
* `Module.Flat.of_algEquiv_of_localization_atPrime`: an algebra is flat if it is isomorphic to an
  algebra whose local rings at the maximal ideals are flat.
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

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Let `q ≤ m` be primes of an `R`-algebra `S`. If `S_m` is flat over `R`, then its localization
`S_q` is flat over `R`. -/
theorem localization_atPrime_of_le {q m : Ideal S} [q.IsPrime] [m.IsPrime] (h : q ≤ m)
    [Module.Flat R (Localization.AtPrime m)] : Module.Flat R (Localization.AtPrime q) := by
  have hle : m.primeCompl ≤ q.primeCompl := fun _ hx hq ↦ hx (h hq)
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime m)
    (Localization.AtPrime q) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime m)
    (Localization.AtPrime q) _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.AtPrime m)
    (Localization.AtPrime q) _ _ hle
  have : Module.Flat (Localization.AtPrime m) (Localization.AtPrime q) := IsLocalization.flat _
    (q.primeCompl.map (algebraMap S (Localization.AtPrime m)))
  have : IsScalarTower R (Localization.AtPrime m) (Localization.AtPrime q) := .to₁₃₄ _ S _ _
  exact .trans R (Localization.AtPrime m) _

/-- Let `q` be a prime of the base change `R' ⊗[R] S`, and `q₀` its preimage in `S`. If `S_{q₀}` is
flat over `R`, then the local ring of `R' ⊗[R] S` at `q` is flat over `R'`, as a localization of
`R' ⊗[R] S_{q₀}`. -/
theorem localization_atPrime_tensorProduct {R' : Type*} [CommRing R'] [Algebra R R']
    (q : Ideal (R' ⊗[R] S)) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime
      (q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom))] :
    Module.Flat R' (Localization.AtPrime q) := by
  let q₀ := q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom
  let L := Localization.AtPrime q₀
  let f : R' ⊗[R] S →ₐ[R'] R' ⊗[R] L :=
    Algebra.TensorProduct.map (.id R' R') (IsScalarTower.toAlgHom R S L)
  let : Algebra (R' ⊗[R] S) (R' ⊗[R] L) := f.toRingHom.toAlgebra
  have : IsScalarTower R' (R' ⊗[R] S) (R' ⊗[R] L) := .of_algebraMap_eq' f.comp_algebraMap.symm
  have hloc : IsLocalization (q₀.primeCompl.map
      (Algebra.TensorProduct.includeRight (R := R) (A := R'))) (R' ⊗[R] L) :=
    IsLocalization.tensorProduct_tensorProduct_right R R' q₀.primeCompl L <| by
      ext x
      simp [RingHom.algebraMap_toAlgebra, f]
  have hle : q₀.primeCompl.map (Algebra.TensorProduct.includeRight (R := R) (A := R')) ≤
      q.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let := IsLocalization.localizationAlgebraOfSubmonoidLe (R' ⊗[R] L)
    (Localization.AtPrime q) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (R' ⊗[R] L)
    (Localization.AtPrime q) _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le (R' ⊗[R] L)
    (Localization.AtPrime q) _ _ hle
  have : Module.Flat (R' ⊗[R] L) (Localization.AtPrime q) := IsLocalization.flat _
    (q.primeCompl.map (algebraMap (R' ⊗[R] S) (R' ⊗[R] L)))
  have : IsScalarTower R' (R' ⊗[R] L) (Localization.AtPrime q) := .to₁₃₄ _ (R' ⊗[R] S) _ _
  exact .trans R' (R' ⊗[R] L) _

/-- Let `e : S ≃ₐ[R] S'` be an isomorphism of `R`-algebras. If the local rings of `S` at its maximal
ideals are flat over `R`, then `S'` is flat over `R`. -/
theorem of_algEquiv_of_localization_atPrime {S' : Type*} [CommRing S'] [Algebra R S']
    (e : S ≃ₐ[R] S')
    (h : ∀ (m : Ideal S) [m.IsMaximal], Module.Flat R (Localization.AtPrime m)) :
    Module.Flat R S' :=
  have := Module.flat_of_isLocalized_maximal S S (fun m _ ↦ Localization.AtPrime m)
    (fun m _ ↦ Algebra.linearMap S (Localization.AtPrime m)) h
  .of_linearEquiv e.symm.toLinearEquiv

end Module.Flat
