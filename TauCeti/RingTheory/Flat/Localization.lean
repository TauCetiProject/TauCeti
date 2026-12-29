/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.LocalRing.Localization

/-!
# Flatness and localization

This file develops interactions between flatness and localization for modules, algebras, and ring
homomorphisms.

A localization of an `R`-flat `S`-module `M` at any submonoid `T` of `S` remains flat over `R`
(`IsLocalizedModule.flat`). More generally, if `T₁ ≤ T₂` are submonoids of `S` and the
localization of `M` at `T₁` is flat over `R`, then so is its localization at `T₂`
(`IsLocalizedModule.flat_of_le`), and in particular for algebra localizations
(`Module.Flat.of_isLocalization_of_le`, `Module.Flat.localization_atPrime_of_le`).

For a ring homomorphism `g : R →+* T` inverting a submonoid `M` of `R`, its lift from any
localization of `R` at `M` is flat iff `g` is flat (`IsLocalization.flat_lift_iff`). In
particular, for a homomorphism `f : R →+* S` and primes `q` of `S` and `p = q.comap f` of `R`,
the local homomorphism `R_p → S_q` is flat iff the composite `R → S_q` is flat
(`Localization.flat_localRingHom_iff`).

When `T` is a local `S`-algebra, flat over `S`, whose maximal ideal lies over a prime `q` of `S`,
`T` is a faithfully flat algebra over any localization `K` of `S` at `q`
(`IsLocalization.AtPrime.exists_algebra_isScalarTower_faithfullyFlat`). Consequently, flatness of
`T` over a base `R` descends to `K` (`Module.Flat.of_isLocalization_atPrime_of_flat`), and
extending an ideal of `R` to `T` and contracting back to `R` agrees with doing so through `R_p`
(`Ideal.comap_map_of_isLocalization_atPrime_of_flat`,
`Ideal.comap_map_localization_atPrime_of_flat`).

Localization commutes with taking the quotient by an ideal, so the two presentations of a
localized quotient have equivalent flatness (`Ideal.flat_localizedModule_quotient_iff`). Finally,
flatness of localizations is preserved under base change along tensor products
(`Module.Flat.of_isLocalization_tensorProduct`, `Module.Flat.localization_atPrime_tensorProduct`,
`Module.Flat.baseChange_localizedModule_of_flat_comap`).

## Main results

* `IsLocalizedModule.flat`: a localization of an `R`-flat `S`-module at any submonoid of `S` is
  flat over `R`.
* `IsLocalizedModule.flat_of_le`: for submonoids `T₁ ≤ T₂` of `S`, if the localization of `M` at
  `T₁` is flat over `R`, then its localization at `T₂` is flat over `R`.
* `Module.Flat.of_isLocalization_of_le`: for submonoids `M ≤ N` of `S`, if the localization at `M`
  is flat over `R`, then the localization at `N` is flat over `R`.
* `Module.Flat.localization_atPrime_of_le`: if `S_m` is flat over `R`, then `S_q` is flat over `R`
  for each prime `q ≤ m`.
* `IsLocalization.flat_lift_iff`: the lift of `g : R →+* T` to a localization of `R` is flat iff
  `g` is flat.
* `Localization.flat_localRingHom_iff`: the local homomorphism `R_p → S_q` induced by `f : R →+* S`
  is flat iff `(algebraMap S S_q).comp f` is flat.
* `IsLocalization.AtPrime.exists_algebra_isScalarTower_faithfullyFlat`: a local flat `S`-algebra
  whose maximal ideal lies over a prime `q` is faithfully flat over any localization of `S` at `q`.
* `Module.Flat.of_isLocalization_atPrime_of_flat`: if a local ring `T` is flat over `R` and over an
  `R`-algebra `S`, and lies over the prime `q` of `S`, then `S_q` is flat over `R`.
* `Ideal.comap_map_of_isLocalization_atPrime_of_flat`: for a local flat `R`-algebra `T` whose
  maximal ideal lies over `p`, extending an ideal of `R` to `T` and contracting agrees with doing
  so through a localization at `p`.
* `Ideal.comap_map_localization_atPrime_of_flat`: for an `R`-algebra `S` and prime `q` of `S` with
  `S_q` flat over `R`, extending an ideal `I` of `R` to `S_q` and contracting agrees with doing so
  through `R_{q ∩ R}`.
* `Ideal.flat_localizedModule_quotient_iff`: the two presentations of a localized quotient `B ⧸ I`
  have equivalent flatness over `R`.
* `Module.Flat.of_isLocalization_tensorProduct`, `Module.Flat.localization_atPrime_tensorProduct`:
  flatness of a localization of `S` over `R` passes to any larger localization of `R' ⊗[R] S` over
  `R'`.
* `Module.Flat.baseChange_localizedModule_of_flat_comap`: flatness of a module localized at the
  contracted submonoid ascends to the localization of its base change at the original submonoid.
-/

public section

namespace IsLocalizedModule

open TensorProduct

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module S M]

/-- A localization of an `R`-flat `S`-module at a submonoid of `S` is flat over `R`. -/
theorem flat [Module R M] [IsScalarTower R S M]
    {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
    [Module.Flat R M] (T : Submonoid S) (f : M →ₗ[S] M') [IsLocalizedModule T f] :
    Module.Flat R M' := by
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ N
  rw [← AlgebraTensorModule.coe_lTensor (A := S),
    ← IsLocalizedModule.map_lTensor (A := S) T N.subtype f]
  exact IsLocalizedModule.map_injective T _ _ _
    (Module.Flat.lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective)

/-- Let `T₁ ≤ T₂` be submonoids of an `R`-algebra `S`. If a localization `M₁` of an `S`-module `M`
at `T₁` is flat over `R`, then any localization `M₂` of `M` at `T₂` is flat over `R`. -/
theorem flat_of_le {T₁ T₂ : Submonoid S} (h : T₁ ≤ T₂)
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [AddCommMonoid M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    (f₁ : M →ₗ[S] M₁) (f₂ : M →ₗ[S] M₂) [IsLocalizedModule T₁ f₁] [IsLocalizedModule T₂ f₂]
    [Module.Flat R M₁] : Module.Flat R M₂ :=
  IsLocalizedModule.flat T₂ (IsLocalizedModule.liftOfLE T₁ T₂ h f₁ f₂)

end IsLocalizedModule

namespace IsLocalization

/-- The lift of a ring homomorphism `g : R →+* T` to a localization of `R` is flat iff `g` is
flat. -/
theorem flat_lift_iff {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    {M : Submonoid R} [IsLocalization M S] {g : R →+* T} (hg : ∀ y : M, IsUnit (g y)) :
    (IsLocalization.lift (S := S) hg).Flat ↔ g.Flat := by
  let _ := g.toAlgebra
  let _ := (IsLocalization.lift (S := S) hg).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq' (IsLocalization.lift_comp hg).symm
  have h₁ : (IsLocalization.lift (S := S) hg).Flat ↔ Module.Flat S T := RingHom.flat_algebraMap_iff
  have h₂ : g.Flat ↔ Module.Flat R T := RingHom.flat_algebraMap_iff
  exact h₁.trans ((Module.flat_iff_of_isLocalization S M T).trans h₂.symm)

namespace AtPrime

/-- A local flat `S`-algebra `T` whose maximal ideal lies over a prime `q` of `S` admits a
faithfully flat algebra structure over any localization `K` of `S` at `q`, compatible with `S`. -/
theorem exists_algebra_isScalarTower_faithfullyFlat {S T : Type*} [CommSemiring S] [CommRing T]
    [Algebra S T] [IsLocalRing T] [Module.Flat S T] (q : Ideal S) [q.IsPrime]
    [(IsLocalRing.maximalIdeal T).LiesOver q] (K : Type*) [CommRing K] [Algebra S K]
    [IsLocalization.AtPrime K q] :
    ∃ _ : Algebra K T, IsScalarTower S K T ∧ Module.FaithfullyFlat K T := by
  have : IsLocalRing K := isLocalRing K q
  have hu (s : q.primeCompl) : IsUnit (algebraMap S T s) :=
    IsLocalRing.notMem_maximalIdeal.1 fun h ↦
      s.property ((Ideal.mem_of_liesOver (IsLocalRing.maximalIdeal T) q _).2 h)
  let alg : Algebra K T := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower S K T := .of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  have : Module.Flat K T := (Module.flat_iff_of_isLocalization K q.primeCompl T).2 ‹_›
  have : IsLocalHom (algebraMap K T) :=
    isLocalHom_lift q hu (Ideal.over_def (IsLocalRing.maximalIdeal T) q).le
  exact ⟨alg, inferInstance, .of_flat_of_isLocalHom⟩

end AtPrime

end IsLocalization

namespace Localization

/-- The local homomorphism `R_p → S_q` induced by `f : R →+* S` at primes `q` over `p` is flat iff
the composite `R → S_q` is flat. -/
theorem flat_localRingHom_iff {R S : Type*} [CommRing R] [CommRing S] (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] (f : R →+* S) (h : p = q.comap f) :
    (localRingHom p q f h).Flat ↔ ((algebraMap S (Localization.AtPrime q)).comp f).Flat := by
  rw [localRingHom, IsLocalization.map]
  exact IsLocalization.flat_lift_iff _

end Localization

namespace Ideal

/-- For a local flat `R`-algebra `T` whose maximal ideal lies over a prime `p` of `R`, extending
an ideal `I` of `R` to `T` and contracting back to `R` gives the same ideal as doing so through any
localization of `R` at `p`. -/
theorem comap_map_of_isLocalization_atPrime_of_flat {R T : Type*} [CommSemiring R] [CommRing T]
    [Algebra R T] [IsLocalRing T] [Module.Flat R T] (I p : Ideal R) [p.IsPrime]
    [(IsLocalRing.maximalIdeal T).LiesOver p] (Rp : Type*) [CommRing Rp] [Algebra R Rp]
    [IsLocalization.AtPrime Rp p] :
    (I.map (algebraMap R T)).comap (algebraMap R T) =
      (I.map (algebraMap R Rp)).comap (algebraMap R Rp) := by
  obtain ⟨_, _, _⟩ := IsLocalization.AtPrime.exists_algebra_isScalarTower_faithfullyFlat
    (S := R) (T := T) p Rp
  rw [IsScalarTower.algebraMap_eq R Rp T, ← Ideal.map_map, ← Ideal.comap_comap,
    Ideal.comap_map_eq_self_of_faithfullyFlat]

/-- For an `R`-algebra `S` and a prime `q` of `S` with `S_q` flat over `R`, an ideal `I` of `R` has
the same saturation at `q` as at `q ∩ R`: an element of `R` lies in `I S_q` iff it lies in
`I R_{q ∩ R}`. -/
theorem comap_map_localization_atPrime_of_flat {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (I : Ideal R) (q : Ideal S) [q.IsPrime] [Module.Flat R (Localization.AtPrime q)] :
    (I.map (algebraMap R (Localization.AtPrime q))).comap
        (algebraMap R (Localization.AtPrime q)) =
      (I.map (algebraMap R (Localization.AtPrime (q.comap (algebraMap R S))))).comap
        (algebraMap R (Localization.AtPrime (q.comap (algebraMap R S)))) := by
  have : q.LiesOver (q.comap (algebraMap R S)) := ⟨rfl⟩
  have : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).LiesOver q :=
    IsLocalization.AtPrime.liesOver_maximalIdeal _ q _
  have : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).LiesOver (q.comap (algebraMap R S)) :=
    .trans _ q _
  exact comap_map_of_isLocalization_atPrime_of_flat I (q.comap (algebraMap R S))
    (Localization.AtPrime (q.comap (algebraMap R S)))

/-- The localized quotient `P⁻¹(B ⧸ I)` is flat over `R` if and only if the quotient `C ⧸ I C` of
a localization `C` of `B` at `P` is flat over `R`. -/
theorem flat_localizedModule_quotient_iff {R B : Type*} [CommSemiring R] [CommRing B]
    [Algebra R B] (I : Ideal B) (P : Submonoid B) (C : Type*) [CommRing C] [Algebra B C]
    [Algebra R C] [IsScalarTower R B C] [IsLocalization P C] :
    Module.Flat R (LocalizedModule P (B ⧸ I)) ↔
      Module.Flat R (C ⧸ I.map (algebraMap B C)) := by
  let ψ := I.toLocalizedQuotient' C P (Algebra.linearMap B C)
  have hloc : I.localized' C P (Algebra.linearMap B C) = I.map (algebraMap B C) :=
    Submodule.localized'_eq_span C P (Algebra.linearMap B C) I
  exact Module.Flat.equiv_iff (((IsLocalizedModule.iso P ψ).restrictScalars R).trans
    ((Submodule.quotEquivOfEq _ _ hloc).restrictScalars R))

end Ideal

namespace Module.Flat

open TensorProduct

section Localization

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- Let `M ≤ N` be submonoids of an `R`-algebra `S`. If a localization `B` of `S` at `M` is flat
over `R`, then any localization `C` of `S` at `N` is flat over `R`. -/
theorem of_isLocalization_of_le {M N : Submonoid S} (h : M ≤ N) (B C : Type*) [CommSemiring B]
    [CommSemiring C] [Algebra S B] [Algebra S C] [Algebra R B] [Algebra R C] [IsScalarTower R S B]
    [IsScalarTower R S C] [IsLocalization M B] [IsLocalization N C] [Module.Flat R B] :
    Module.Flat R C :=
  IsLocalizedModule.flat_of_le h (Algebra.linearMap S B) (Algebra.linearMap S C)

/-- Let `q ≤ m` be primes of an `R`-algebra `S`. If `S_m` is flat over `R`, then its localization
`S_q` is flat over `R`. -/
theorem localization_atPrime_of_le {q m : Ideal S} [q.IsPrime] [m.IsPrime] (h : q ≤ m)
    [Module.Flat R (Localization.AtPrime m)] : Module.Flat R (Localization.AtPrime q) :=
  have hle : m.primeCompl ≤ q.primeCompl := fun _ hx hq ↦ hx (h hq)
  of_isLocalization_of_le hle (Localization.AtPrime m) (Localization.AtPrime q)

/-- Let `M` be a submonoid of `S` and `N` a submonoid of `R' ⊗[R] S` containing the image of `M`
under `includeRight`. If a localization `L` of `S` at `M` is flat over `R`, then any localization
`L'` of `R' ⊗[R] S` at `N` is flat over `R'`. -/
theorem of_isLocalization_tensorProduct {R' : Type*} [CommSemiring R'] [Algebra R R']
    {M : Submonoid S} {N : Submonoid (R' ⊗[R] S)}
    (h : M ≤ N.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom)
    (L L' : Type*) [CommSemiring L] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
    [IsLocalization M L] [Module.Flat R L]
    [CommSemiring L'] [Algebra (R' ⊗[R] S) L'] [Algebra R' L'] [IsScalarTower R' (R' ⊗[R] S) L']
    [IsLocalization N L'] :
    Module.Flat R' L' := by
  let M' := M.map (Algebra.TensorProduct.includeRight (R := R) (A := R'))
  have : Module.Flat R' (Localization M') := .of_linearEquiv
    (IsLocalization.tensorProductEquivOfMapIncludeRight R R' M L
      (Localization M')).symm.toLinearEquiv
  have hle : M' ≤ N := by
    rintro _ ⟨x, hx, rfl⟩
    exact h hx
  exact of_isLocalization_of_le hle (Localization M') L'

/-- Let `q` be a prime of the base change `R' ⊗[R] S`, and `q₀` its preimage in `S`. If `S_{q₀}` is
flat over `R`, then the local ring of `R' ⊗[R] S` at `q` is flat over `R'`. -/
theorem localization_atPrime_tensorProduct {R' : Type*} [CommSemiring R'] [Algebra R R']
    (q : Ideal (R' ⊗[R] S)) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime
      (q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom))] :
    Module.Flat R' (Localization.AtPrime q) :=
  of_isLocalization_tensorProduct (M := (q.comap
    (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom).primeCompl)
    (N := q.primeCompl) le_rfl
    (Localization.AtPrime
      (q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom))
    (Localization.AtPrime q)

/-- **Flatness of a local ring descends along a flat map out of it.** Let `T` be a local ring over
an `R`-algebra `S`, flat over both `R` and `S`, whose maximal ideal lies over the prime `q` of `S`.
Then any localization `K` of `S` at `q` is flat over `R`. -/
theorem of_isLocalization_atPrime_of_flat (R S T : Type*) [CommSemiring R] [CommSemiring S]
    [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] [IsLocalRing T]
    [Flat R T] [Flat S T] (q : Ideal S) [q.IsPrime] [(IsLocalRing.maximalIdeal T).LiesOver q]
    (K : Type*) [CommRing K] [Algebra S K] [Algebra R K] [IsScalarTower R S K]
    [IsLocalization.AtPrime K q] :
    Flat R K := by
  obtain ⟨_, _, _⟩ := IsLocalization.AtPrime.exists_algebra_isScalarTower_faithfullyFlat
    (S := S) (T := T) q K
  have : IsScalarTower R K T := .to₁₃₄ R S K T
  exact .of_faithfullyFlat_of_flat R K T

end Localization

section BaseChangeLocalizedModule

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Flatness of a module localized at the contracted submonoid ascends to the localization of its
base change at the original submonoid. -/
theorem baseChange_localizedModule_of_flat_comap {R A B S M : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [CommSemiring S]
    [Algebra R A] [Algebra R B] [Algebra R S] [AddCommMonoid M] [Module S M]
    (f : A →ₐ[R] B) (U : Submonoid (B ⊗[R] S))
    (h : Flat A (LocalizedModule
      (U.comap (Algebra.TensorProduct.map f (AlgHom.id R S)).toRingHom)
      ((A ⊗[R] S) ⊗[S] M))) :
    Flat B (LocalizedModule U ((B ⊗[R] S) ⊗[S] M)) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id R S)
  let V := U.comap g.toRingHom
  let P₀ := (A ⊗[R] S) ⊗[S] M
  let P := (B ⊗[R] S) ⊗[S] M
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  let : Algebra (A ⊗[R] S) (B ⊗[R] S) := g.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[R] S) (B ⊗[R] S) := .of_algebraMap_eq fun a ↦ by
    simp [g, RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have : IsScalarTower S (A ⊗[R] S) (B ⊗[R] S) := .of_algebraMap_eq fun s ↦ by
    simp [g, RingHom.algebraMap_toAlgebra]
  have : Algebra.IsPushout A B (A ⊗[R] S) (B ⊗[R] S) :=
    Algebra.IsPushout.tensorProduct_tensorProduct R S A B
      (by ext s; simp [g, RingHom.algebraMap_toAlgebra])
  have : Algebra.IsPushout A (A ⊗[R] S) B (B ⊗[R] S) := .symm inferInstance
  -- Identify `(B ⊗[R] S) ⊗[A ⊗[R] S] LocalizedModule V P₀` with `B ⊗[A] LocalizedModule V P₀`
  -- as `B`-modules, transferring `B`-flatness.
  let eAux : (B ⊗[R] S) ⊗[A ⊗[R] S] LocalizedModule V P₀ ≃ₗ[A] B ⊗[A] LocalizedModule V P₀ :=
    (AlgebraTensorModule.congr
      (Algebra.IsPushout.equiv A (A ⊗[R] S) B (B ⊗[R] S)).toLinearEquiv.symm
      (LinearEquiv.refl _ _)).restrictScalars A ≪≫ₗ
      (TensorProduct.comm _ _ _).restrictScalars A ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange A (A ⊗[R] S) (A ⊗[R] S) _ _).restrictScalars A ≪≫ₗ
      TensorProduct.comm _ _ _
  let eB : B ⊗[A] LocalizedModule V P₀ ≃ₗ[B] (B ⊗[R] S) ⊗[A ⊗[R] S] LocalizedModule V P₀ :=
    AddEquiv.toLinearEquiv eAux.symm fun b x ↦ by
      induction x with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul b' z =>
        simp [eAux, Algebra.IsPushout.equiv_tmul, Algebra.smul_def, TensorProduct.smul_tmul']
  have : Flat B ((B ⊗[R] S) ⊗[A ⊗[R] S] LocalizedModule V P₀) := .of_linearEquiv eB.symm
  let eP : P ≃ₗ[B ⊗[R] S] (B ⊗[R] S) ⊗[A ⊗[R] S] P₀ :=
    (AlgebraTensorModule.cancelBaseChange S (A ⊗[R] S) (B ⊗[R] S) (B ⊗[R] S) M).symm
  let φ₁ : P →ₗ[B ⊗[R] S] (B ⊗[R] S) ⊗[A ⊗[R] S] LocalizedModule V P₀ :=
    ((LocalizedModule.mkLinearMap V P₀).baseChange (B ⊗[R] S)).comp eP.toLinearMap
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid (B ⊗[R] S) V) φ₁ :=
    (IsLocalizedModule.comp_iff_of_bijective_right _ _ eP.bijective).2 inferInstance
  have hle : Algebra.algebraMapSubmonoid (B ⊗[R] S) V ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  exact IsLocalizedModule.flat_of_le hle φ₁ (LocalizedModule.mkLinearMap U P)

end BaseChangeLocalizedModule

end Module.Flat
