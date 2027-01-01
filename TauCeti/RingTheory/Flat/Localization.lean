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
import TauCeti.Algebra.TensorProduct.Module
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.RingHom.Flat

/-!
# Flatness and localization

This file develops interactions between flatness and localization for modules, algebras, and ring
homomorphisms.

Let `R` and `S` act on a module `M` by commuting actions. If `M` is flat over `R`, then so is its
localization at any submonoid `T` of `S`, provided that the localization map is `R`-linear
(`IsLocalizedModule.flat`). More generally, if `T₁ ≤ T₂` are submonoids of `S` and a localization
of `M` at `T₁` is flat over `R`, then so is any localization at `T₂` to which it maps `R`-linearly
(`IsLocalizedModule.flat_of_le`). Both apply to modules over an `R`-algebra `S`, and in particular
to localizations of `S` itself
(`Module.Flat.of_isLocalization_of_le`, `Module.Flat.localization_atPrime_of_le`).

For a ring homomorphism `f : R →+* S` and primes `q` of `S` and `p = q.comap f` of `R`, the local
homomorphism `R_p → S_q` is flat iff the composite `R → S_q` is flat
(`Localization.flat_localRingHom_iff`).

When `T` is a local `S`-algebra, flat over `S`, whose maximal ideal lies over a prime `q` of `S`,
`T` is a faithfully flat algebra over any localization `K` of `S` at `q`
(`IsLocalization.AtPrime.exists_algebra_isScalarTower_faithfullyFlat`). Consequently, if `T` is
also flat over a base `R`, then flatness descends to `K`
(`Module.Flat.of_isLocalization_atPrime_of_flat`). Likewise, when `T` is a local flat `R`-algebra
whose maximal ideal contracts to a prime `p` of `R`, extending an ideal of `R` to `T` and
contracting back to `R` agrees with doing so through any localization `R_p` of `R` at `p`
(`Ideal.comap_map_of_isLocalization_atPrime_of_flat`,
`Ideal.comap_map_localization_atPrime_of_flat`).

Localization commutes with taking the quotient by an ideal, so the two presentations of a
localized quotient have equivalent flatness (`Ideal.flat_localizedModule_quotient_iff`). Finally,
along any pushout `D` of `B` and `C` over `A`, flatness over `A` of a localization of a `C`-module
`P` at `V` transfers to flatness over `B` of any localization of `D ⊗[C] P` at a larger submonoid
`U` (`Module.Flat.of_isPushout_isLocalizedModule`), yielding the tensor-product algebra and
base-changed module cases (`Module.Flat.of_isLocalization_tensorProduct`,
`Module.Flat.localization_atPrime_tensorProduct`,
`Module.Flat.baseChange_localizedModule_of_le_comap`).

## Main results

* `IsLocalizedModule.flat`: an `R`-linear localization of an `R`-flat module at any submonoid of a
  commutative semiring `S` whose action commutes with that of `R` is flat over `R`.
* `IsLocalizedModule.flat_of_le`: for submonoids `T₁ ≤ T₂` of `S`, if a localization of `M` at
  `T₁` is flat over `R`, then so is any localization at `T₂` to which it maps `R`-linearly.
* `Module.Flat.of_isLocalization_of_le`: for submonoids `M ≤ N` of `S`, if a localization at `M`
  is flat over `R`, then any localization at `N` is flat over `R`.
* `Module.Flat.localization_atPrime_of_le`: if `S_m` is flat over `R`, then `S_q` is flat over `R`
  for each prime `q ≤ m`.
* `Localization.flat_localRingHom_iff`: the local homomorphism `R_p → S_q` induced by `f : R →+* S`
  is flat iff `(algebraMap S S_q).comp f` is flat.
* `IsLocalization.AtPrime.exists_algebra_isScalarTower_faithfullyFlat`: a local flat `S`-algebra
  whose maximal ideal lies over a prime `q` is faithfully flat over any localization of `S` at `q`.
* `Module.Flat.of_isLocalization_atPrime_of_flat`: if a local ring `T` is flat over `R` and over an
  `R`-algebra `S`, and lies over the prime `q` of `S`, then any localization of `S` at `q` is flat
  over `R`.
* `Ideal.comap_map_of_isLocalization_atPrime_of_flat`: for a local flat `R`-algebra `T` whose
  maximal ideal lies over `p`, extending an ideal of `R` to `T` and contracting agrees with doing
  so through a localization at `p`.
* `Ideal.comap_map_localization_atPrime_of_flat`: for an `R`-algebra `S` and prime `q` of `S` with
  `S_q` flat over `R`, extending an ideal `I` of `R` to `S_q` and contracting agrees with doing so
  through `R_{q ∩ R}`.
* `Ideal.flat_localizedModule_quotient_iff`: the two presentations of a localized quotient `B ⧸ I`
  have equivalent flatness over `R`.
* `Module.Flat.of_isPushout_isLocalizedModule`: along a pushout `D` of `B` and `C` over `A`,
  flatness over `A` of a localization of a `C`-module `P` at `V` transfers to flatness over `B` of
  any localization of `D ⊗[C] P` at `U` containing the image of `V`.
* `Module.Flat.of_isLocalization_tensorProduct`, `Module.Flat.localization_atPrime_tensorProduct`:
  flatness of a localization of `S` over `R` passes to any larger localization of `R' ⊗[R] S` over
  `R'`.
* `Module.Flat.baseChange_localizedModule_of_le_comap`: along `A → B`, flatness over `A` of a
  localization of `(A ⊗[R] S) ⊗[S] M` at `V` transfers to flatness over `B` of the localization of
  `(B ⊗[R] S) ⊗[S] M` at any submonoid containing the image of `V`.
* `Module.Flat.baseChange_of_isUnit_algebraMap`: if the localization of `M` at a submonoid is flat,
  the base change of `M` to every algebra in which the submonoid becomes invertible is flat.
* `IsLocalization.exists_algebra_isScalarTower_flat`: a flat `R`-algebra in which a submonoid `M`
  becomes invertible is a flat algebra over the localization of `R` at `M`.
-/

public section

namespace IsLocalizedModule

open TensorProduct

variable {R S M : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module S M]

/-- Let `M` be a module over `R` and `S` with commuting actions, flat over `R`. If an `S`-linear
localization map `f : M → M'` at a submonoid of `S` is also `R`-linear, then `M'` is flat over `R`.
In particular this applies if `S` is an `R`-algebra acting compatibly on `M` and `M'`. -/
theorem flat [Module R M] [SMulCommClass R S M]
    {M' : Type*} [AddCommMonoid M'] [Module R M'] [Module S M'] [SMulCommClass R S M']
    [Module.Flat R M] (T : Submonoid S) (f : M →ₗ[S] M') [IsLocalizedModule T f]
    (hf : ∀ (r : R) (m : M), f (r • m) = r • f m) :
    Module.Flat R M' := by
  -- `M` and `M'` are modules over the `R`-algebra `R ⊗[ℕ] S`, and `f` is linear over it.
  let : Module (R ⊗[ℕ] S) M := TensorProduct.Algebra.module
  let : Module (R ⊗[ℕ] S) M' := TensorProduct.Algebra.module
  let : Algebra S (R ⊗[ℕ] S) := Algebra.TensorProduct.rightAlgebra
  have : IsScalarTower R (R ⊗[ℕ] S) M :=
    .of_algebraMap_smul (R := R) (A := R ⊗[ℕ] S) fun r m ↦ by
      simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.Algebra.smul_def]
  have : IsScalarTower R (R ⊗[ℕ] S) M' :=
    .of_algebraMap_smul (R := R) (A := R ⊗[ℕ] S) fun r m ↦ by
      simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.Algebra.smul_def]
  have : IsScalarTower S (R ⊗[ℕ] S) M :=
    .of_algebraMap_smul (R := S) (A := R ⊗[ℕ] S) fun s m ↦ by
      simp [Algebra.TensorProduct.right_algebraMap_apply, TensorProduct.Algebra.smul_def]
  have : IsScalarTower S (R ⊗[ℕ] S) M' :=
    .of_algebraMap_smul (R := S) (A := R ⊗[ℕ] S) fun s m ↦ by
      simp [Algebra.TensorProduct.right_algebraMap_apply, TensorProduct.Algebra.smul_def]
  let g : M →ₗ[R ⊗[ℕ] S] M' :=
    TauCeti.Algebra.TensorProduct.linearMapOfFactors M f.toAddMonoidHom.toNatLinearMap
      (fun r m ↦ by simp [TensorProduct.Algebra.smul_def, hf])
      (fun s m ↦ by simp [TensorProduct.Algebra.smul_def])
  have hg : g.restrictScalars S = f := LinearMap.ext fun m ↦ by simp [g]
  have : IsLocalizedModule T (g.restrictScalars S) := by rwa [hg]
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid (R ⊗[ℕ] S) T) g := .of_restrictScalars T g
  rw [Module.Flat.iff_lTensor_injectiveₛ]
  intro P _ _ N
  rw [← AlgebraTensorModule.coe_lTensor (A := R ⊗[ℕ] S),
    ← IsLocalizedModule.map_lTensor (A := R ⊗[ℕ] S) (Algebra.algebraMapSubmonoid _ T) N.subtype g]
  refine IsLocalizedModule.map_injective _ _ _ _ ?_
  rw [AlgebraTensorModule.coe_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap N.subtype Subtype.val_injective

/-- Let `T₁ ≤ T₂` be submonoids of `S`, and let `M₁` and `M₂` be localizations of an `S`-module `M`
at `T₁` and `T₂`, with actions of `R` that commute with those of `S` and are respected by the
canonical map `M₁ → M₂`. If `M₁` is flat over `R`, then so is `M₂`. -/
theorem flat_of_le {T₁ T₂ : Submonoid S} (h : T₁ ≤ T₂)
    {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [Module S M₁] [SMulCommClass R S M₁]
    [AddCommMonoid M₂] [Module R M₂] [Module S M₂] [SMulCommClass R S M₂]
    (f₁ : M →ₗ[S] M₁) (f₂ : M →ₗ[S] M₂) [IsLocalizedModule T₁ f₁] [IsLocalizedModule T₂ f₂]
    [Module.Flat R M₁] (hR : ∀ (r : R) (x : M₁),
      IsLocalizedModule.liftOfLE T₁ T₂ h f₁ f₂ (r • x) =
        r • IsLocalizedModule.liftOfLE T₁ T₂ h f₁ f₂ x) :
    Module.Flat R M₂ :=
  IsLocalizedModule.flat T₂ (IsLocalizedModule.liftOfLE T₁ T₂ h f₁ f₂) hR

end IsLocalizedModule

namespace IsLocalization.AtPrime

/-- A local flat `S`-algebra `T` whose maximal ideal lies over a prime `q` of `S` admits a
faithfully flat algebra structure over any localization `K` of `S` at `q`, compatible with `S`. -/
theorem exists_algebra_isScalarTower_faithfullyFlat {S T : Type*} [CommSemiring S] [CommRing T]
    [Algebra S T] [IsLocalRing T] [Module.Flat S T] (q : Ideal S) [q.IsPrime]
    [(IsLocalRing.maximalIdeal T).LiesOver q] (K : Type*) [CommRing K] [Algebra S K]
    [IsLocalization.AtPrime K q] :
    ∃ _ : Algebra K T, IsScalarTower S K T ∧ Module.FaithfullyFlat K T := by
  have : IsLocalRing K := isLocalRing K q
  obtain ⟨alg, _, _⟩ := exists_algebra_isScalarTower_isLocalHom_of_liesOver (S := K) T q
  have : Module.Flat K T := (Module.flat_iff_of_isLocalization K q.primeCompl T).2 ‹_›
  exact ⟨alg, inferInstance, .of_flat_of_isLocalHom⟩

end IsLocalization.AtPrime

namespace Localization

/-- The local homomorphism `R_p → S_q` induced by `f : R →+* S` at primes `q` over `p` is flat iff
the composite `R → S_q` is flat. -/
@[simp]
theorem flat_localRingHom_iff {R S : Type*} [CommRing R] [CommRing S] (p : Ideal R) [p.IsPrime]
    (q : Ideal S) [q.IsPrime] (f : R →+* S) (h : p = q.comap f) :
    (localRingHom p q f h).Flat ↔ ((algebraMap S (Localization.AtPrime q)).comp f).Flat := by
  rw [localRingHom, ← RingHom.flat_comp_algebraMap_iff_of_isLocalization p.primeCompl,
    IsLocalization.map_comp]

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
      Module.Flat R (C ⧸ I.map (algebraMap B C)) :=
  let D := C ⧸ I.map (algebraMap B C)
  have : IsLocalizedModule P (IsScalarTower.toAlgHom B (B ⧸ I) D).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  Module.Flat.equiv_iff
    ((IsLocalizedModule.iso P (IsScalarTower.toAlgHom B (B ⧸ I) D).toLinearMap).restrictScalars R)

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
    (LinearMap.map_smul_of_tower _)

/-- Let `q ≤ m` be primes of an `R`-algebra `S`. If `S_m` is flat over `R`, then its localization
`S_q` is flat over `R`. -/
theorem localization_atPrime_of_le {q m : Ideal S} [q.IsPrime] [m.IsPrime] (h : q ≤ m)
    [Module.Flat R (Localization.AtPrime m)] : Module.Flat R (Localization.AtPrime q) :=
  have hle : m.primeCompl ≤ q.primeCompl := fun _ hx hq ↦ hx (h hq)
  of_isLocalization_of_le hle (Localization.AtPrime m) (Localization.AtPrime q)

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

section Pushout

/-- Let `D` be the pushout of `B` and `C` over `A`, `P` a `C`-module, and
`V ≤ U.comap (algebraMap C D)` submonoids of `C` and `D`. If a localization `P'` of `P` at `V` is
flat over `A`, then any localization `Q'` of `D ⊗[C] P` at `U` is flat over `B`. -/
theorem of_isPushout_isLocalizedModule {A B C D : Type*} [CommSemiring A] [CommSemiring B]
    [CommSemiring C] [CommSemiring D] [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
    [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D] [Algebra.IsPushout A B C D]
    {P P' Q' : Type*} [AddCommMonoid P] [Module C P]
    [AddCommMonoid P'] [Module A P'] [Module C P'] [IsScalarTower A C P']
    [AddCommMonoid Q'] [Module B Q'] [Module D Q'] [IsScalarTower B D Q']
    {V : Submonoid C} {U : Submonoid D} (h : V ≤ U.comap (algebraMap C D))
    (f : P →ₗ[C] P') [IsLocalizedModule V f] [Flat A P']
    (g : D ⊗[C] P →ₗ[D] Q') [IsLocalizedModule U g] :
    Flat B Q' := by
  have : Flat B (D ⊗[C] P') := .of_linearEquiv (Algebra.IsPushout.cancelBaseChangeₛ A B C D P')
  have hle : Algebra.algebraMapSubmonoid D V ≤ U := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_le_iff_le_comap]
    exact h
  exact IsLocalizedModule.flat_of_le hle (f.baseChange D) g (LinearMap.map_smul_of_tower _)

/-- Let `M` be a submonoid of `S` and `N` a submonoid of `R' ⊗[R] S` containing the image of `M`
under `includeRight`. If a localization `L` of `S` at `M` is flat over `R`, then any localization
`L'` of `R' ⊗[R] S` at `N` is flat over `R'`. -/
theorem of_isLocalization_tensorProduct {R S R' : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [CommSemiring R'] [Algebra R R']
    {M : Submonoid S} {N : Submonoid (R' ⊗[R] S)}
    (h : M ≤ N.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom)
    (L L' : Type*) [CommSemiring L] [Algebra S L] [Algebra R L] [IsScalarTower R S L]
    [IsLocalization M L] [Module.Flat R L]
    [CommSemiring L'] [Algebra (R' ⊗[R] S) L'] [Algebra R' L'] [IsScalarTower R' (R' ⊗[R] S) L']
    [IsLocalization N L'] :
    Module.Flat R' L' := by
  let : Algebra S (R' ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  exact of_isPushout_isLocalizedModule (A := R) (B := R') (C := S) (D := R' ⊗[R] S)
    (V := M) (U := N)
    (by rwa [Algebra.TensorProduct.algebraMap_eq_includeRight, ← AlgHom.toRingHom_eq_coe])
    (Algebra.linearMap S L) ((Algebra.linearMap (R' ⊗[R] S) L').comp
      (AlgebraTensorModule.rid S (R' ⊗[R] S) (R' ⊗[R] S)).toLinearMap)

/-- Let `q` be a prime of the base change `R' ⊗[R] S`, and `q₀` its preimage in `S`. If `S_{q₀}` is
flat over `R`, then the local ring of `R' ⊗[R] S` at `q` is flat over `R'`. -/
theorem localization_atPrime_tensorProduct {R S R' : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [CommSemiring R'] [Algebra R R']
    (q : Ideal (R' ⊗[R] S)) [q.IsPrime]
    [Module.Flat R (Localization.AtPrime
      (q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom))] :
    Module.Flat R' (Localization.AtPrime q) :=
  of_isLocalization_tensorProduct (M := (q.comap
    (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom).primeCompl)
    (N := q.primeCompl) (Localization.le_comap_primeCompl_iff.mpr le_rfl)
    (Localization.AtPrime
      (q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom))
    (Localization.AtPrime q)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Let `f : A →ₐ[R] B`, and let `V` and `U` be submonoids of `A ⊗[R] S` and `B ⊗[R] S` such that
`f ⊗ S` maps `V` into `U`. If the localization of `(A ⊗[R] S) ⊗[S] M` at `V` is flat over `A`, then
the localization of `(B ⊗[R] S) ⊗[S] M` at `U` is flat over `B`. -/
theorem baseChange_localizedModule_of_le_comap {R A B S M : Type*}
    [CommSemiring R] [CommSemiring A] [CommSemiring B] [CommSemiring S]
    [Algebra R A] [Algebra R B] [Algebra R S] [AddCommMonoid M] [Module S M]
    (f : A →ₐ[R] B) {V : Submonoid (A ⊗[R] S)} {U : Submonoid (B ⊗[R] S)}
    (hVU : V ≤ U.comap (Algebra.TensorProduct.map f (AlgHom.id R S)).toRingHom)
    [Flat A (LocalizedModule V ((A ⊗[R] S) ⊗[S] M))] :
    Flat B (LocalizedModule U ((B ⊗[R] S) ⊗[S] M)) := by
  let g := Algebra.TensorProduct.map f (AlgHom.id R S)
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
  let eP : (B ⊗[R] S) ⊗[A ⊗[R] S] P₀ ≃ₗ[B ⊗[R] S] P :=
    AlgebraTensorModule.cancelBaseChange S (A ⊗[R] S) (B ⊗[R] S) (B ⊗[R] S) M
  exact of_isPushout_isLocalizedModule (A := A) (B := B) (C := A ⊗[R] S) (D := B ⊗[R] S)
    (V := V) (U := U) (by rwa [RingHom.algebraMap_toAlgebra])
    (LocalizedModule.mkLinearMap V P₀) ((LocalizedModule.mkLinearMap U P).comp eP.toLinearMap)

end Pushout

end Module.Flat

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
