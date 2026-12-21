/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.GroupWithZero.Indicator
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.SurjectiveOnStalks
import TauCeti.RingTheory.Ideal.Quotient.Semilocal
import TauCeti.RingTheory.Length

/-!
# The length of a quotient as a sum of local lengths

Let `A` be a local ring, `B` an integral `A`-algebra and `J` an ideal of `B` with Artinian quotient
`B ⧸ J`. The `A`-length of `B ⧸ J` is a sum of local contributions, one for each maximal ideal `m`
of `B` containing `J`:

`length_A (B ⧸ J) = Σ_m length_{B_m} (B_m ⧸ J B_m) · length_A κ(B_m)`.

The factor `length_A κ(B_m)` is the residue degree `[κ(m) : κ(A)]` read as a length, and the
first factor is the local multiplicity of `J` at `m`; over a Dedekind domain it is the exponent of
`m` in the factorization of `J`. When `A = R_p` and `B = S_p` are the localizations of a finite
extension `R → S` at a prime `p` of `R`, this is the formula
`length_{R_p} (S_p ⧸ J_p) = Σ_{q ∣ p} [κ(q) : κ(p)] length_{S_q} (S_q ⧸ J_q)`
through which ideal norms and determinants of lattices are compared with the factorization of `J`.

The proof decomposes the Artinian ring `C = B ⧸ J` as the product of its localizations `C_q`
(`MaximalSpectrum.toPiLocalizationEquiv`), computes the `A`-length of each local factor by
`IsLocalRing.length_restrictScalars`, and identifies `C_q` with `B_m ⧸ J B_m` for the maximal
ideal `m` of `B` under `q`.

If `S` is a localization of `R`, the length over `S_q` of the scalar extension of `M`
localized at `q` equals the length of `M_p` over `R_p`, where `p` is the contraction of `q`.
The comparison uses Mathlib's `isLocalizedModule_iff_isBaseChange` and `IsLocalizedModule.iso`.

## Main results

* `IsLocalizedModule.length_eq_length_localizedModule`: the length of a localization of a module
  over the localized ring does not depend on the model of the localization.
* `Ideal.length_localizedModule_self`: for a prime `𝔭`, the localization of the module `A` at `𝔭`
  has the length of the ring `A_𝔭` over itself.
* `Submonoid.length_localizedModule_under`: local lengths are unchanged
  after localizing the base ring and module.
* `Module.length_le_of_isLocalizedModule`: localizing a module does not increase its length.
* `Ideal.length_quotient_eq_finsum`: `length_A (B ⧸ J)` is the sum over the maximal ideals `q` of
  `C = B ⧸ J` of `length_{C_q} C_q · length_A κ(C_q)`.
* `Ideal.length_localization_quotient`: `(B ⧸ J)_q` has the same length over itself as
  `B_m ⧸ J B_m` over `B_m`, where `m` is the prime of `B` under `q`.
* `Ideal.length_quotient_eq_finsum_length_localization`: `length_A (B ⧸ J)` is the sum over the
  maximal ideals `m` of `B` of `length_{B_m} (B_m ⧸ J B_m) · length_A κ(B_m)`.

## References

* W. Fulton, *Intersection Theory*, Appendix A.3.
-/

public section

/-- Localizing a module at a submonoid of units preserves its length, measured over the
localized ring. In particular this applies at the closed point of a local ring. -/
theorem Module.length_localizedModule_of_le_isUnit {R : Type*} [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] {S : Submonoid R} (hS : S ≤ IsUnit.submonoid R) :
    length (Localization S) (LocalizedModule S M) = length R M := by
  have : IsLocalization S R := IsLocalization.of_le_isUnit hS
  have := isLocalizedModule_id S M R
  let e := IsLocalization.atUnits R S (S := Localization S) hS
  have hsurj : Function.Surjective (algebraMap R (Localization S)) := fun x ↦
    ⟨e.symm x, by simpa using (e.commutes (e.symm x)).symm⟩
  rw [← length_eq_of_surjective hsurj]
  exact (IsLocalizedModule.iso S (LinearMap.id : M →ₗ[R] M)).length_eq

/-- **Localization does not increase length.** If `N` is a localization at `p` of an `R`-module
`M`, then the length of `N` over the localized ring `S` is at most the length of `M` over `R`. -/
theorem Module.length_le_of_isLocalizedModule {R : Type*} [CommRing R] (p : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization p S] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (f : M →ₗ[R] N) [IsLocalizedModule p f] : length S N ≤ length R M := by
  -- An `S`-submodule of `N` is the localization of its preimage in `M`, so strictly increasing
  -- chains of `S`-submodules of `N` pull back to strictly increasing chains in `M`.
  rw [← WithBot.coe_le_coe, coe_length, coe_length]
  exact Order.krullDim_le_of_strictMono _ (Submodule.localized'gi S p f).strictMono_u

/-- **Length does not depend on the model of a localization.** If `S` is a localization of `A` at
`T` and `f : M →ₗ[A] N` exhibits the `S`-module `N` as the localization of `M` at `T`, then the
length of `N` over `S` is the length of `LocalizedModule T M` over `Localization T`. For
instance, the stalk of a quasi-coherent sheaf at a point of an affine open has the length of the
localization of its sections at the corresponding prime. -/
theorem IsLocalizedModule.length_eq_length_localizedModule {A S M N : Type*} [CommRing A]
    [CommRing S] [Algebra A S] (T : Submonoid A) [IsLocalization T S] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] [Module S N] [IsScalarTower A S N]
    (f : M →ₗ[A] N) [IsLocalizedModule T f] :
    Module.length S N = Module.length (Localization T) (LocalizedModule T M) := by
  -- Let `Localization T` act on `N` through the isomorphism `Localization T ≃ S`.
  let e : Localization T ≃ₐ[A] S := IsLocalization.algEquiv T _ S
  let _ : Algebra (Localization T) S := e.toRingHom.toAlgebra
  let _ : Module (Localization T) N := Module.compHom N e.toRingHom
  have : IsScalarTower (Localization T) S N :=
    ⟨fun a s n ↦ by
      -- Both actions of `a : Localization T` are transported along `e`: on `S` through
      -- `e.toRingHom.toAlgebra`, so `a • s = e a * s`, and on `N` through `Module.compHom`, so
      -- `a • n = e a • n`. Both unfold definitionally; `change` exposes them for `mul_smul`.
      change (e a * s) • n = e a • s • n
      rw [mul_smul]⟩
  have : IsScalarTower A (Localization T) N :=
    ⟨fun a b n ↦ by
      -- The action of `Localization T` on `N` is `Module.compHom` along `e`, so both
      -- `(a • b) • n` and `b • n` unfold definitionally to actions of `e (a • b)` and `e b`;
      -- `change` exposes them so that `e` can be moved past `a` with `map_smul`.
      change e (a • b) • n = a • e b • n
      rw [map_smul, smul_assoc]⟩
  rw [← Module.length_eq_of_surjective (S := Localization T) (R := S) e.surjective]
  exact ((IsLocalizedModule.iso T f).extendScalarsOfIsLocalization T
    (Localization T)).length_eq.symm

/-- **The localized ring has the length of the localized module.** For a prime `𝔭` of `A`, the
localization at `𝔭` of the `A`-module `A` has the same length over `A_𝔭` as the ring `A_𝔭` over
itself. -/
@[simp]
theorem Ideal.length_localizedModule_self {A : Type*} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    Module.length (Localization.AtPrime 𝔭) (LocalizedModule.AtPrime 𝔭 A) =
      Module.length (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔭) :=
  (IsLocalizedModule.length_eq_length_localizedModule 𝔭.primeCompl
    (Algebra.linearMap A (Localization.AtPrime 𝔭))).symm

/-- Restricting scalars along a surjective algebra map preserves the length of the localization
of a module at a prime above its contraction. -/
theorem Module.length_localizedModule_under_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (q : Ideal S) [q.IsPrime] :
    length (Localization.AtPrime (q.under R)) (LocalizedModule.AtPrime (q.under R) M) =
      length (Localization.AtPrime q) (LocalizedModule.AtPrime q M) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let L := LocalizedModule.AtPrime q M
  let f := LocalizedModule.mkLinearMap q.primeCompl M
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  let _ : Module Rp L := Module.compHom L (algebraMap Rp Sq)
  have : IsScalarTower Rp Sq L := .of_compHom _ _ _
  have : IsScalarTower R Rp L := .to₁₂₄ R Rp Sq L
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid S p.primeCompl) f := by
    rw [Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective q p hs]
    infer_instance
  have := IsLocalizedModule.restrictScalars p.primeCompl f
  have hsurj : Function.Surjective (algebraMap Rp Sq) := by
    rw [Localization.AtPrime.algebraMap_eq p q]
    exact (RingHom.surjectiveOnStalks_of_surjective hs).localRingHom_surjective _ _ _
  rw [← length_eq_of_surjective (M := L) hsurj]
  exact ((IsLocalizedModule.iso p.primeCompl (f.restrictScalars R)).extendScalarsOfIsLocalization
    p.primeCompl Rp).length_eq

open TensorProduct in
/-- If `S` is a localization of `R` and `q` is a prime of `S`, the local length of
`S ⊗[R] M` at `q` is the local length of `M` at the contraction of `q`. -/
theorem Submonoid.length_localizedModule_under {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (U : Submonoid R) [IsLocalization U S] (M : Type*)
    [AddCommGroup M] [Module R M] (q : Ideal S) [q.IsPrime] :
    Module.length (Localization.AtPrime (q.under R)) (LocalizedModule.AtPrime (q.under R) M) =
      Module.length (Localization.AtPrime q) (LocalizedModule.AtPrime q (S ⊗[R] M)) := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let Lq := LocalizedModule.AtPrime q (S ⊗[R] M)
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalization.AtPrime Sq p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization U Sq q
  let f : M →ₗ[R] Lq :=
    (LocalizedModule.mkLinearMap q.primeCompl (S ⊗[R] M)).restrictScalars R ∘ₗ
      TensorProduct.mk R S M 1
  have hq : IsBaseChange Sq f := (TensorProduct.isBaseChange R M S).comp
    (LocalizedModule.isBaseChange q.primeCompl (S ⊗[R] M))
  have : IsLocalizedModule p.primeCompl f :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl Sq f).mpr hq
  let _ : Module Rp Lq := Module.compHom Lq (algebraMap Rp Sq)
  have : IsScalarTower Rp Sq Lq := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower R Rp Lq := .to₁₂₄ R Rp Sq Lq
  have hsurj : Function.Surjective (algebraMap Rp Sq) :=
    (IsLocalization.bijective p.primeCompl _ (IsScalarTower.algebraMap_eq R Rp Sq).symm).surjective
  rw [← Module.length_eq_of_surjective (M := Lq) hsurj]
  exact ((IsLocalizedModule.iso p.primeCompl f).extendScalarsOfIsLocalization
    p.primeCompl Rp).length_eq

namespace Ideal

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- For an ideal `J` of `B` and a prime `q` of `B ⧸ J`, with preimage `m` in `B`, the localization
`(B ⧸ J)_q` has the same length over itself as `B_m ⧸ J B_m` over `B_m`. -/
theorem length_localization_quotient (J : Ideal B) (q : Ideal (B ⧸ J)) [q.IsPrime] :
    Module.length (Localization.AtPrime q) (Localization.AtPrime q) =
      Module.length (Localization.AtPrime (q.comap (Quotient.mk J)))
        (Localization.AtPrime (q.comap (Quotient.mk J)) ⧸
          J.map (algebraMap B (Localization.AtPrime (q.comap (Quotient.mk J))))) := by
  -- The localization `ψ : B_m → (B ⧸ J)_q` of `B → B ⧸ J` is surjective with kernel `J B_m`.
  let ψ := Localization.localRingHom _ q (Quotient.mk J) rfl
  have hψ : Function.Surjective ψ :=
    RingHom.surjective_localRingHom_of_surjective _ Quotient.mk_surjective q
  have hker : RingHom.ker ψ = J.map (algebraMap B _) := by
    have hmap : ψ = IsLocalization.map (M := (q.comap (Quotient.mk J)).primeCompl)
        (T := q.primeCompl) (Localization.AtPrime q) (Quotient.mk J)
        (Localization.le_comap_primeCompl_iff.mpr le_rfl) := by
      apply Localization.localRingHom_unique
      exact IsLocalization.map_eq _
    rw [hmap, IsLocalization.ker_map (Localization.AtPrime q) (Quotient.mk J)
      (map_primeCompl_comap_of_surjective _ Quotient.mk_surjective q), mk_ker]
  let _ : Algebra (Localization.AtPrime (q.comap (Quotient.mk J))) (Localization.AtPrime q) :=
    ψ.toAlgebra
  let e : (Localization.AtPrime (q.comap (Quotient.mk J)) ⧸ RingHom.ker ψ)
      ≃ₐ[Localization.AtPrime (q.comap (Quotient.mk J))] Localization.AtPrime q :=
    AlgEquiv.ofCommutes (e := RingHom.quotientKerEquivOfSurjective hψ) (by
      simp [RingHom.algebraMap_toAlgebra])
  rw [← Module.length_eq_of_surjective (S := Localization.AtPrime (q.comap (Quotient.mk J))) hψ,
    ← e.toLinearEquiv.length_eq, (Submodule.quotEquivOfEq _ _ hker).length_eq]

variable [IsLocalRing A] [Algebra.IsIntegral A B]

/-- **The length of `B ⧸ J` is a sum of local lengths** (Fulton, *Intersection Theory*,
Appendix A.3). For an integral algebra `B` over a local ring `A` and an ideal `J` of `B` with
Artinian quotient `C = B ⧸ J`, `length_A C = Σ_q length_{C_q} C_q · length_A κ(C_q)`, summed over
the maximal ideals `q` of `C`. -/
theorem length_quotient_eq_finsum (J : Ideal B) [IsArtinianRing (B ⧸ J)] :
    Module.length A (B ⧸ J) =
      ∑ᶠ q : MaximalSpectrum (B ⧸ J),
        Module.length (Localization.AtPrime q.asIdeal) (Localization.AtPrime q.asIdeal) *
          Module.length A (IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal)) := by
  set C := B ⧸ J
  have := Fintype.ofFinite (MaximalSpectrum C)
  rw [((MaximalSpectrum.toPiLocalizationEquiv C).toLinearEquiv.restrictScalars A).length_eq,
    Module.length_pi_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  -- The maximal ideal of `C_q` lies over the maximal ideal of `A`, since `C` is integral over `A`.
  have : IsLocalHom (algebraMap A (Localization.AtPrime q.asIdeal)) := by
    refine ((IsLocalRing.local_hom_tfae _).out 1 5).2 ?_
    have hq : (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal)).comap
        (algebraMap C (Localization.AtPrime q.asIdeal)) = q.asIdeal :=
      Localization.AtPrime.under_maximalIdeal
    rw [IsScalarTower.algebraMap_eq A C (Localization.AtPrime q.asIdeal), ← comap_comap, hq]
    exact IsLocalRing.eq_maximalIdeal (IsMaximal.under A q.asIdeal)
  rw [IsLocalRing.length_restrictScalars A (Localization.AtPrime q.asIdeal)
    (Localization.AtPrime q.asIdeal), Module.length_eq_of_surjective
      (M := IsLocalRing.ResidueField (Localization.AtPrime q.asIdeal))
      (IsLocalRing.residue_surjective (R := A))]

/-- **The length of `B ⧸ J` as a sum of local multiplicities** (Fulton, *Intersection Theory*,
Appendix A.3). For an integral algebra `B` over a local ring `A` and an ideal `J` of `B` with
Artinian quotient,
`length_A (B ⧸ J) = Σ_m length_{B_m} (B_m ⧸ J B_m) · length_A κ(B_m)`, the sum over the maximal
ideals `m` of `B` (only those containing `J` contribute), with the residue degree `[κ(B_m) : κ(A)]`
read as the `A`-length of `κ(B_m)`. -/
theorem length_quotient_eq_finsum_length_localization (J : Ideal B) [IsArtinianRing (B ⧸ J)] :
    Module.length A (B ⧸ J) =
      ∑ᶠ m : MaximalSpectrum B,
        Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal ⧸
            J.map (algebraMap B (Localization.AtPrime m.asIdeal))) *
          Module.length A (IsLocalRing.ResidueField (Localization.AtPrime m.asIdeal)) := by
  set G : MaximalSpectrum B → ℕ∞ := fun m ↦
    Module.length (Localization.AtPrime m.asIdeal) (Localization.AtPrime m.asIdeal ⧸
        J.map (algebraMap B (Localization.AtPrime m.asIdeal))) *
      Module.length A (IsLocalRing.ResidueField (Localization.AtPrime m.asIdeal))
  -- The maximal ideals of `B ⧸ J` are those of `B` containing `J`.
  let c : MaximalSpectrum (B ⧸ J) → MaximalSpectrum B := fun q ↦
    ⟨q.asIdeal.comap (Quotient.mk J), comap_isMaximal_of_surjective _ Quotient.mk_surjective⟩
  have hc : Function.Injective c := fun q q' h ↦ MaximalSpectrum.ext
    (comap_injective_of_surjective _ Quotient.mk_surjective (congrArg MaximalSpectrum.asIdeal h))
  -- Away from the maximal ideals containing `J`, the ideal `J B_m` is the unit ideal.
  have hsupp : Function.support G ⊆ Set.range c := by
    intro m hm
    by_cases hJm : J ≤ m.asIdeal
    · obtain ⟨q, hq⟩ := TauCeti.exists_maximalSpectrum_comap_mk_eq hJm
      exact ⟨q, MaximalSpectrum.ext hq⟩
    · refine absurd ?_ hm
      have : Subsingleton (Localization.AtPrime m.asIdeal ⧸
          J.map (algebraMap B (Localization.AtPrime m.asIdeal))) :=
        Submodule.Quotient.subsingleton_iff.2 (IsLocalization.AtPrime.map_eq_top_of_not_le _ hJm)
      simp [G, Module.length_eq_zero]
  have hG : ∑ᶠ m, G m = ∑ᶠ q, G (c q) := by
    rw [← finsum_mem_range hc, finsum_mem_def, Set.indicator_eq_self.2 hsupp]
  rw [length_quotient_eq_finsum J, hG]
  refine finsum_congr fun q ↦ ?_
  rw [length_localization_quotient, length_residueField_localization_quotient]

end Ideal
