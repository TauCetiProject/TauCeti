/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.ZariskisMainTheorem
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.KrullDimension.Basic

/-!
# Heights of primes along quasi-finite algebras

Along a quasi-finite `R`-algebra `S`, comparable primes of `S` lying over the same prime of `R` are
equal (`Algebra.QuasiFinite.eq_of_le_of_under_eq`), so contraction `Spec S → Spec R` is strictly
monotone and the height of an ideal `P` of `S` is at most the height of `P ∩ R`. Applied to the
local ring `S_q`, this bounds the height of a prime `q` at which `S` is quasi-finite by the height
of the prime below it. No Noetherian hypothesis is needed. Going down gives the reverse inequality
(`Ideal.height_under_le_height_of_hasGoingDown`), so along a quasi-finite algebra with going down,
for instance an étale algebra, heights are preserved.

Let `S` be a finite type `R`-algebra which is a domain containing `R`. At a prime `q` of `S` at
which `S` is quasi-finite over `R`, lying over a prime `p` of `R` with `R_p` integrally closed,
the heights of `q` and `p` agree, with no going down hypothesis on `S`. Geometrically: a
quasi-finite dominant morphism of integral schemes onto a scheme which is normal at the image
point preserves the dimension of the local rings. This is the dimension equality behind the purity
of the branch locus, where the local ring of the target is regular, hence normal.

For this equality, Zariski's main theorem
(`Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective`, Stacks 00Q9) gives a
module-finite subalgebra `S'` of `S` and `r ∈ S' ∖ q` with `S'[1/r] = S[1/r]`, so `q` has the same
height as `q ∩ S'`. The finite extension `R ⊆ S'` preserves heights over a normal `R_p`
(`Ideal.height_eq_height_of_isIntegral_of_isIntegrallyClosed`, through going down, Stacks 00H8).
No Noetherian hypothesis is needed.

## Main results

* `TauCeti.primeSpectrumComap_strictMono_of_quasiFinite`: contraction of primes along a
  quasi-finite algebra is strictly monotone.
* `Algebra.QuasiFinite.injective_algebraMap_of_ringKrullDim_le`: a domain of finite dimension
  injects into every quasi-finite algebra of at least the same dimension.
* `Ideal.height_le_height_under_of_quasiFinite`: along a quasi-finite algebra, the height of an
  ideal `P` is at most the height of `P ∩ R`.
* `Ideal.height_eq_height_under_of_quasiFinite`: along a quasi-finite algebra satisfying going
  down, for instance an étale algebra, the height of an ideal `P` equals the height of `P ∩ R`.
* `Ideal.height_le_height_of_quasiFiniteAt`: a prime `q` at which the algebra is quasi-finite has
  height at most that of the prime below it.
* `Ideal.ringKrullDim_localization_atPrime_eq_height_under`: if the localization `S_P` at a prime
  `P` is quasi-finite over `R` and satisfies going down, it has Krull dimension the height of the
  prime below `P`.
* `Ideal.height_eq_height_of_quasiFiniteAt`: equality, for a domain containing `R` and a normal
  local ring `R_p`, without going down.

## References

* [Stacks Project, Tag 00Q9](https://stacks.math.columbia.edu/tag/00Q9), Zariski's main theorem.
* [Stacks Project, Tag 00H8](https://stacks.math.columbia.edu/tag/00H8), going down for integral
  extensions of a normal domain.
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON), heights along an algebra
  with going down and its fibres.
-/

public section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace TauCeti

/-- Contraction of primes along a quasi-finite algebra is strictly monotone: comparable primes
lying over the same prime are equal. -/
theorem primeSpectrumComap_strictMono_of_quasiFinite [Algebra.QuasiFinite R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := fun P Q h ↦ by
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at h
  exact lt_of_le_of_ne (Ideal.comap_mono h.le) fun heq ↦
    h.ne (Algebra.QuasiFinite.eq_of_le_of_under_eq _ _ h.le heq)

end TauCeti

/-- Let `R` be a domain of finite Krull dimension and `S` a quasi-finite `R`-algebra of at least the
same dimension. Then `R → S` is injective: `S` is quasi-finite over the image of `R`, which
therefore has at least the dimension of `R`. -/
theorem Algebra.QuasiFinite.injective_algebraMap_of_ringKrullDim_le [IsDomain R]
    [FiniteRingKrullDim R] [Algebra.QuasiFinite R S] (h : ringKrullDim R ≤ ringKrullDim S) :
    Function.Injective (algebraMap R S) := by
  let f := algebraMap R S
  algebraize [f.rangeRestrict]
  have : IsScalarTower R f.range S := .of_algebraMap_eq fun x ↦ (f.coe_rangeRestrict x).symm
  have : Algebra.QuasiFinite f.range S := .of_restrictScalars R f.range S
  have hS : ringKrullDim S ≤ ringKrullDim f.range :=
    Order.krullDim_le_of_strictMono _ TauCeti.primeSpectrumComap_strictMono_of_quasiFinite
  have hinj : Function.Injective f.rangeRestrict :=
    (f.rangeRestrict.injective_iff_ringKrullDim_le_of_surjective
      f.rangeRestrict_surjective).mpr (h.trans hS)
  refine fun x y hxy ↦ hinj (Subtype.ext ?_)
  rwa [f.coe_rangeRestrict, f.coe_rangeRestrict]

namespace Ideal

/-- Along a quasi-finite `R`-algebra `S`, the height of an ideal `P` of `S` is at most the height of
`P ∩ R`: comparable primes of `S` lying over the same prime are equal. -/
theorem height_le_height_under_of_quasiFinite [Algebra.QuasiFinite R S] (P : Ideal S) :
    P.height ≤ (P.under R).height :=
  height_le_height_under_of_strictMono TauCeti.primeSpectrumComap_strictMono_of_quasiFinite P

/-- Let `S` be an `R`-algebra which is quasi-finite and satisfies going down, for instance a flat
quasi-finite algebra. Then the height of an ideal `P` of `S` is the height of `P ∩ R`. -/
@[stacks 00ON]
theorem height_eq_height_under_of_quasiFinite [Algebra.HasGoingDown R S]
    [Algebra.QuasiFinite R S] (P : Ideal S) :
    P.height = (P.under R).height :=
  (height_le_height_under_of_quasiFinite P).antisymm
    (height_under_le_height_of_hasGoingDown P)

/-- Let `q` be a prime of an `R`-algebra `S` lying over `p`, at which `S` is quasi-finite over
`R`. Then the height of `q` is at most the height of `p`. No Noetherian hypothesis is needed. -/
theorem height_le_height_of_quasiFiniteAt (p : Ideal R) (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra.QuasiFiniteAt R q] : q.height ≤ p.height := by
  obtain rfl := q.over_def p
  -- Apply the quasi-finite bound to the maximal ideal of `S_q`, which lies over `q` and `q ∩ R`.
  have h := height_le_height_under_of_quasiFinite (R := R)
    (IsLocalRing.maximalIdeal (Localization.AtPrime q))
  rwa [← under_under (B := S), Localization.AtPrime.under_maximalIdeal,
    ← IsLocalization.height_under q.primeCompl, Localization.AtPrime.under_maximalIdeal] at h

variable (R) in
/-- Let `P` be a prime of an `R`-algebra `S` such that the localization `S_P` is quasi-finite over
`R` and satisfies going down, for instance when `S` is flat over `R` and quasi-finite at `P`. Then
`S_P` has Krull dimension the height of the prime of `R` below `P`. -/
theorem ringKrullDim_localization_atPrime_eq_height_under (P : Ideal S) [P.IsPrime]
    [Algebra.HasGoingDown R (Localization.AtPrime P)] [Algebra.QuasiFiniteAt R P] :
    ringKrullDim (Localization.AtPrime P) = (P.under R).height := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
    height_eq_height_under_of_quasiFinite (R := R), ← under_under (B := S),
    Localization.AtPrime.under_maximalIdeal]

/-- Let `S` be a finite type `R`-algebra which is a domain containing `R`, and `q` a prime of `S`
over `p` at which `S` is quasi-finite over `R`. If `R_p` is integrally closed, then `q` and `p`
have the same height. No Noetherian hypothesis is needed. -/
theorem height_eq_height_of_quasiFiniteAt [Algebra.FiniteType R S]
    [IsDomain S] [FaithfulSMul R S] (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    [q.LiesOver p] [Algebra.QuasiFiniteAt R q] [IsIntegrallyClosed (Localization.AtPrime p)] :
    q.height = p.height := by
  obtain rfl := q.over_def p
  obtain ⟨S', hS', r, hrq, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) q
  have : Module.Finite R S' := ⟨(Submodule.fg_top _).mpr hS'⟩
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R S).isDomain
  have : FaithfulSMul R S' := (faithfulSMul_iff_algebraMap_injective R S').mpr fun a b h ↦
    FaithfulSMul.algebraMap_injective R S (congrArg Subtype.val h)
  have : (q.under S').LiesOver (q.under R) := ⟨(under_under (B := S') q).symm⟩
  rw [← height_eq_height_of_isIntegral_of_isIntegrallyClosed (q.under R) (q.under S')]
  -- `S'[1/r] ≃ S[1/r]` identifies the localizations of `q'` and `q` away from `r`.
  let e := RingEquiv.ofBijective _ hbij
  have hdisj : Disjoint (Submonoid.powers (S'.val.toRingHom r) : Set S) q :=
    (disjoint_powers_iff_notMem_of_isPrime _).mpr hrq
  let Q := q.map (algebraMap S (Localization.Away (S'.val.toRingHom r)))
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ q ‹_› hdisj
  have hcomp : (e : Localization.Away r →+* Localization.Away (S'.val.toRingHom r)).comp
      (algebraMap S' (Localization.Away r)) =
      (algebraMap S _).comp S'.val.toRingHom :=
    RingHom.ext fun x ↦ IsLocalization.map_eq (M := Submonoid.powers r)
      (S := Localization.Away r) (T := Submonoid.powers (S'.val.toRingHom r))
      (Q := Localization.Away (S'.val.toRingHom r))
      (Submonoid.powers_le.mpr (Submonoid.mem_powers _)) x
  -- Contracting `Q` along either side of `hcomp` gives the same ideal of `S'`.
  have hQS : (Q.comap (RingHomClass.toRingHom e)).under S' = (Q.under S).under S' := by
    simp only [under_def, comap_comap, hcomp]
    rfl
  have hQ' : (Q.comap (RingHomClass.toRingHom e)).under S' = q.under S' := by
    rw [hQS, IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hdisj]
  rw [← hQ', IsLocalization.height_under (Submonoid.powers r), RingEquiv.height_comap,
    IsLocalization.height_map_of_disjoint _ q hdisj]

end Ideal
