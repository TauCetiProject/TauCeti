/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.RegularLocalRing.Locus
import TauCeti.RingTheory.EssentialFiniteness

/-!
# Smooth algebras over regular rings are regular

Let `R` be a regular ring and `S` a finitely presented `R`-algebra which is smooth at a prime `q`.
Then the local ring `S_q` is regular. In particular an `R`-algebra smooth over a regular ring,
for instance over a field, is a regular ring.

Near `q`, some localization `S_g` is standard smooth over `R`, so `Ω[S_g⁄R]` has a basis
`d a₁, …, d aₙ` of differentials of elements of `S_g`. Sending `Xᵢ ↦ aᵢ` then makes `S_g` étale
over the polynomial ring `P = R[X₁, …, Xₙ]`, by the Jacobi–Zariski criterion
`TauCeti.formallyEtale_of_bijective_mapBaseChange`. The polynomial ring over a regular ring is
regular (Mathlib's `MvPolynomial.isRegularRing_of_isRegularRing`), and the localization of an
étale algebra at a prime is flat and unramified over the corresponding localization of `P`, so
regularity ascends by `TauCeti.IsRegularLocalRing.of_flat_of_formallyUnramified`.

## Main declarations

* `TauCeti.isRegularLocalRing_localization_of_isSmoothAt`: the localization of a finitely
  presented algebra over a regular ring at a prime where it is smooth is a regular local ring;
* `TauCeti.IsRegularRing.of_smooth`: a smooth algebra over a regular ring is a regular ring, and
  `TauCeti.isRegularRing_quotient_map_of_smooth`: so is `S ⧸ I S` when `R ⧸ I` is regular.
* `TauCeti.isRegularLocalRing_localization_tensorProduct_of_smooth`: if `A[1/s]` is smooth over
  `R[1/s]` and `R'[1/s]` is regular, the local rings of `A ⊗[R] R'` at primes not containing `s`
  are regular.
* `TauCeti.IsRegularLocalRing.of_formallySmooth`: a local algebra, essentially of finite type and
  formally smooth over a regular ring, is a regular local ring.
* `TauCeti.Excellence.mem_regularLocus_of_mem_smoothLocus`: a prime of an algebra essentially of
  finite type, at which the algebra is smooth and whose contraction lies in the regular locus of
  the base, lies in the regular locus; hence `TauCeti.Excellence.smoothLocus_subset_regularLocus`
  over a regular base.

## References

* H. Matsumura, *Commutative Ring Theory*, Theorem 23.7, for the ascent of regularity along the
  flat local homomorphism `P_p → S_q`.
-/

public section

namespace TauCeti

open KaehlerDifferential
open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The localization of a standard smooth algebra over a regular ring at a prime is regular. -/
private theorem isRegularLocalRing_localization_of_isStandardSmooth [IsRegularRing R]
    [Algebra.IsStandardSmooth R S] (q : Ideal S) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have : Nontrivial S :=
    ⟨0, 1, fun h ↦ Ideal.IsPrime.ne_top ‹_› (q.eq_top_iff_one.mpr (h ▸ q.zero_mem))⟩
  obtain ⟨-, I, b, hb⟩ :=
    (Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential (R := R) (S := S)).mp
      inferInstance
  choose a ha using fun i ↦ hb ⟨i, rfl⟩
  have : Finite I := Module.Finite.finite_basis b
  -- `S` is étale over `P = R[Xᵢ]` via `Xᵢ ↦ aᵢ`, since the `d aᵢ` form a basis of `Ω[S⁄R]`.
  let P := MvPolynomial I R
  let := (MvPolynomial.aeval (R := R) a).toAlgebra
  have : IsScalarTower R P S := .of_algebraMap_eq fun r ↦ by
    simp [P, RingHom.algebraMap_toAlgebra]
  have : Algebra.Etale P S :=
    RingHom.etale_algebraMap.mp (etale_aeval_of_basis a b fun i ↦ (ha i).symm)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  -- Localize at `q` and at the prime `p` of `P` below it; `P_p` is regular.
  let p := q.under P
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) q p rfl
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_comp P _ _
  have : Algebra.FormallyUnramified (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_restrictScalars P _ _
  exact IsRegularLocalRing.of_flat_of_formallyUnramified (R := Localization.AtPrime p)

/-- Let `R` be a regular ring and `S` a finitely presented `R`-algebra which is smooth at the prime
`q`. Then the local ring `S_q` is regular. -/
theorem isRegularLocalRing_localization_of_isSmoothAt [IsRegularRing R]
    [Algebra.FinitePresentation R S] (q : Ideal S) [q.IsPrime] [Algebra.IsSmoothAt R q] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  obtain ⟨g, hg, _⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth R q
  have hd : Disjoint (Submonoid.powers g : Set S) q := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  obtain ⟨q', _, rfl⟩ : ∃ q' : Ideal (Localization.Away g), q'.IsPrime ∧ q'.under S = q :=
    ⟨_, IsLocalization.isPrime_of_isPrime_disjoint _ _ q ‹_› hd,
      IsLocalization.under_map_of_isPrime_disjoint _ _ ‹_› hd⟩
  have := isRegularLocalRing_localization_of_isStandardSmooth (R := R) q'
  exact .of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization _ q').symm.toRingEquiv

/-- A smooth algebra over a regular ring is a regular ring. -/
theorem IsRegularRing.of_smooth [IsRegularRing R] [Algebra.Smooth R S] : IsRegularRing S where
  __ := Algebra.FiniteType.isNoetherianRing R S
  isRegularLocalRing_localization q _ := isRegularLocalRing_localization_of_isSmoothAt (R := R) q

/-- If `S` is smooth over `R` and `R ⧸ I` is a regular ring, then so is `S ⧸ I S`: it is the base
change `(R ⧸ I) ⊗[R] S`, which is smooth over `R ⧸ I`. -/
theorem isRegularRing_quotient_map_of_smooth [Algebra.Smooth R S] (I : Ideal R)
    [IsRegularRing (R ⧸ I)] : IsRegularRing (S ⧸ I.map (algebraMap R S)) := by
  have := IsRegularRing.of_smooth (R := R ⧸ I) (S := (R ⧸ I) ⊗[R] S)
  exact .of_ringEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I).toRingEquiv.symm

section BaseChange

variable {R' A : Type*} [CommRing R'] [CommRing A] [Algebra R R'] [Algebra R A]
  (s : R) (K K' : Type*) [CommRing K] [Algebra R K] [IsLocalization.Away s K]
  [CommRing K'] [Algebra R' K'] [IsLocalization.Away (algebraMap R R' s) K']

/-- **Regularity away from `s`.** Let `K = R[1/s]` and `K' = R'[1/s]`. If the generic fibre
`K ⊗[R] A` is smooth over `K` and `K'` is a regular ring, then the localization of `A ⊗[R] R'` at
every prime not containing `s` is a regular local ring. -/
theorem isRegularLocalRing_localization_tensorProduct_of_smooth [IsRegularRing K']
    [Algebra.Smooth K (K ⊗[R] A)] (Q : Ideal (A ⊗[R] R')) [Q.IsPrime]
    (hQ : algebraMap R (A ⊗[R] R') s ∉ Q) : IsRegularLocalRing (Localization.AtPrime Q) := by
  -- `K'` is a `K`-algebra, and `K' ⊗[K] (K ⊗[R] A) = K' ⊗[R] A` is smooth over `K'`.
  let : Algebra R K' := ((algebraMap R' K').comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' K' := .of_algebraMap_eq' rfl
  have hs : IsUnit (algebraMap R K' s) :=
    IsLocalization.Away.algebraMap_isUnit (S := K') (algebraMap R R' s)
  let : Algebra K K' := (IsLocalization.Away.lift s hs).toAlgebra
  have : IsScalarTower R K K' := .of_algebraMap_eq fun r ↦
    (IsLocalization.Away.lift_eq s hs r).symm
  have : IsRegularRing (K' ⊗[K] (K ⊗[R] A)) := IsRegularRing.of_smooth (R := K')
  have : IsRegularRing (A ⊗[R] K') := .of_ringEquiv
    ((Algebra.TensorProduct.cancelBaseChange R K K' K' A).toRingEquiv.trans
      (Algebra.TensorProduct.comm R K' A).toRingEquiv)
  -- `A ⊗[R] K'` is the localization of `A ⊗[R] R'` away from `s`.
  let : Algebra (A ⊗[R] R') (A ⊗[R] K') :=
    (Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom R R' K')).toAlgebra
  have : IsScalarTower A (A ⊗[R] R') (A ⊗[R] K') := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply]
  have : IsLocalization.Away (algebraMap R (A ⊗[R] R') s) (A ⊗[R] K') := by
    have hM : (Submonoid.powers (algebraMap R R' s)).map
        (Algebra.TensorProduct.includeRight (R := R) (A := A)) =
        Submonoid.powers (algebraMap R (A ⊗[R] R') s) := by
      simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul]
    rw [IsLocalization.Away, ← hM]
    exact IsLocalization.tensorProduct_tensorProduct_right R A _ K'
      (by ext; simp [RingHom.algebraMap_toAlgebra])
  -- `Q` comes from the regular localization `A ⊗[R] K'`.
  obtain ⟨q, hq⟩ : (⟨Q, ‹_›⟩ : PrimeSpectrum (A ⊗[R] R')) ∈
      Set.range (PrimeSpectrum.comap (algebraMap (A ⊗[R] R') (A ⊗[R] K'))) := by
    rwa [PrimeSpectrum.localization_away_comap_range _ (algebraMap R (A ⊗[R] R') s),
      SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  refine (Excellence.mem_regularLocus (p := ⟨Q, ‹_›⟩)).mp ?_
  rw [← hq, ← Set.mem_preimage,
    (Submonoid.powers (algebraMap R (A ⊗[R] R') s)).preimage_comap_regularLocus,
    Excellence.regularLocus_eq_univ]
  trivial

end BaseChange

/-- A local algebra, essentially of finite type and formally smooth over a regular ring, is a
regular local ring: it is the localization at a prime of a finitely presented algebra which is
smooth at that prime. -/
theorem IsRegularLocalRing.of_formallySmooth [IsRegularRing R] [IsLocalRing S]
    [Algebra.EssFiniteType R S] [Algebra.FormallySmooth R S] : IsRegularLocalRing S := by
  let T := Algebra.EssFiniteType.subalgebra R S
  have : Algebra.FinitePresentation R T := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  -- `S` is the localization of `T` at the prime `q = 𝔪_S ∩ T`.
  let q := (IsLocalRing.maximalIdeal S).comap (algebraMap T S)
  have := Algebra.EssFiniteType.isLocalization_atPrime_subalgebra R S
  let e : Localization.AtPrime q ≃ₐ[T] S := IsLocalization.algEquiv q.primeCompl _ _
  have : Algebra.IsSmoothAt R q := Algebra.FormallySmooth.of_equiv (e.restrictScalars R).symm
  have := isRegularLocalRing_localization_of_isSmoothAt (R := R) q
  exact .of_ringEquiv e.toRingEquiv

namespace Excellence

/-- Let `B` be an `R`-algebra essentially of finite type and `q` a prime of `B` whose contraction
`p` to `R` lies in the regular locus. If `B` is smooth over `R` at `q`, then `q` lies in the
regular locus of `B`: the local ring `B_q` is essentially of finite type and formally smooth over
the regular local ring `R_p`, so it is regular by `TauCeti.IsRegularLocalRing.of_formallySmooth`. -/
theorem mem_regularLocus_of_mem_smoothLocus [Algebra.EssFiniteType R S] {q : PrimeSpectrum S}
    (hp : PrimeSpectrum.comap (algebraMap R S) q ∈ regularLocus R)
    (hq : q ∈ Algebra.smoothLocus R S) : q ∈ regularLocus S := by
  rw [Algebra.smoothLocus, Set.mem_ofPred_eq] at hq
  let p := q.asIdeal.under R
  have : IsLocalization.AtPrime (Localization.AtPrime p)
      (PrimeSpectrum.comap (algebraMap R S) q).asIdeal := by
    simp only [PrimeSpectrum.comap_asIdeal]
    infer_instance
  have := (mem_regularLocus_iff_of_isLocalization (Localization.AtPrime p)).mp hp
  let := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  have : Algebra.FormallySmooth (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) :=
    .of_restrictScalars R _ _
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) :=
    .of_comp R _ _
  exact mem_regularLocus.mpr (IsRegularLocalRing.of_formallySmooth (R := Localization.AtPrime p))

/-- Over a regular ring `R`, the smooth locus of an `R`-algebra essentially of finite type lies in
its regular locus. -/
theorem smoothLocus_subset_regularLocus [IsRegularRing R] [Algebra.EssFiniteType R S] :
    Algebra.smoothLocus R S ⊆ regularLocus S :=
  fun _ ↦ mem_regularLocus_of_mem_smoothLocus (mem_regularLocus.mpr inferInstance)

end Excellence

end TauCeti
