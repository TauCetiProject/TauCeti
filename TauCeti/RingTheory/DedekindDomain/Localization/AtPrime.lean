/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing
public import TauCeti.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative

/-!
# The localisation of a Dedekind domain at a height-one prime

Let `O` be a Dedekind domain with fraction field `K` and let `v` be a height-one prime of `O`.
Mathlib's `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` says that the
localisation `Oᵥ := Localization.AtPrime v.asIdeal` is a discrete valuation ring, as a theorem with
the nonzero-prime hypothesis explicit. This file records it as an instance for height-one primes,
which carry that hypothesis as `v.ne_bot`. Together with the `Algebra Oᵥ K`, `IsScalarTower O Oᵥ K`
and `IsFractionRing Oᵥ K` instances of `TauCeti/RingTheory/Localization/AtPrime/FractionRing.lean`,
every result Mathlib states over a discrete valuation ring `R` with fraction field `K` — in
particular its theory of integral and minimal Weierstrass equations — now applies to `Oᵥ ⊆ K` by
instance search, for arbitrary `O` and `K`.

Two bridges between `v` and `Oᵥ` inside `K` follow. Downwards: an element of `K` that
comes from `Oᵥ` has `v`-adic valuation at most one; hence, by Mathlib's
`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`, an element that comes from
every `Oᵥ` comes from `O`. The latter is `O = ⋂ᵥ Oᵥ` inside `K`, and is what lets a property that
holds over every localisation descend to `O`. The ring-of-integers identification is stated for any
`IsLocalization.AtPrime` model of `Oᵥ` mapping to `K` over `O`, not only for
`Localization.AtPrime v.asIdeal` itself.

Sideways: `Oᵥ` is exactly the ring of integers of the `v`-adic valuation, and the discrete
valuation `Oᵥ` carries as a discrete valuation ring — Mathlib's
`IsDiscreteValuationRing.maximalIdeal Oᵥ`, the phrasing of every statement it makes over a discrete
valuation ring — is the `v`-adic valuation itself. Without that identification a result proved at
`Oᵥ` cannot be compared with the `v`-adic factorisation of an element of `O`.

The final result localises a product `∏ₖ vₖ ^ aₖ` of powers of distinct height-one primes at one
of them, retaining only that prime's power. The general comparison of prime-power quotients and
the corresponding tensor products is in `TauCeti.RingTheory.Localization.AtPrime.Quotient`.

## Main declarations

* `IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_localizationAtPrime`:
  `IsDiscreteValuationRing (Localization.AtPrime v.asIdeal)`, as an instance;
* `IsDedekindDomain.HeightOneSpectrum.isInteger_of_forall_isInteger_localizationAtPrime`:
  an element of `K` lying in every `Localization.AtPrime v.asIdeal` lies in `O`;
* `IsDedekindDomain.HeightOneSpectrum.isUnit_of_forall_isUnit_localizationAtPrime`:
  a nonzero element of `K` that is a unit in every such localisation is a unit of `O`;
* `IsDedekindDomain.HeightOneSpectrum.integers_valuation_of_isLocalizationAtPrime`:
  any model of `Oᵥ` is the ring of integers of the `v`-adic valuation on `K`;
* `IsDedekindDomain.HeightOneSpectrum.irreducible_algebraMap_localizationAtPrime`:
  a `v`-adic uniformiser of `O` is irreducible in `Oᵥ`;
* `IsDedekindDomain.HeightOneSpectrum.irreducible_algebraMap_localizationAtPrime_of_prime`:
  so is a prime element of `O` lying in `v`;
* `IsDedekindDomain.HeightOneSpectrum.irreducible_natCast_localizationAtPrime`:
  in particular, a prime number lying in a height-one prime `v` of `ℤ` is irreducible in `ℤ_(v)`;
* `IsDedekindDomain.HeightOneSpectrum.valuation_maximalIdeal_localizationAtPrime`:
  the valuation of `Oᵥ` as a discrete valuation ring is the `v`-adic valuation;
* `IsDedekindDomain.HeightOneSpectrum.exists_span_atPrime_eq_span_singleton` and
  `IsDedekindDomain.HeightOneSpectrum.exists_span_coeIdeal_atPrime_eq_span_singleton`:
  the `Oᵥ`-span of a nonzero fractional or integral ideal is principal;
* `IsDedekindDomain.HeightOneSpectrum.dvd_of_span_coeIdeal_atPrime_eq_span_singleton`:
  divisibility of integral ideals transfers to their local generators in `Oᵥ`;
* `IsDedekindDomain.HeightOneSpectrum.count_eq_count_spanSingleton_of_span_atPrime_eq`:
  a local generator in `Oᵥ` recovers the `v`-adic multiplicity `FractionalIdeal.count K v`;
* `Ideal.map_algebraMap_localizationAtPrime_prod_asIdeal_pow`: localising a product of powers of
  distinct height-one primes at one of them retains only that prime's power.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {O : Type*} [CommRing O] [IsDedekindDomain O] {K : Type*} [Field K] [Algebra O K]
  [IsFractionRing O K] (v : HeightOneSpectrum O)

/-- The localisation of a Dedekind domain at a height-one prime is a discrete valuation ring. With
the `Algebra`, `IsScalarTower` and `IsFractionRing` instances of
`TauCeti/RingTheory/Localization/AtPrime/FractionRing.lean`, this is what lets Mathlib's theory over
a discrete valuation ring and its fraction field apply at each height-one prime of `O`. -/
instance isDiscreteValuationRing_localizationAtPrime :
    IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O v.ne_bot _

/-- Any model of the localisation at `v` mapping to `K` over `O` is the ring of integers
of the `v`-adic valuation. This gives the valuation bound on its elements as `map_le_one`,
and makes the unit and divisibility API of `Valuation.Integers` available. -/
theorem integers_valuation_of_isLocalizationAtPrime (S : Type*) [CommRing S]
    [Algebra O S] [IsLocalization.AtPrime S v.asIdeal] [Algebra S K] [IsScalarTower O S K] :
    (v.valuation K).Integers S where
  hom_inj := by
    let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization v.asIdeal.primeCompl S K
    exact IsFractionRing.injective S K
  map_le_one x := by
    -- Write `x = r / s` with `s ∉ v`: the valuation of `s` is one and that of `r` at most one.
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl x
    dsimp only
    rw [← IsLocalization.mk'_eq_algebraMap_mk'_of_submonoid_le (S := S) (T := K)
      v.asIdeal.primeCompl_le_nonZeroDivisors, valuation_of_mk',
      (v.intValuation_eq_one_iff_mem_primeCompl s).mpr s.property, div_one]
    exact v.intValuation_le_one r
  exists_of_le_one {x} hx := by
    obtain ⟨a, s, hs⟩ := v.exists_primeCompl_mul_eq_of_integer x hx
    refine ⟨IsLocalization.mk' S a s, ?_⟩
    rw [← IsLocalization.mk'_eq_algebraMap_mk'_of_submonoid_le
      (S := S) (T := K) v.asIdeal.primeCompl_le_nonZeroDivisors,
      IsLocalization.mk'_eq_iff_eq_mul]
    exact hs.symm

/-- **`O` is the intersection of its localisations at height-one primes**, inside `K`: an element
of `K` that comes from `Localization.AtPrime v.asIdeal` for every `v` comes from `O`. This is the
form in which a property holding over every localisation descends to `O`, as for the coefficients
of a Weierstrass equation in
`WeierstrassCurve.isIntegral_of_forall_isIntegral_localizationAtPrime`. -/
theorem isInteger_of_forall_isInteger_localizationAtPrime (x : K)
    (h : ∀ v : HeightOneSpectrum O, IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) x) :
    IsLocalization.IsInteger O x := by
  -- Coming from every localisation bounds every `v`-adic valuation by one, which is the
  -- hypothesis of `mem_integers_of_valuation_le_one`.
  refine RingHom.mem_rangeS.mpr
    (RingHom.mem_range.mp (mem_integers_of_valuation_le_one K x fun v => ?_))
  obtain ⟨r, rfl⟩ := RingHom.mem_rangeS.mp (h v)
  exact (v.integers_valuation_of_isLocalizationAtPrime
    (Localization.AtPrime v.asIdeal)).map_le_one r

/-- A nonzero element of the fraction field which is the image of a unit in every height-one
localisation is the image of a unit of the Dedekind domain. The nonzero assumption also covers
the case where the height-one spectrum is empty. -/
theorem isUnit_of_forall_isUnit_localizationAtPrime (x : K)
    (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum O, ∃ u : (Localization.AtPrime v.asIdeal)ˣ,
      algebraMap (Localization.AtPrime v.asIdeal) K u = x) :
    ∃ u : Oˣ, algebraMap O K u = x := by
  obtain ⟨a, ha⟩ := isInteger_of_forall_isInteger_localizationAtPrime x
    fun v => let ⟨u, hu⟩ := h v; ⟨u, hu⟩
  obtain ⟨b, hb⟩ := isInteger_of_forall_isInteger_localizationAtPrime x⁻¹ fun v => by
    obtain ⟨u, hu⟩ := h v
    exact ⟨↑u⁻¹, by rw [map_units_inv, hu]⟩
  have hab : a * b = 1 := IsFractionRing.injective O K (by
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx])
  exact ⟨⟨a, b, hab, by rw [mul_comm, hab]⟩, ha⟩

/-- **A `v`-adic uniformiser of `O` is irreducible in the localisation at `v`.** This is what
identifies the discrete valuation of `Oᵥ` with the `v`-adic valuation in
`valuation_maximalIdeal_localizationAtPrime`. -/
theorem irreducible_algebraMap_localizationAtPrime {ϖ : O}
    (hϖ : v.intValuation ϖ = WithZero.exp (-1 : ℤ)) :
    Irreducible (algebraMap O (Localization.AtPrime v.asIdeal) ϖ) := by
  have hv := v.integers_valuation_of_isLocalizationAtPrime
    (Localization.AtPrime v.asIdeal) (K := FractionRing O)
  have hϖL : v.valuation (FractionRing O)
      (algebraMap (Localization.AtPrime v.asIdeal) (FractionRing O)
        (algebraMap O (Localization.AtPrime v.asIdeal) ϖ)) = WithZero.exp (-1 : ℤ) := by
    rw [← IsScalarTower.algebraMap_apply, valuation_of_algebraMap, hϖ]
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  refine le_antisymm (fun y hy => Ideal.mem_span_singleton.2 (hv.le_iff_dvd.1 ?_)) ?_
  · -- A nonunit of `Oᵥ` has image of valuation less than one, hence at most `exp (-1)`.
    rw [hϖL]
    refine (WithZero.lt_mul_exp_iff_le (by simp)).1 ?_
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    exact lt_of_le_of_ne (hv.map_le_one y) fun h =>
      (IsLocalRing.mem_maximalIdeal y).1 hy (hv.isUnit_iff_valuation_eq_one.2 h)
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [hv.isUnit_iff_valuation_eq_one, hϖL] at hu
    simp at hu

/-- **A prime element of `O` lying in `v` is irreducible in the localisation at `v`.** The ideal it
generates is a nonzero prime, hence maximal, so it is `v` itself and the element is a `v`-adic
uniformiser. -/
theorem irreducible_algebraMap_localizationAtPrime_of_prime {ϖ : O} (hϖ : Prime ϖ)
    (hv : ϖ ∈ v.asIdeal) : Irreducible (algebraMap O (Localization.AtPrime v.asIdeal) ϖ) := by
  have hmax : (Ideal.span {ϖ}).IsMaximal :=
    ((Ideal.span_singleton_prime hϖ.ne_zero).2 hϖ).isMaximal (by simpa using hϖ.ne_zero)
  exact v.irreducible_algebraMap_localizationAtPrime (v.intValuation_singleton hϖ.ne_zero
    (hmax.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hv)).symm)

/-- **A prime number lying in a height-one prime `v` of `ℤ` is irreducible in the localisation
at `v`**, so it is a uniformiser of `ℤ_(v)`. -/
theorem irreducible_natCast_localizationAtPrime (v : HeightOneSpectrum ℤ) {p : ℕ} (hp : p.Prime)
    (hv : (p : ℤ) ∈ v.asIdeal) : Irreducible (p : Localization.AtPrime v.asIdeal) := by
  simpa using v.irreducible_algebraMap_localizationAtPrime_of_prime
    (Nat.prime_iff_prime_int.mp hp) hv

/-- **The valuation of the discrete valuation ring `Oᵥ` is the `v`-adic valuation.** Mathlib's
theory of minimal Weierstrass equations, like every other statement it makes over a discrete
valuation ring, is phrased through `IsDiscreteValuationRing.maximalIdeal Oᵥ`; this lemma reads such
a statement as one about `v`, which is what lets the local data at the height-one primes of `O` be
assembled into a single object over `O`. -/
theorem valuation_maximalIdeal_localizationAtPrime (x : K) :
    (IsDiscreteValuationRing.maximalIdeal (Localization.AtPrime v.asIdeal)).valuation K x =
      v.valuation K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, hϖ⟩ := v.intValuation_exists_uniformizer
  have hirr := v.irreducible_algebraMap_localizationAtPrime hϖ
  -- In the fraction field, every nonzero element is a unit times an integer power of `ϖ`.
  obtain ⟨n, u, rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hirr hx
  have hleft := (IsDiscreteValuationRing.maximalIdeal _).intValuation_singleton
    hirr.ne_zero hirr.maximalIdeal_eq
  have hu : (IsDiscreteValuationRing.maximalIdeal (Localization.AtPrime v.asIdeal)).intValuation
      (u : Localization.AtPrime v.asIdeal) = 1 := by
    simp [IsDiscreteValuationRing.maximalIdeal]
  have hright : v.valuation K (algebraMap (Localization.AtPrime v.asIdeal) K
      (algebraMap O (Localization.AtPrime v.asIdeal) ϖ)) = WithZero.exp (-1 : ℤ) := by
    rw [← IsScalarTower.algebraMap_apply, valuation_of_algebraMap, hϖ]
  simp only [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀, valuation_of_algebraMap,
    hleft, hu, one_mul, hright,
    (v.integers_valuation_of_isLocalizationAtPrime
      (Localization.AtPrime v.asIdeal) (K := K)).valuation_unit u]

section Span

open scoped nonZeroDivisors

/-- At any height-one prime `v`, the localization `O = R_v ⊆ K` spans a nonzero fractional ideal
of `R` to a nonzero principal `O`-submodule `O • a`. -/
theorem exists_span_atPrime_eq_span_singleton (I : FractionalIdeal O⁰ K) (hI : I ≠ 0) :
    let R_v := Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
    ∃ a : K, a ≠ 0 ∧ Submodule.span R_v (I : Set K) = Submodule.span R_v {a} := by
  intro R_v
  have : IsDiscreteValuationRing R_v :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O v.ne_bot R_v
  have : IsFractionRing R_v K := Localization.subalgebra.isFractionRing_ofField K _ _
  let hf : O⁰ ≤ R_v⁰.comap (algebraMap O R_v) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (FaithfulSMul.algebraMap_injective O R_v)
  let J : FractionalIdeal R_v⁰ K := FractionalIdeal.extended K hf I
  have hmap : IsLocalization.map (S := K) K (algebraMap O R_v) hf = RingHom.id K :=
    IsLocalization.ringHom_ext O⁰ (by ext r; simp)
  have hJcoe : (J : Submodule R_v K) = Submodule.span R_v (I : Set K) := by
    dsimp only [J]
    rw [FractionalIdeal.coeToSubmodule_extended_eq_span, hmap]
    simp
  have hJ0 : J ≠ 0 :=
    FractionalIdeal.extended_ne_zero K hf (FaithfulSMul.algebraMap_injective O R_v) hI
      zero_notMem_nonZeroDivisors
  let a : K := Submodule.IsPrincipal.generator (J : Submodule R_v K)
  have hJa : (J : Submodule R_v K) = Submodule.span R_v {a} :=
    (Submodule.IsPrincipal.span_singleton_generator (J : Submodule R_v K)).symm
  have ha0 : a ≠ 0 := fun ha ↦ hJ0 <| FractionalIdeal.coeToSubmodule_injective <|
    hJa.trans (by rw [ha]; simp)
  exact ⟨a, ha0, hJcoe.symm.trans hJa⟩

/-- For an integral ideal `I : Ideal O` (`I ≠ ⊥`), its `R_v`-span in `K` at `R_v = O_v ⊆ K` is
generated by an element of `R_v`. -/
theorem exists_span_coeIdeal_atPrime_eq_span_singleton
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] (I : Ideal O) (hI : I ≠ ⊥) :
    let R_v := Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
    ∃ d : R_v, d ≠ 0 ∧
      Submodule.span R_v ((I : FractionalIdeal O⁰ K) : Set K) =
        Submodule.span R_v {algebraMap R_v K d} := by
  intro R_v
  have : IsDiscreteValuationRing R_v :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O v.ne_bot R_v
  have : IsFractionRing R_v K := Localization.subalgebra.isFractionRing_ofField K _ _
  let H : Ideal R_v := I.map (algebraMap O R_v)
  let d : R_v := Submodule.IsPrincipal.generator H
  have hH : H = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator H).symm
  have hd0 : d ≠ 0 := by
    intro h0
    apply hI
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have hmem : algebraMap O R_v r ∈ H := Ideal.mem_map_of_mem _ hr
    rw [hH, h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
    exact (hr0 ((IsLocalization.to_map_eq_zero_iff R_v
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)).mp hmem)).elim
  refine ⟨d, hd0, ?_⟩
  have hmap : IsLocalization.map (S := K) K (algebraMap O R_v)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective O R_v)) = RingHom.id K :=
    IsLocalization.ringHom_ext O⁰ (by ext r; simp)
  have hext : FractionalIdeal.extendedHom K R_v (I : FractionalIdeal O⁰ K) =
      FractionalIdeal.spanSingleton R_v⁰ (algebraMap R_v K d) := by
    rw [FractionalIdeal.extendedHom_coeIdeal_eq_map, ← FractionalIdeal.coeIdeal_span_singleton]
    exact congrArg (fun J : Ideal R_v ↦ (J : FractionalIdeal R_v⁰ K)) hH
  have hcoe := congrArg (FractionalIdeal.coeToSubmodule (R := R_v) (P := K)) hext
  rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.coeToSubmodule_extended_eq_span, hmap,
    FractionalIdeal.coeToSubmodule_spanSingleton] at hcoe
  simpa using hcoe

/-- If integral ideals `I` and `J` satisfy `I ∣ J` and their `R_v`-spans in `K` at `R_v = O_v ⊆ K`
are generated by `dI, dJ : R_v`, then `dI ∣ dJ` in `R_v`. -/
theorem dvd_of_span_coeIdeal_atPrime_eq_span_singleton {I J : Ideal O} (hdvd : I ∣ J)
    {dI dJ : Localization.subalgebra.ofField K v.asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)}
    (hI : Submodule.span
      (Localization.subalgebra.ofField K v.asIdeal.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
      ((I : FractionalIdeal O⁰ K) : Set K) =
      Submodule.span
        (Localization.subalgebra.ofField K v.asIdeal.primeCompl
          (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
        {algebraMap _ K dI})
    (hJ : Submodule.span
      (Localization.subalgebra.ofField K v.asIdeal.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
      ((J : FractionalIdeal O⁰ K) : Set K) =
      Submodule.span
        (Localization.subalgebra.ofField K v.asIdeal.primeCompl
          (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
        {algebraMap _ K dJ}) :
    dI ∣ dJ := by
  let R_v := Localization.subalgebra.ofField K v.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
  have : IsFractionRing R_v K := Localization.subalgebra.isFractionRing_ofField K _ _
  have hle : (J : FractionalIdeal O⁰ K) ≤ (I : FractionalIdeal O⁰ K) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp hdvd)
  have hJ_mem : algebraMap R_v K dJ ∈ Submodule.span R_v {algebraMap R_v K dI} := by
    rw [← hI]
    exact Submodule.span_mono hle (hJ ▸ Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hJ_mem
  exact ⟨q, IsFractionRing.injective R_v K (by rw [← hq, Algebra.smul_def, map_mul, mul_comm])⟩

private theorem count_spanSingleton_le_count_of_span_atPrime_eq {I : FractionalIdeal O⁰ K}
    (hI : I ≠ 0) {a : K} (ha : a ≠ 0)
    (hspan : Submodule.span
      (Localization.subalgebra.ofField K v.asIdeal.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
      (I : Set K) =
      Submodule.span
        (Localization.subalgebra.ofField K v.asIdeal.primeCompl
          (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
        {a}) :
    FractionalIdeal.count K v (FractionalIdeal.spanSingleton O⁰ a) ≤
      FractionalIdeal.count K v I := by
  let R_v := Localization.subalgebra.ofField K v.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
  have hint : (v.valuation K).Integers R_v :=
    v.integers_valuation_of_isLocalizationAtPrime R_v
  obtain ⟨y, hy, x, hx, r, hr, hrv⟩ :=
    FractionalIdeal.exists_mem_inv_exists_mem_mul_notMem (Ne.isUnit hI).unit v.isPrime.ne_top
  obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.subset_span hx)
  have hx_val : v.valuation K x ≤ v.valuation K a := by
    rw [← ho, Algebra.smul_def, map_mul]
    exact mul_le_of_le_one_left' (hint.map_le_one o)
  have hy_val : v.valuation K y ≤ WithZero.exp (FractionalIdeal.count K v I) := by
    have hy' : y ∈ I⁻¹ := by simpa using hy
    have hval := FractionalIdeal.valuation_le_exp_neg_count_of_mem v hy'
    rwa [FractionalIdeal.count_inv, neg_neg] at hval
  have hr_val : v.valuation K (algebraMap O K r) = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hrv]
  have hmul_val : 1 ≤ WithZero.exp (FractionalIdeal.count K v I) * v.valuation K a := by
    calc (1 : WithZero (Multiplicative ℤ)) = v.valuation K (algebraMap O K r) := hr_val.symm
      _ = v.valuation K y * v.valuation K x := by rw [hr, map_mul]
      _ ≤ WithZero.exp (FractionalIdeal.count K v I) * v.valuation K a :=
          mul_le_mul' hy_val hx_val
  have ha_ge : WithZero.exp (-FractionalIdeal.count K v I) ≤ v.valuation K a := by
    calc WithZero.exp (-FractionalIdeal.count K v I)
        = WithZero.exp (-FractionalIdeal.count K v I) * 1 := (mul_one _).symm
      _ ≤ WithZero.exp (-FractionalIdeal.count K v I) *
          (WithZero.exp (FractionalIdeal.count K v I) * v.valuation K a) :=
        mul_le_mul_of_nonneg_left hmul_val bot_le
      _ = v.valuation K a := by
        rw [← mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]
  rw [FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
  have hlog := (WithZero.log_le_log WithZero.exp_ne_zero
    ((Valuation.ne_zero_iff (v.valuation K)).mpr ha)).mpr ha_ge
  rw [WithZero.log_exp] at hlog
  omega

/-- If `span R_v (I : Set K) = span R_v {a}` at `R_v = O_v ⊆ K`, then `count K v I` equals
`count K v (spanSingleton O⁰ a)`. -/
theorem count_eq_count_spanSingleton_of_span_atPrime_eq {I : FractionalIdeal O⁰ K} (hI : I ≠ 0)
    {a : K} (ha : a ≠ 0)
    (hspan : Submodule.span
      (Localization.subalgebra.ofField K v.asIdeal.primeCompl
        (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
      (I : Set K) =
      Submodule.span
        (Localization.subalgebra.ofField K v.asIdeal.primeCompl
          (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal))
        {a}) :
    FractionalIdeal.count K v I =
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton O⁰ a) := by
  let R_v := Localization.subalgebra.ofField K v.asIdeal.primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors_of_isFractionRing K v.asIdeal)
  have hint : (v.valuation K).Integers R_v :=
    v.integers_valuation_of_isLocalizationAtPrime R_v
  let L : Submodule R_v K :=
    { carrier := {z : K | v.valuation K z ≤ WithZero.exp (-FractionalIdeal.count K v I)}
      add_mem' := fun hx hy ↦ (v.valuation K |>.map_add _ _).trans (max_le hx hy)
      zero_mem' := by simp
      smul_mem' := fun o z (hz : v.valuation K z ≤ _) ↦
        calc v.valuation K (o • z) = v.valuation K (algebraMap R_v K o * z) := rfl
          _ = v.valuation K (algebraMap R_v K o) * v.valuation K z := map_mul _ _ _
          _ ≤ 1 * WithZero.exp (-FractionalIdeal.count K v I) := mul_le_mul' (hint.map_le_one o) hz
          _ = WithZero.exp (-FractionalIdeal.count K v I) := one_mul _ }
  have haL : a ∈ L := by
    have ha_span : a ∈ Submodule.span R_v (I : Set K) :=
      hspan ▸ Submodule.subset_span (Set.mem_singleton a)
    refine (Submodule.span_le.mpr fun x hx ↦ ?_) ha_span
    exact FractionalIdeal.valuation_le_exp_neg_count_of_mem v hx
  have hle₁ : FractionalIdeal.count K v I ≤
      FractionalIdeal.count K v (FractionalIdeal.spanSingleton O⁰ a) := by
    rw [FractionalIdeal.count_spanSingleton_eq_neg_log_valuation]
    have ha_val : v.valuation K a ≠ 0 := (Valuation.ne_zero_iff (v.valuation K)).mpr ha
    have hlog' := (WithZero.log_le_log ha_val WithZero.exp_ne_zero).mpr haL
    rw [WithZero.log_exp] at hlog'
    omega
  exact le_antisymm hle₁ (v.count_spanSingleton_le_count_of_span_atPrime_eq hI ha hspan)

end Span

section

open Function IsLocalRing

/-- Localizing a product of distinct height-one prime powers at one of the primes
retains just that prime's power. -/
theorem _root_.Ideal.map_algebraMap_localizationAtPrime_prod_asIdeal_pow {R : Type*} [CommRing R]
    [IsDedekindDomain R] {ι : Type*} [Fintype ι]
    (P : ι → HeightOneSpectrum R) (a : ι → ℕ) (hP : Injective P) (k : ι) :
    (∏ l, (P l).asIdeal ^ a l).map (algebraMap R (Localization.AtPrime (P k).asIdeal)) =
      maximalIdeal (Localization.AtPrime (P k).asIdeal) ^ a k := by
  classical
  rw [← Ideal.mapHom_apply, map_prod, Finset.prod_eq_single k, Ideal.mapHom_apply, Ideal.map_pow,
    IsLocalization.AtPrime.map_eq_maximalIdeal]
  · intro l _ hl
    have hle : ¬ (P l).asIdeal ≤ (P k).asIdeal := fun h ↦
      hl (hP (HeightOneSpectrum.ext ((P l).isMaximal.eq_of_le (P k).isPrime.ne_top h)))
    rw [Ideal.mapHom_apply, Ideal.map_pow,
      IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime (P k).asIdeal) hle,
      ← Ideal.one_eq_top, one_pow]
  · simp

end

end IsDedekindDomain.HeightOneSpectrum

end
