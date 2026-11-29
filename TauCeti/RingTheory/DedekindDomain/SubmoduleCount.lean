/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.SubmoduleCount
public import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.LinearAlgebra.Dimension.Localization
import TauCeti.LinearAlgebra.Pi.Submodule
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Localization.AtPrime
import TauCeti.RingTheory.Ideal.Quotient.ChineseRemainder
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Localization.ChineseRemainder

/-!
# Counting submodules over Dedekind domains

For a finite flat module over a characteristic-zero Dedekind domain with finite quotients,
`TauCeti.card_submodule_cardQuot_eq_sum_gaussianBinomial_of_isDedekindDomain` counts submodules
of index `i > 0` and positive rank by summing products of Gaussian binomials over ideals of
norm `i`. The proof splits the quotient by `i • ⊤` using Chinese remaindering and applies the
discrete valuation ring count to each prime-power factor.

`Ideal.finprod_gaussianBinomial_le_absNorm_pow` bounds each summand by the ideal norm raised
to the rank of the module.
-/

public section

open scoped nonZeroDivisors TensorProduct
open Function Ideal IsDedekindDomain IsLocalRing Module Submodule TensorProduct

namespace TauCeti

section Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
    {M : Type*} [AddCommGroup M] [Module R M]

private abbrev PrimeLocalRing (P : HeightOneSpectrum R) := Localization.AtPrime P.asIdeal

private abbrev Stalk (P : HeightOneSpectrum R) (M : Type*) [AddCommGroup M] [Module R M] :=
  PrimeLocalRing P ⊗[R] M

private abbrev StalkPower (P : HeightOneSpectrum R) (M : Type*) [AddCommGroup M] [Module R M]
    (n : ℕ) := maximalIdeal (PrimeLocalRing P) ^ n • (⊤ : Submodule (PrimeLocalRing P) (Stalk P M))

private theorem exists_smul_eq_atPrime (P : HeightOneSpectrum R) (n : ℕ) (s : PrimeLocalRing P) :
    ∃ r : R, ∀ x : Stalk P M ⧸ StalkPower P M n, r • x = s • x := by
  have (k : Unit) : ((fun _ : Unit ↦ P.asIdeal) k).IsMaximal := P.isMaximal
  obtain ⟨r, hr⟩ := Localization.AtPrime.exists_mk_algebraMap_eq_of_isMaximal
    (fun _ : Unit ↦ P.asIdeal) (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ ↦ n)
    (fun _ ↦ Ideal.Quotient.mk _ s)
  refine ⟨r, fun x ↦ ?_⟩
  have hm : algebraMap R (PrimeLocalRing P) r - s ∈ maximalIdeal (PrimeLocalRing P) ^ n :=
    Ideal.Quotient.eq.mp (hr ())
  rw [← algebraMap_smul (PrimeLocalRing P) r, ← sub_eq_zero, ← sub_smul]
  exact isTorsionBySet_quotient_ideal_smul _ _ (x := x) (a := ⟨_, hm⟩)

private noncomputable def quotientSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Submodule R M} {X : ι → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
    (crt : (M ⧸ B) ≃ₗ[R] (∀ k, X k))
    (hscalar : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0)
    (i : ℕ) :
    {N : Submodule R (M ⧸ B) // N.cardQuot = i} ≃
      {N : ∀ k, Submodule R (X k) // ∏ k, (N k).cardQuot = i} :=
  (((piEquivOfScalarAction X hscalar).symm.trans (orderIsoMapComap crt.symm).toEquiv).subtypeEquiv
    fun N ↦ by
      -- The equivalence is a composition of the inverse product splitting and transport.
      change _ ↔ (((piEquivOfScalarAction X hscalar).symm N).map crt.symm.toLinearMap).cardQuot = i
      rw [piEquivOfScalarAction_symm_apply, cardQuot_map_equiv, cardQuot_pi]).symm

private noncomputable def localQuotientEquiv (P : HeightOneSpectrum R) (a : ℕ) :
    Submodule R (Stalk P M ⧸ StalkPower P M a) ≃
      {N : Submodule (PrimeLocalRing P) (Stalk P M) // StalkPower P M a ≤ N} :=
  (equivOfScalarAction (exists_smul_eq_atPrime (M := M) P a)).trans
    (comapMkQRelIso (StalkPower P M a)).toEquiv

private theorem cardQuot_localQuotientEquiv (P : HeightOneSpectrum R) (a : ℕ)
    (N : Submodule R (Stalk P M ⧸ StalkPower P M a)) :
    (localQuotientEquiv P a N).val.cardQuot = N.cardQuot := by
  -- The quotient correspondence takes the preimage under the quotient map after extending
  -- scalar stability. Both sides use the index of the underlying additive subgroup.
  change (((equivOfScalarAction (exists_smul_eq_atPrime (M := M) P a)) N).comap
    (StalkPower P M a).mkQ).cardQuot = N.cardQuot
  rw [cardQuot_comap_of_surjective (mkQ_surjective _), cardQuot, cardQuot,
    toAddSubgroup_equivOfScalarAction]

private theorem pairwise_isCoprime_pow {ι : Type*} (P : ι → HeightOneSpectrum R)
    (hP : Injective P) (a : ι → ℕ) : Pairwise (IsCoprime on fun k ↦ (P k).asIdeal ^ a k) :=
  fun k l hkl ↦ (P k).isCoprime_pow_of_ne (P l) (fun h ↦ hkl (hP h)) _ _

/-- For `(i) = ∏ k, P k ^ a k`, the Chinese remainder theorem splits `M ⧸ (i) • ⊤` into the
local quotients by the prime powers. -/
private noncomputable def crtEquiv {ι : Type*} [Fintype ι]
    (P : ι → HeightOneSpectrum R) (hP : Injective P) (a : ι → ℕ) {i : ℕ}
    (ha : ∏ k, (P k).asIdeal ^ a k = span {(i : R)}) :
    (M ⧸ (span {(i : R)} • ⊤ : Submodule R M)) ≃ₗ[R]
      (∀ k, Stalk (P k) M ⧸ StalkPower (P k) M (a k)) := by
  classical
  have hI := pairwise_isCoprime_pow P hP a
  have hinf : (⨅ k, (P k).asIdeal ^ a k) = span {(i : R)} := by
    rw [← ha]
    simpa only [Finset.mem_univ, iInf_pos] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime
        (s := Finset.univ) (hI.set_pairwise _)).symm
  exact (quotEquivOfEq _ _ (congrArg (fun J : Ideal R ↦ J • (⊤ : Submodule R M)) hinf.symm)).trans
    ((Ideal.quotientSMulTopEquivPiTensorProduct M _ hI).trans
      (LinearEquiv.piCongrRight fun k ↦ (P k).quotientTensorEquivAtPrime M (a k)))

/-- A Chinese remainder lift of a coordinate idempotent acts on the local quotients as the
projector onto that coordinate. -/
private theorem exists_smul_eq_ite {ι : Type*} [Finite ι] [DecidableEq ι]
    (P : ι → HeightOneSpectrum R) (hP : Injective P) (a : ι → ℕ) (k : ι) :
    ∃ r : R, ∀ l (x : Stalk (P l) M ⧸ StalkPower (P l) M (a l)),
      r • x = if l = k then x else 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal (pairwise_isCoprime_pow P hP a)
    fun l ↦ if l = k then (1 : R) else 0
  refine ⟨r, fun l x ↦ ?_⟩
  have hm := Ideal.mem_map_of_mem (algebraMap R (PrimeLocalRing (P l))) (hr l)
  rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal, map_sub] at hm
  have hz := isTorsionBySet_quotient_ideal_smul (Stalk (P l) M) _ (x := x) (a := ⟨_, hm⟩)
  rw [sub_smul, sub_eq_zero, algebraMap_smul, algebraMap_smul] at hz
  simpa [ite_smul] using hz

/-- For `(i) = ∏ k, P k ^ a k`, a local submodule whose index divides `i` contains the local
power `P k ^ a k • ⊤`. -/
private theorem stalkPower_le_of_cardQuot_dvd {ι : Type*} [Fintype ι]
    (P : ι → HeightOneSpectrum R) (hP : Injective P) (a : ι → ℕ) {i : ℕ}
    (ha : ∏ k, (P k).asIdeal ^ a k = span {(i : R)}) (k : ι)
    {N : Submodule (PrimeLocalRing (P k)) (Stalk (P k) M)} (hd : N.cardQuot ∣ i) :
    StalkPower (P k) M (a k) ≤ N := by
  have hm := HeightOneSpectrum.map_prod_prime_powers P a hP k
  rw [ha, Ideal.map_span, Set.image_singleton, map_natCast] at hm
  unfold StalkPower
  rw [← hm]
  exact N.span_natCast_smul_top_le_of_cardQuot_dvd hd

/-- Submodules of index `i` contain `(i) • ⊤`, so they correspond to the submodules of index
`i` of `M ⧸ (i) • ⊤`. -/
private noncomputable def quotientIndexEquiv (i : ℕ) :
    {N : Submodule R M // N.cardQuot = i} ≃
      {N : Submodule R (M ⧸ (span {(i : R)} • ⊤ : Submodule R M)) // N.cardQuot = i} :=
  (Equiv.subtypeSubtypeEquivSubtype (p := fun N : Submodule R M ↦ span {(i : R)} • ⊤ ≤ N)
    (q := fun N ↦ N.cardQuot = i) (fun {N} hN ↦
      N.span_natCast_smul_top_le_of_cardQuot_dvd (hN ▸ dvd_refl i))).symm.trans
    ((comapMkQRelIso _).toEquiv.subtypeEquiv
      (p := fun N ↦ N.cardQuot = i) (q := fun N ↦ N.val.cardQuot = i) fun N ↦ by
      exact (congrArg (· = i) (cardQuot_comap_of_surjective (mkQ_surjective _) N).symm).to_iff).symm

/-- Factorization of `(i)` and the Chinese remainder theorem identify the index-`i` fibre with
the tuples of local submodules whose indices multiply to `i`. -/
private noncomputable def indexEquivPi {ι : Type*} [Fintype ι]
    (P : ι → HeightOneSpectrum R) (hP : Injective P) (a : ι → ℕ)
    {i : ℕ} (ha : ∏ k, (P k).asIdeal ^ a k = span {(i : R)}) :
    {N : Submodule R M // N.cardQuot = i} ≃
      {N : ∀ k, Submodule (PrimeLocalRing (P k)) (Stalk (P k) M) //
        ∏ k, (N k).cardQuot = i} := by
  classical
  let X : ι → Type _ := fun k ↦ Stalk (P k) M ⧸ StalkPower (P k) M (a k)
  let singlePowers (k : ι) := StalkPower (P k) M (a k)
  let e (k : ι) : Submodule R (X k) ≃
      {N : Submodule (PrimeLocalRing (P k)) (Stalk (P k) M) // singlePowers k ≤ N} :=
    localQuotientEquiv (P k) (a k)
  have hcard (N : ∀ k, Submodule R (X k)) :
      (∏ k, (e k (N k)).val.cardQuot) = ∏ k, (N k).cardQuot :=
    Finset.prod_congr rfl fun k _ ↦ cardQuot_localQuotientEquiv (P k) (a k) (N k)
  let eLocal := (Equiv.piCongrRight e).subtypeEquiv
    (p := fun N ↦ ∏ k, (N k).cardQuot = i)
    (q := fun N ↦ ∏ k, (N k).val.cardQuot = i) fun N ↦
      (congrArg (· = i) (hcard N)).symm.to_iff
  let eSplit := quotientSplitEquiv (X := X) (crtEquiv P hP a ha) (exists_smul_eq_ite P hP a) i
  let ePi := (Equiv.subtypePiEquivPi (p := fun k N ↦ singlePowers k ≤ N)).symm.subtypeEquiv
    (p := fun N ↦ ∏ k, (N k).val.cardQuot = i)
    (q := fun N ↦ ∏ k, (N.val k).cardQuot = i) (fun _ ↦ Iff.rfl)
  exact (quotientIndexEquiv i).trans (eSplit.trans (eLocal.trans (ePi.trans
    (Equiv.subtypeSubtypeEquivSubtype
      (p := fun N : ∀ k, Submodule (PrimeLocalRing (P k)) (Stalk (P k) M) ↦
        ∀ k, singlePowers k ≤ N k) (q := fun N ↦ ∏ k, (N k).cardQuot = i)
      fun {N} hN k ↦ stalkPower_le_of_cardQuot_dvd P hP a ha k (N := N k)
        (hN ▸ Finset.dvd_prod_of_mem (fun l ↦ (N l).cardQuot) (Finset.mem_univ k))))))

private noncomputable abbrev multiplicityAt (J : Ideal R) (P : HeightOneSpectrum R) :=
  (Associates.mk P.asIdeal).count (Associates.mk J).factors

private theorem prime_power_eq_prod {J : Ideal R} (hJ : J ≠ 0)
    (S : Finset (HeightOneSpectrum R))
    (hS : ∀ P ∉ S, multiplicityAt J P = 0) :
    (∏ P : S, P.val.asIdeal ^ multiplicityAt J P.val) = J := by
  calc
    _ = ∏ P ∈ S, P.asIdeal ^ multiplicityAt J P := Finset.prod_coe_sort _ _
    _ = J := (finprod_eq_finsetProd_of_mulSupport_subset _ (by
      intro P hP
      by_contra hn
      exact hP (by simp [hS P hn]))).symm.trans
        (Ideal.finprod_heightOneSpectrum_factorization hJ)

private theorem multiplicityAt_prod {S : Finset (HeightOneSpectrum R)} (e : S → ℕ) (P : S) :
    multiplicityAt (∏ Q : S, Q.val.asIdeal ^ e Q) P.val = e P := by
  classical
  let e' (Q : HeightOneSpectrum R) := if h : Q ∈ S then e ⟨Q, h⟩ else 0
  have hS : (fun Q : HeightOneSpectrum R ↦ Q.asIdeal ^ e' Q).mulSupport ⊆ S := by
    intro Q hQ
    by_contra hn
    exact hQ (by simp [e', Finset.mem_coe.not.mp hn])
  have he := Ideal.count_finprod_asIdeal_pow (Set.Finite.subset S.finite_toSet hS) P.val
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ hS, ← Finset.prod_coe_sort] at he
  have h (Q : S) : e' Q.val = e Q := dite_eq_left Q.property
  simpa only [h] using he

/-- A local submodule of nonzero index has index the residue cardinality raised to the length of
its quotient. -/
private theorem cardQuot_eq_absNorm_pow_length
    {P : HeightOneSpectrum R} {N : Submodule (PrimeLocalRing P) (Stalk P M)}
    (hN : N.cardQuot ≠ 0) :
    N.cardQuot = absNorm P.asIdeal ^ (Module.length (PrimeLocalRing P) (Stalk P M ⧸ N)).toNat := by
  have := finite_quotient_of_cardQuot_ne_zero hN
  rw [cardQuot_apply, P.absNorm_eq_residueCard]
  exact natCard_eq_pow_length_toNat

/-- A product of prime powers over `S` is a nonzero ideal `J` supported on `S` exactly when its
exponents are the multiplicities of `J`. -/
private theorem prod_pow_eq_iff {S : Finset (HeightOneSpectrum R)} {J : Ideal R} (hJ : J ≠ 0)
    (hS : ∀ P ∉ S, multiplicityAt J P = 0) (e : S → ℕ) :
    ∏ P : S, P.val.asIdeal ^ e P = J ↔ ∀ P, e P = multiplicityAt J P.val := by
  refine ⟨fun h P ↦ by rw [← h, multiplicityAt_prod], fun h ↦ ?_⟩
  rw [← prime_power_eq_prod hJ S hS]
  exact Finset.prod_congr rfl fun P _ ↦ by rw [h P]

/-- The nonzero ideal whose multiplicity at each `P ∈ S` is the length of the `P`-th local
quotient. -/
private noncomputable def lengthIdeal {S : Finset (HeightOneSpectrum R)}
    (N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M)) : (Ideal R)⁰ :=
  ⟨∏ P : S, P.val.asIdeal ^ (Module.length (PrimeLocalRing P.val) (Stalk P.val M ⧸ N P)).toNat,
    mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero _
      P.val.ne_bot)⟩

private theorem absNorm_lengthIdeal
    {S : Finset (HeightOneSpectrum R)}
    {N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M)}
    (hN : ∀ P, (N P).cardQuot ≠ 0) :
    absNorm (lengthIdeal N : Ideal R) = ∏ P, (N P).cardQuot := by
  simp only [lengthIdeal, map_prod, map_pow, cardQuot_eq_absNorm_pow_length (hN _)]

/-- Ideal-fibre characterization: for tuples of nonzero index, `lengthIdeal N = J` exactly when
each local index is the residue cardinality raised to the multiplicity of `J`. -/
private theorem lengthIdeal_eq_iff [Ring.HasFiniteQuotients R]
    {S : Finset (HeightOneSpectrum R)}
    {N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M)}
    (hN : ∀ P, (N P).cardQuot ≠ 0) {J : (Ideal R)⁰}
    (hS : ∀ P ∉ S, multiplicityAt (J : Ideal R) P = 0) :
    lengthIdeal N = J ↔
      ∀ P, (N P).cardQuot = absNorm P.val.asIdeal ^ multiplicityAt (J : Ideal R) P.val := by
  -- `lengthIdeal N` is definitionally the product of prime powers, so `Subtype.ext_iff` exposes
  -- that product for `prod_pow_eq_iff`.
  rw [Subtype.ext_iff, lengthIdeal,
    prod_pow_eq_iff (mem_nonZeroDivisors_iff_ne_zero.mp J.property) hS]
  exact forall_congr' fun P ↦ by
    rw [cardQuot_eq_absNorm_pow_length (hN P)]
    exact (Nat.pow_right_injective P.val.one_lt_absNorm).eq_iff.symm

/-- Group local tuples by the ideal whose prime multiplicities are their quotient lengths. -/
private noncomputable def localFiberEquiv
    [Ring.HasFiniteQuotients R]
    {S : Finset (HeightOneSpectrum R)} (i : ℕ) (hi : i ≠ 0)
    (hS : ∀ J : (Ideal R)⁰, absNorm (J : Ideal R) = i →
      ∀ P ∉ S, multiplicityAt (J : Ideal R) P = 0) :
    {N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
      ∏ P, (N P).cardQuot = i} ≃
    Σ J : {J : (Ideal R)⁰ // absNorm (J : Ideal R) = i}, ∀ P : S,
      {N : Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
        N.cardQuot = absNorm P.val.asIdeal ^ multiplicityAt (J.val : Ideal R) P.val} := by
  classical
  let q (P : S) := absNorm P.val.asIdeal
  let A := {N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
    ∀ P, (N P).cardQuot ≠ 0}
  let f (N : A) : (Ideal R)⁰ := lengthIdeal N.val
  have hnonzero (J : {J : (Ideal R)⁰ // absNorm (J : Ideal R) = i})
      (N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M))
      (hN : ∀ P, (N P).cardQuot = q P ^ multiplicityAt (J.val : Ideal R) P.val) :
      ∀ P, (N P).cardQuot ≠ 0 := fun P ↦ by
    rw [hN]
    exact pow_ne_zero _ (zero_lt_one.trans P.val.one_lt_absNorm).ne'
  have hlocal (N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M))
      (h : ∏ P, (N P).cardQuot = i) :
      ∀ P, (N P).cardQuot ≠ 0 :=
    fun P ↦ Finset.prod_ne_zero_iff.mp (h.symm ▸ hi) P (Finset.mem_univ P)
  let e := (Equiv.subtypeSubtypeEquivSubtype (p := fun N ↦ ∀ P, (N P).cardQuot ≠ 0)
    (q := fun N ↦ ∏ P, (N P).cardQuot = i) (fun {N} h ↦ hlocal N h)).symm
  let g := (Equiv.sigmaSubtypeFiberEquivSubtype f
    (p := fun N ↦ ∏ P, (N.val P).cardQuot = i) (q := fun J ↦ absNorm (J : Ideal R) = i)
    (fun N ↦ by rw [absNorm_lengthIdeal N.property])).symm
  refine e.trans (g.trans (Equiv.sigmaCongrRight fun J ↦ ?_))
  let t (P : S) (N : Submodule (PrimeLocalRing P.val) (Stalk P.val M)) :=
    N.cardQuot = q P ^ multiplicityAt (J.val : Ideal R) P.val
  exact (Equiv.subtypeEquivRight fun N ↦ lengthIdeal_eq_iff N.property (hS J.val J.property)).trans
    ((Equiv.subtypeSubtypeEquivSubtype
      (q := fun N : ∀ P : S, Submodule (PrimeLocalRing P.val) (Stalk P.val M) ↦
        ∀ P, t P (N P)) (fun {N} ↦ hnonzero J N)).trans
      (Equiv.subtypePiEquivPi (p := t)))

private theorem multiplicityAt_eq_zero_of_notMem {J : Ideal R} (hJ : J ≠ 0)
    {P : HeightOneSpectrum R} (hP : P ∉ (Ideal.finite_factors hJ).toFinset) :
    multiplicityAt J P = 0 := by
  by_contra hne
  exact hP ((Ideal.finite_factors hJ).mem_toFinset.mpr
    ((Associates.count_ne_zero_iff_dvd hJ P.irreducible).mp hne))

private theorem finprod_gaussian_eq_prod (J : Ideal R) (j : ℕ)
    (S : Finset (HeightOneSpectrum R)) (hS : ∀ P ∉ S, multiplicityAt J P = 0) :
    (∏ᶠ P : HeightOneSpectrum R,
      gaussianBinomial (absNorm P.asIdeal) (multiplicityAt J P + j) j) =
      ∏ P : S, gaussianBinomial (absNorm P.val.asIdeal) (multiplicityAt J P.val + j) j := by
  rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := S) (by
    intro P hP
    by_contra hn
    simp [Function.mem_mulSupport, hS P hn, gaussianBinomial_self] at hP)]
  exact (Finset.prod_coe_sort _ _).symm

private theorem finite_local_index [Module.Finite R M] [Module.Flat R M]
    [Ring.HasFiniteQuotients R] (P : HeightOneSpectrum R) (e : ℕ) :
    Finite {N : Submodule (PrimeLocalRing P) (Stalk P M) //
      N.cardQuot = Nat.card (ResidueField (PrimeLocalRing P)) ^ e} := by
  have := P.finite_residueField
  have : Module.Free (PrimeLocalRing P) (Stalk P M) := Module.free_of_flat_of_isLocalRing
  let b := finBasisOfFinrankEq (PrimeLocalRing P) (Stalk P M)
    (TensorProduct.isBaseChange R M (PrimeLocalRing P)).finrank_eq
  have := IsDiscreteValuationRing.finite_submodule_pi_cardQuot_eq (PrimeLocalRing P) (finrank R M) e
  exact Finite.of_equiv _ (subtypeCardQuotEquiv b.equivFun _).symm

end Dedekind

/-- The number of submodules of positive index `i` in a finite flat module of rank `j + 1`
is a sum over the nonzero ideals of norm `i`. A prime of norm `q` with multiplicity `e` in
such an ideal contributes the Gaussian binomial `[e + j, j]_q`. -/
theorem card_submodule_cardQuot_eq_sum_gaussianBinomial_of_isDedekindDomain
    {R : Type*} [CommRing R] [IsDedekindDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Flat R M] {i j : ℕ} (hi : i ≠ 0) (hM : finrank R M = j + 1) :
    Nat.card {N : Submodule R M // N.cardQuot = i} =
      ∑ J ∈ ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := R) i).preimage
        (f := fun J : (Ideal R)⁰ ↦ (J : Ideal R)) Subtype.val_injective.injOn).toFinset,
        ∏ᶠ P : HeightOneSpectrum R, gaussianBinomial (absNorm P.asIdeal)
          ((Associates.mk P.asIdeal).count (Associates.mk (J : Ideal R)).factors + j) j := by
  classical
  let I : Ideal R := span {(i : R)}
  have hI : I ≠ 0 := fun h ↦ hi (Nat.cast_eq_zero.mp
    ((Ideal.span_singleton_eq_bot (x := (i : R))).mp (h.trans Ideal.zero_eq_bot)))
  let S := (Ideal.finite_factors hI).toFinset
  have hS (P : HeightOneSpectrum R) (hP : P ∉ S) : multiplicityAt I P = 0 :=
    multiplicityAt_eq_zero_of_notMem hI hP
  let ideals : Finset ((Ideal R)⁰) :=
    ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := R) i).preimage
      (f := fun J : (Ideal R)⁰ ↦ (J : Ideal R)) Subtype.val_injective.injOn).toFinset
  have hmem (J : (Ideal R)⁰) : J ∈ ideals ↔ absNorm (J : Ideal R) = i := by
    simp only [ideals, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq]
  have hJS (J : (Ideal R)⁰) (hJ : absNorm (J : Ideal R) = i)
      (P : HeightOneSpectrum R) (hP : P ∉ S) : multiplicityAt (J : Ideal R) P = 0 := by
    have hle : I ≤ (J : Ideal R) := (Ideal.span_singleton_le_iff_mem _).mpr
      (hJ ▸ Ideal.absNorm_mem (J : Ideal R))
    have hc := Associates.count_le_count_of_le (Associates.mk_ne_zero.mpr hI)
      P.associates_irreducible (Associates.mk_le_mk_iff_dvd.mpr (Ideal.dvd_iff_le.mpr hle))
    exact Nat.eq_zero_of_le_zero (hc.trans (hS P hP).le)
  let global := indexEquivPi (M := M) (fun P : S ↦ P.val) Subtype.val_injective
    (fun P ↦ multiplicityAt I P.val) (prime_power_eq_prod hI S hS)
  let fiber := localFiberEquiv (M := M) i hi hJS
  let c := Equiv.subtypeEquivRight hmem
  let localCount (J : (Ideal R)⁰) (P : S) :=
    {N : Submodule (PrimeLocalRing P.val) (Stalk P.val M) //
      N.cardQuot = absNorm P.val.asIdeal ^ multiplicityAt (J : Ideal R) P.val}
  have hFinite (J : (Ideal R)⁰) (P : S) : Finite (localCount J P) := by
    unfold localCount
    rw [P.val.absNorm_eq_residueCard]
    exact finite_local_index P.val _
  have (J : ideals) : Finite (∀ P : S, localCount J.val P) := by
    have (P : S) := hFinite J.val P
    infer_instance
  let e := Equiv.sigmaCongrLeft
    (β := fun J : ideals ↦ ∀ P : S, localCount J.val P) c.symm
  rw [Nat.card_congr (global.trans (fiber.trans e)), Nat.card_sigma]
  rw [Finset.sum_coe_sort (f := fun J ↦ Nat.card (∀ P : S, localCount J P))]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [Nat.card_pi, finprod_gaussian_eq_prod _ _ S (hJS J ((hmem J).mp hJ))]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have := P.val.finite_residueField
  have : Module.Free (PrimeLocalRing P.val) (Stalk P.val M) := Module.free_of_flat_of_isLocalRing
  unfold localCount
  rw [P.val.absNorm_eq_residueCard]
  exact IsDiscreteValuationRing.card_submodule_cardQuot_eq_gaussianBinomial
    ((TensorProduct.isBaseChange R M (PrimeLocalRing P.val)).finrank_eq.trans hM) _

/-- The product of the rank-`j + 1` Gaussian factors of a nonzero ideal is bounded by
its norm to the power `j + 1`. -/
theorem _root_.Ideal.finprod_gaussianBinomial_le_absNorm_pow
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (J : Ideal R) (hJ : J ≠ 0) (j : ℕ) :
    (∏ᶠ P : HeightOneSpectrum R,
      gaussianBinomial (absNorm P.asIdeal)
        ((Associates.mk P.asIdeal).count (Associates.mk J).factors + j) j) ≤
      absNorm J ^ (j + 1) := by
  classical
  let S := (Ideal.finite_factors hJ).toFinset
  have hS (P : HeightOneSpectrum R) (hP : P ∉ S) : multiplicityAt J P = 0 :=
    multiplicityAt_eq_zero_of_notMem hJ hP
  have hnorm : absNorm J = ∏ P : S, absNorm P.val.asIdeal ^ multiplicityAt J P.val := by
    calc
      absNorm J = absNorm (∏ P : S, P.val.asIdeal ^ multiplicityAt J P.val) :=
        congrArg (fun I : Ideal R ↦ absNorm I) (prime_power_eq_prod hJ S hS).symm
      _ = _ := by simp only [map_prod, map_pow]
  rw [finprod_gaussian_eq_prod _ _ S hS, hnorm, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun P _ ↦ ?_
  rw [← pow_mul]
  exact gaussianBinomial_add_le_pow P.val.one_lt_absNorm _ _

end TauCeti
