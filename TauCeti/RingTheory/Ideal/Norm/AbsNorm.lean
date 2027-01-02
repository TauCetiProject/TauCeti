/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Int
import TauCeti.Algebra.CharZero.ModuleFinite
import TauCeti.LinearAlgebra.Pi
import TauCeti.Data.Int.Cast.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.RingTheory.Ideal.Operations
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# The absolute ideal norm under ring isomorphisms, prime factorizations, and congruences

Identifying two rings along an isomorphism identifies their ideals, and the absolute norm is
insensitive to that identification. In a Dedekind domain with finite quotients, the absolute
norm of a nonzero ideal stays nonzero when cast into characteristic zero. A proper ideal
contains no natural number prime to its absolute norm, and for any nonzero ideal of a Dedekind
domain its absolute norm factors as the product over all height-one primes of the residue
cardinality raised to the prime multiplicity. In a Dedekind domain that is infinite and finite
over `ℤ`, each prime factor of an ideal lies over a prime factor `p` of its absolute norm, with
multiplicity at most the exponent of `p` in the norm. An ideal of prime absolute norm `p` is a
maximal ideal over `p` with residue field `𝔽_p`, and modulo it every element is congruent to an
integer multiple of any element outside it. Over `ℤ` itself, the absolute norm of the ideal `(n)`
is `|n|`.

The cardinality of the quotient of a submodule `p` by a submodule `N` of `p` is the index of the
image of `N` in `p`, as additive subgroups of the ambient module.
A submodule with finite quotient has nonzero index, and the index of the image of a submodule
under an injective linear map is its index times the index of the range; in particular a linear
equivalence preserves the index. Preimages under a surjective linear map keep the index, so a
linear equivalence matches the submodules of a given index. A left ideal contains its index, and
a ring isomorphism preserves the index of an ideal. Submodules of index `i` contain the multiples
of `i`, so counting them reduces to a quotient. Indices multiply in finite products, so when the
coordinate projections of a finite product are scalar actions, the submodules of index `i` are the
families of coordinate submodules with indices multiplying to `i`. The norm of a height-one prime
is the size of the residue field of its localisation. Mathlib's `Ideal.one_lt_absNorm` shows that
the norm of any nonzero proper ideal in a Dedekind domain with finite quotients exceeds one. The
nonzero ideals of a given norm form a named finite set.

In a Dedekind domain that is free of finite rank over `ℤ`, congruent elements whose norms
have nonnegative product generate principal ideals with congruent absolute norms.

In a torsion-free module, the multiples of `a • s` have index `#(R ⧸ (a))` in the multiples of a
nonzero `s`, so the index `Submodule.cardQuot` is multiplicative along this chain.

## Main results

* `Submodule.cardQuot_eq_relIndex_map_subtype`: for a submodule `N` of a submodule `p`,
  `#(p ⧸ N)` is the index of the image of `N` in `p`.
* `Submodule.cardQuot_comap_subtype`: the restriction of `N` to `p` has index the index of `N`
  in `p`.
* `Submodule.cardQuot_ne_zero`: a submodule with finite quotient has nonzero index.
* `Submodule.finite_quotient_of_cardQuot_ne_zero`: conversely, a submodule with nonzero index has
  finite quotient.
* `Submodule.enatCard_quotient_eq_cardQuot`: the quotient by a submodule of nonzero index has
  `ℕ∞`-cardinality its index.
* `Submodule.cardQuot_map_of_injective`: for an injective linear map `f`,
  `#(N ⧸ f P) = #(M ⧸ P) * #(N ⧸ range f)`.
* `Submodule.cardQuot_map_equiv`: a linear equivalence preserves the index of a submodule.
* `Submodule.cardQuot_span_singleton_map_equiv`: in particular it preserves the index of a cyclic
  submodule, `#(N ⧸ R ∙ e x) = #(M ⧸ R ∙ x)`.
* `Submodule.cardQuot_comap_of_surjective`: preimages under a surjective semilinear map keep the
  index.
* `Submodule.subtypeCardQuotEquiv`: a linear equivalence matches the submodules of a given index,
  by images (`Submodule.coe_subtypeCardQuotEquiv_apply`) and preimages
  (`Submodule.coe_subtypeCardQuotEquiv_symm_apply`).
* `Submodule.span_natCast_smul_top_le_of_cardQuot_dvd`: a submodule contains the multiples of any
  natural number divisible by its index.
* `Submodule.subtypeCardQuotQuotientEquiv`: submodules of index `i` correspond to submodules of
  index `i` in the quotient by the multiples of `i`.
* `Submodule.finite_submodule_cardQuot_eq`: there are finitely many submodules of index `i` in a
  finitely generated module when the base ring modulo `i` is finite.
* `Submodule.cardQuot_pi`: the index of a product of submodules is the product of their indices.
* `Submodule.subtypeCardQuotPiEquiv`: through a linear equivalence with a finite product whose
  coordinate projections are scalar actions, submodules of index `i` correspond to families of
  coordinate submodules whose indices multiply to `i`.
* `Submodule.natCast_cardQuot_mem`: a left ideal of finite index contains its index.
* `Ideal.cardQuot_map_of_ringEquiv`: a ring isomorphism preserves the index of an ideal.
* `Ideal.absNorm_comap_of_ringEquiv`, `Ideal.absNorm_map_of_ringEquiv`, `Ideal.absNorm_smul`: the
  absolute norm of an ideal is unchanged by transporting it along a ring isomorphism, in either
  direction, or by the pointwise action of a group of ring automorphisms.
* `Ideal.span_absNorm_eq_self_of_ringEquiv`: in any ring isomorphic to `ℤ`, every ideal is
  generated by its absolute norm.
* `Ideal.absNorm_map_of_ringEquiv_eq_natCard`: the absolute norm of an ideal transported from an
  arbitrary commutative ring is the cardinality of the original quotient.
* `Ideal.absNorm_ne_zero_of_mem_factors`: a prime factor of an ideal with finite quotient has
  nonzero absolute norm.
* `Ideal.natCast_absNorm_ne_zero`, `IsDedekindDomain.HeightOneSpectrum.natCast_absNorm_ne_zero`:
  in a Dedekind domain with finite quotients, the absolute norm of a nonzero ideal, in particular
  of a height-one prime, stays nonzero when cast into characteristic zero.
* `Ideal.notMem_of_absNorm_span_singleton_lt`: a nonzero element does not lie in an ideal of norm
  greater than that of the ideal it generates.
* `Ideal.natCast_notMem_of_coprime_absNorm`, `Ideal.natCast_quotient_ne_zero`,
  `Ideal.ne_zero_of_coprime_absNorm`: a natural number prime to the absolute norm of a proper ideal
  does not lie in it, is nonzero in the quotient, and is not `0`.
* `IsDedekindDomain.HeightOneSpectrum.coprime_absNorm_sub_one_of_natCast_mem`: a rational prime in
  a height-one prime `P` is prime to `N P - 1`.
* `Finset.disjoint_setOf_natCast_mem_of_coprime_prod_absNorm`: prime support whose norm product
  is coprime to a natural number is disjoint from the primes containing that number.
* `Ideal.finprod_pow_count_eq_absNorm`: for a nonzero ideal `J` of a Dedekind domain `R`, the
  absolute norm equals `∏ᶠ v, (#(R ⧸ v)) ^ count v J`.
* `Ideal.hasFiniteMulSupport_pow_count`: for a nonzero ideal `J`, every family `v ↦ f v ^ count v J`
  has finite multiplicative support.
* `Ideal.exists_mem_primesOverFinset_of_mem_normalizedFactors`,
  `Nat.Prime.count_normalizedFactors_le_factorization`: in a Dedekind domain that is infinite and
  finite over `ℤ`, a prime factor of an ideal `I` lies over a prime factor `p` of the norm of `I`,
  with multiplicity at most the exponent of `p` in the norm.
* `Ideal.mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow`,
  `Ideal.sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq`: for a rational prime `p`,
  if `absNorm I ∣ p ^ a`, the prime factors of `I` lie over `p`; if `absNorm I = p ^ a`, then
  `∑_{P ∣ p} f(P) · v_P(I) = a`.
* `Ideal.ne_bot_of_prime_absNorm`, `Ideal.isMaximal_of_prime_absNorm`,
  `Ideal.liesOver_span_absNorm_of_prime`, `Ideal.inertiaDeg_int_eq_one_of_prime_absNorm`: in a
  Dedekind domain, an ideal of prime absolute norm `p` is a nonzero maximal ideal over `p` of
  residue degree one over `ℤ`.
* `Ideal.charP_residueField_of_prime_absNorm`: its residue field has characteristic `p`.
* `Ideal.nonempty_ringEquiv_zmod_of_absNorm_eq`,
  `Ideal.isSquare_quotientMk_intCast_iff_of_absNorm_eq`: the residue ring of an ideal of prime
  absolute norm `p` is `ZMod p`, so an integer is a square modulo the ideal exactly when it is a
  square modulo `p`.
* `IsDedekindDomain.HeightOneSpectrum.absNorm_eq_natCard_residueField`: the norm of a
  height-one prime is the cardinality of the residue field of its localisation.
* `IsDedekindDomain.HeightOneSpectrum.finite_residueField`: this residue field is finite over a
  Dedekind domain with finite quotients.
* `TauCeti.finprod_mem_absNorm_pos`: the product of the norms of the height-one primes in any
  set, cast into a strict ordered semiring, is positive.
* `Ideal.absNormFiber`: the finite set of nonzero ideals of a given norm in a Dedekind domain with
  finite quotients, with membership `Ideal.mem_absNormFiber` and set coercion
  `Ideal.coe_absNormFiber`. The fibre at zero is empty and the fibre at one contains the unit ideal.
* `Int.absNorm_span_singleton`, `Int.absNorm_le_natAbs_of_dvd_span_singleton`: the absolute norm
  of the ideal `(n)` of `ℤ` is `|n|`, and that of an ideal dividing `(n)`, for `n ≠ 0`, is at most
  `|n|`.
* `Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem`: congruent elements whose norms have
  nonnegative product generate ideals with absolute norms congruent modulo `m`.
* `Submodule.cardQuot_span_singleton_smul`: `#(M ⧸ R • (a • s)) = #(R ⧸ (a)) * #(M ⧸ R • s)` for
  `s ≠ 0` in a torsion-free module `M`.
* `Submodule.cardQuot_eq_index`: `S.cardQuot` is the index of `S.toAddSubgroup`.
-/

public section

namespace Submodule

/-- The quotient cardinality `Submodule.cardQuot` of a submodule equals the index of its underlying
additive subgroup. -/
theorem cardQuot_eq_index {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) : S.cardQuot = S.toAddSubgroup.index :=
  -- `Submodule.cardQuot` is defined as `S.toAddSubgroup.index`.
  rfl

/-- The cardinality of the quotient of `p` by a submodule `N` of `p` is the index of the image of
`N` in `p`, as additive subgroups of the ambient module. -/
theorem cardQuot_eq_relIndex_map_subtype {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : Submodule R M) (N : Submodule R p) :
    N.cardQuot = (N.map p.subtype).toAddSubgroup.relIndex p.toAddSubgroup := by
  have hp : (⊤ : AddSubgroup p).map (p.subtype : p →+ M) = p.toAddSubgroup := by
    rw [← AddMonoidHom.range_eq_map]
    ext x
    simp
  rw [cardQuot, ← AddSubgroup.relIndex_top_right, map_toAddSubgroup, ← hp,
    AddSubgroup.relIndex_map_map_of_injective _ _ p.injective_subtype]

/-- The cardinality of the quotient of `p` by the restriction of `N` to `p` is the index of `N`
in `p`, as additive subgroups of the ambient module. -/
theorem cardQuot_comap_subtype {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p N : Submodule R M) :
    (N.comap p.subtype).cardQuot = N.toAddSubgroup.relIndex p.toAddSubgroup := by
  rw [cardQuot_eq_relIndex_map_subtype, map_comap_subtype,
    ← AddSubgroup.inf_relIndex_right N.toAddSubgroup]
  congr 1
  ext x
  simp [and_comm]

/-- A submodule with finite quotient has nonzero index. -/
theorem cardQuot_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) [Finite (M ⧸ S)] : S.cardQuot ≠ 0 := by
  rw [cardQuot_apply]
  exact Nat.card_pos.ne'

/-- A submodule with nonzero index has finite quotient. -/
theorem finite_quotient_of_cardQuot_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S.cardQuot ≠ 0) : Finite (M ⧸ S) :=
  Nat.finite_of_card_ne_zero (by rwa [← cardQuot_apply])

/-- A submodule of nonzero index `S.cardQuot` has a quotient of `ℕ∞`-cardinality `S.cardQuot`.
The hypothesis is needed: for an infinite quotient `S.cardQuot = 0` but the quotient has
`ℕ∞`-cardinality `⊤`. -/
theorem enatCard_quotient_eq_cardQuot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (hS : S.cardQuot ≠ 0) : ENat.card (M ⧸ S) = S.cardQuot := by
  have := finite_quotient_of_cardQuot_ne_zero hS
  rw [ENat.card_eq_coe_natCard, cardQuot_apply]

/-- **The index of an injective image**: for an injective linear map `f : M → N`, the index of
`f P` in `N` is the index of `P` in `M` times the index of the range of `f`. Both sides are `0`
when an index is infinite. -/
theorem cardQuot_map_of_injective {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Injective f)
    (P : Submodule R M) : (P.map f).cardQuot = P.cardQuot * (LinearMap.range f).cardQuot := by
  rw [cardQuot, cardQuot, cardQuot, map_toAddSubgroup, LinearMap.range_toAddSubgroup]
  exact AddSubgroup.index_map_of_injective _ hf

/-- **The index is invariant under linear equivalences**: the image of `P` under a linear
equivalence `e : M ≃ N` has the same index in `N` as `P` has in `M`. -/
@[simp]
theorem cardQuot_map_equiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (P : Submodule R M) :
    (P.map (e : M →ₗ[R] N)).cardQuot = P.cardQuot := by
  rw [cardQuot_map_of_injective e.injective, LinearEquiv.range, cardQuot_top, mul_one]

/-- A linear equivalence `e` preserves the index of the cyclic submodule generated by `x`:
`R ∙ e x` has the same index as `R ∙ x`. -/
@[simp]
theorem cardQuot_span_singleton_map_equiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (x : M) :
    (span R {e x}).cardQuot = (span R {x}).cardQuot := by
  rw [← cardQuot_map_equiv e, map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap]

/-- Pulling a submodule back along a surjective semilinear map preserves its index. Adapted from
`cardQuot_comap_of_surjective` in `src/New/Spanning/RemainingTerms/Discriminants.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem cardQuot_comap_of_surjective {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (hf : Function.Surjective f) (P : Submodule S N) : (P.comap f).cardQuot = P.cardQuot := by
  rw [cardQuot_eq_index, cardQuot_eq_index]
  -- The additive subgroup underlying the preimage is the preimage of the underlying subgroup.
  have h_eq : (P.comap f).toAddSubgroup = P.toAddSubgroup.comap f.toAddMonoidHom := by
    ext x
    exact mem_comap
  rw [h_eq]
  exact P.toAddSubgroup.index_comap_of_surjective hf

/-- A linear equivalence `M ≃ N` matches the submodules of `M` of index `n` with those of `N`,
by taking images. -/
noncomputable def subtypeCardQuotEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ) :
    {P : Submodule R M // P.cardQuot = n} ≃ {P : Submodule R N // P.cardQuot = n} :=
  (orderIsoMapComap e).toEquiv.subtypeEquiv fun P ↦ by
    rw [RelIso.coe_fn_toEquiv, orderIsoMapComap_apply, cardQuot_map_equiv]

@[simp]
theorem coe_subtypeCardQuotEquiv_apply {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ)
    (P : {P : Submodule R M // P.cardQuot = n}) :
    (subtypeCardQuotEquiv e n P : Submodule R N) = P.val.map (e : M →ₗ[R] N) :=
  by
  simp [subtypeCardQuotEquiv]

@[simp]
theorem coe_subtypeCardQuotEquiv_symm_apply {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (n : ℕ)
    (P : {P : Submodule R N // P.cardQuot = n}) :
    ((subtypeCardQuotEquiv e n).symm P : Submodule R M) = P.val.comap (e : M →ₗ[R] N) :=
  by
  simp [subtypeCardQuotEquiv]

/-- The multiples of a natural number divisible by the index of a submodule lie in it. -/
theorem span_natCast_smul_top_le_of_cardQuot_dvd {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (N : Submodule R M) {i : ℕ} (hN : N.cardQuot ∣ i) :
    Ideal.span {(i : R)} • (⊤ : Submodule R M) ≤ N := by
  obtain ⟨k, hk⟩ := hN
  refine span_smul_le_iff.mpr fun r hr x _ ↦ ?_
  rw [Set.mem_singleton_iff.mp hr, Nat.cast_smul_eq_nsmul, hk, mul_nsmul]
  exact N.toAddSubgroup.nsmul_mem (N.toAddSubgroup.nsmul_index_mem x) k

/-- Submodules of index `i` contain `(i) • ⊤`, so they correspond to the submodules of index
`i` of `M ⧸ (i) • ⊤`. -/
noncomputable def subtypeCardQuotQuotientEquiv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (i : ℕ) :
    {N : Submodule R M // N.cardQuot = i} ≃
      {N : Submodule R (M ⧸ (Ideal.span {(i : R)} • ⊤ : Submodule R M)) // N.cardQuot = i} :=
  (Equiv.subtypeSubtypeEquivSubtype (p := fun N : Submodule R M ↦ Ideal.span {(i : R)} • ⊤ ≤ N)
    (q := fun N ↦ N.cardQuot = i) (fun {N} hN ↦
      N.span_natCast_smul_top_le_of_cardQuot_dvd (hN ▸ dvd_refl i))).symm.trans
    ((comapMkQRelIso _).toEquiv.subtypeEquiv
      (p := fun N ↦ N.cardQuot = i) (q := fun N ↦ N.val.cardQuot = i) fun N ↦ by
      exact (congrArg (· = i) (cardQuot_comap_of_surjective (mkQ_surjective _) N).symm).to_iff).symm

/-- The correspondence sends a submodule to its image under the quotient map. -/
@[simp]
theorem coe_subtypeCardQuotQuotientEquiv_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (i : ℕ) (N : {N : Submodule R M // N.cardQuot = i}) :
    (subtypeCardQuotQuotientEquiv i N).val =
      N.val.map (Ideal.span {(i : R)} • (⊤ : Submodule R M)).mkQ :=
  (rfl)

/-- The inverse correspondence takes the preimage under the quotient map. -/
@[simp]
theorem coe_subtypeCardQuotQuotientEquiv_symm_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (i : ℕ)
    (N : {N : Submodule R (M ⧸ (Ideal.span {(i : R)} • ⊤ : Submodule R M)) // N.cardQuot = i}) :
    ((subtypeCardQuotQuotientEquiv i).symm N).val =
      N.val.comap (Ideal.span {(i : R)} • (⊤ : Submodule R M)).mkQ :=
  (rfl)

/-- A finitely generated module has finitely many submodules of index `i` whenever the
base ring modulo `i` is finite. -/
theorem finite_submodule_cardQuot_eq {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (i : ℕ) [Finite (R ⧸ Ideal.span {(i : R)})] :
    Finite {N : Submodule R M // N.cardQuot = i} := by
  let B : Submodule R M := Ideal.span {(i : R)} • ⊤
  have : Finite (M ⧸ B) := Module.finite_of_finite (R ⧸ Ideal.span {(i : R)})
  exact Finite.of_equiv _ (subtypeCardQuotQuotientEquiv (R := R) (M := M) i).symm

/-- The index of a product of submodules of a finite dependent family is the product of
their indices. -/
theorem cardQuot_pi {R : Type*} [Ring R] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)]
    (N : ∀ k, Submodule R (X k)) :
    (Submodule.pi Set.univ N).cardQuot = ∏ k, (N k).cardQuot := by
  classical
  simp_rw [cardQuot_apply, ← Nat.card_pi]
  -- Restricting scalars to `ℤ` preserves the underlying quotients and lets us use `quotientPi`.
  exact Nat.card_congr (Submodule.quotientPi (fun k ↦ (N k).restrictScalars ℤ)).toEquiv

/-- Through a linear equivalence `e : M ≃ ∀ k, X k` with a finite product whose coordinate
projections are scalar actions (`Submodule.piEquivOfScalarAction`), the submodules of index `i`
correspond to the families of coordinate submodules whose indices multiply to `i`. -/
noncomputable def subtypeCardQuotPiEquiv {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ k, AddCommGroup (X k)]
    [∀ k, Module R (X k)] (e : M ≃ₗ[R] ∀ k, X k)
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0) (i : ℕ) :
    {N : Submodule R M // N.cardQuot = i} ≃
      {N : ∀ k, Submodule R (X k) // ∏ k, (N k).cardQuot = i} :=
  (((piEquivOfScalarAction X h).symm.trans (orderIsoMapComap e.symm).toEquiv).subtypeEquiv
    fun N ↦ by
      -- `orderIsoMapComap` is the image map, so the composite is the image of a product.
      change _ ↔ (((piEquivOfScalarAction X h).symm N).map e.symm.toLinearMap).cardQuot = i
      rw [piEquivOfScalarAction_symm_apply, cardQuot_map_equiv, cardQuot_pi]).symm

/-- The family of coordinate submodules of a submodule `N`: the preimages under each coordinate
inclusion of the transport of `N` along `e`. -/
@[simp]
theorem coe_subtypeCardQuotPiEquiv_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ k, AddCommGroup (X k)]
    [∀ k, Module R (X k)] (e : M ≃ₗ[R] ∀ k, X k)
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0) (i : ℕ)
    (N : {N : Submodule R M // N.cardQuot = i}) (k : ι) :
    (subtypeCardQuotPiEquiv e h i N).val k =
      (N.val.comap e.symm.toLinearMap).comap (LinearMap.single R X k) := by
  simp [subtypeCardQuotPiEquiv]

/-- The inverse correspondence takes the product of the coordinate submodules back along `e`. -/
@[simp]
theorem coe_subtypeCardQuotPiEquiv_symm_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ k, AddCommGroup (X k)] [∀ k, Module R (X k)] (e : M ≃ₗ[R] ∀ k, X k)
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0) (i : ℕ)
    (N : {N : ∀ k, Submodule R (X k) // ∏ k, (N k).cardQuot = i}) :
    ((subtypeCardQuotPiEquiv e h i).symm N).val =
      (Submodule.pi Set.univ N.val).map e.symm.toLinearMap := by
  simp [subtypeCardQuotPiEquiv]

/-- A left ideal contains its index (which is `0` if the index is infinite). -/
theorem natCast_cardQuot_mem {R : Type*} [Ring R] (I : Submodule R R) : (I.cardQuot : R) ∈ I := by
  have h := I.toAddSubgroup.nsmul_index_mem 1
  rwa [nsmul_eq_mul, mul_one, ← cardQuot] at h

end Submodule

namespace Ideal

/-- A ring isomorphism preserves the index of an ideal. -/
@[simp]
theorem cardQuot_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : (I.map (e : R →+* S)).cardQuot = I.cardQuot := by
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I _ e rfl).toEquiv).symm

end Ideal

namespace Ideal

variable {R R' : Type*} [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R']

/-- The absolute norm is invariant under transporting an ideal backwards along an isomorphism of
Dedekind domains.  Use this to move a norm computation to whichever of two identified rings it is
easier to carry out in. -/
@[simp]
theorem absNorm_comap_of_ringEquiv (e : R ≃+* R') (I : Ideal R') :
    absNorm (Ideal.comap (e : R →+* R') I) = absNorm I := by
  obtain rfl | hI := eq_or_ne I ⊥
  · simp [Ideal.comap_bot_of_injective (e : R →+* R') e.injective]
  have hI' : Ideal.comap (e : R →+* R') I ≠ ⊥ :=
    fun h ↦ hI (Ideal.eq_bot_of_comap_eq_bot' (f := e.toRingHom) e.surjective h)
  rw [absNorm_of_ne_bot hI', absNorm_of_ne_bot hI,
    Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ e (Ideal.map_comap_eq_self_of_equiv e I).symm)

/-- The absolute norm is invariant under transporting an ideal forwards along an isomorphism of
Dedekind domains.  This is the form to use when the ideal is given on the source side. -/
@[simp]
theorem absNorm_map_of_ringEquiv (e : R ≃+* R') (I : Ideal R) :
    absNorm (I.map (e : R →+* R')) = absNorm I := by
  rw [← Ideal.comap_symm]
  exact absNorm_comap_of_ringEquiv e.symm I

/-- In a ring isomorphic to `ℤ`, every ideal is generated by its absolute norm. -/
theorem span_absNorm_eq_self_of_ringEquiv (e : R ≃+* ℤ) (J : Ideal R) :
    span {(absNorm J : R)} = J := by
  apply comap_injective_of_surjective (e.symm : ℤ →+* R) e.symm.surjective
  rw [← map_symm, RingEquiv.symm_symm, map_span, Set.image_singleton, map_natCast,
    ← absNorm_comap_of_ringEquiv e.symm J, Int.ideal_span_absNorm_eq_self]

open scoped Pointwise in
/-- The absolute norm is invariant under the pointwise action of a group acting by ring
automorphisms. -/
@[simp]
theorem absNorm_smul {G : Type*} [Group G] [MulSemiringAction G R] (g : G) (I : Ideal R) :
    absNorm (g • I) = absNorm I := by
  rw [Ideal.pointwise_smul_def]
  exact absNorm_map_of_ringEquiv (MulSemiringAction.toRingAut G R g) I

/-- The absolute norm of an ideal transported along an isomorphism from an arbitrary commutative
ring `A` is the cardinality of the quotient of `A` by the original ideal. Use this to compute the
norm of an ideal in coordinates where the absolute norm itself is not available, for instance in a
concrete model of a ring of integers that is not known to be a Dedekind domain. -/
theorem absNorm_map_of_ringEquiv_eq_natCard {A : Type*} [CommRing A] [Infinite R']
    {F : Type*} [EquivLike F A R'] [RingEquivClass F A R'] (e : F) (I : Ideal A) :
    absNorm (I.map (e : A →+* R')) = Nat.card (A ⧸ I) := by
  rw [absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv I _ (RingEquiv.ofClass e) rfl).toEquiv.symm

open UniqueFactorizationMonoid in
/-- A prime factor of an ideal with finite quotient has nonzero absolute norm. -/
theorem absNorm_ne_zero_of_mem_factors (I : Ideal R) {P : Ideal R} [Finite (R ⧸ I)]
    (hP : P ∈ factors I) : absNorm P ≠ 0 := by
  have hI : absNorm I ≠ 0 := by
    rw [absNorm_of_ne_bot (ne_zero_of_mem_factors hP)]
    exact Submodule.cardQuot_ne_zero I
  exact ne_zero_of_dvd_ne_zero hI (map_dvd absNorm (dvd_of_mem_factors hP))

/-- In a Dedekind domain with finite quotients, the absolute norm of a nonzero ideal stays
nonzero when cast into any `AddMonoidWithOne` of characteristic zero, such as `ℝ` or `ℂ`. -/
theorem natCast_absNorm_ne_zero [Ring.HasFiniteQuotients R] {α : Type*} [AddMonoidWithOne α]
    [CharZero α] {I : Ideal R} (hI : I ≠ ⊥) : (absNorm I : α) ≠ 0 :=
  Nat.cast_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hI)

/-- In a Dedekind domain with finite quotients, a nonzero element does not lie in an ideal of
absolute norm greater than that of the ideal it generates. -/
theorem notMem_of_absNorm_span_singleton_lt [Ring.HasFiniteQuotients R] {d : R} (hd : d ≠ 0)
    {I : Ideal R} (h : absNorm (span {d}) < absNorm I) : d ∉ I := fun hdI ↦
  h.not_ge <| Nat.le_of_dvd (absNorm_pos_iff_mem_nonZeroDivisors.2 (by simpa))
    (absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem _).2 hdI))

/-- A natural number prime to the absolute norm of a proper ideal `I` does not lie in `I`, since
`I` contains its norm (`Ideal.absNorm_mem`). -/
theorem natCast_notMem_of_coprime_absNorm {I : Ideal R} (hI : I ≠ ⊤) {a : ℕ}
    (ha : a.Coprime (absNorm I)) : (a : R) ∉ I := fun h ↦ hI <| by
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr ha).map (Int.castRingHom R)
  rw [eq_top_iff_one, ← huv]
  simpa using I.add_mem (I.mul_mem_left u h) (I.mul_mem_left v (absNorm_mem I))

/-- A natural number prime to the absolute norm of a proper ideal is nonzero. -/
theorem ne_zero_of_coprime_absNorm {I : Ideal R} (hI : I ≠ ⊤) {n : ℕ}
    (hn : (absNorm I).Coprime n) : n ≠ 0 :=
  hn.ne_zero_of_ne_one (absNorm_eq_one_iff.not.mpr hI)

/-- A natural number prime to the absolute norm of a proper ideal `I` is nonzero in `R ⧸ I`. -/
theorem natCast_quotient_ne_zero {I : Ideal R} (hI : I ≠ ⊤) {a : ℕ}
    (ha : a.Coprime (absNorm I)) : (a : R ⧸ I) ≠ 0 := by
  rw [← map_natCast (Ideal.Quotient.mk I), Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact natCast_notMem_of_coprime_absNorm hI ha

open _root_.IsDedekindDomain in
/-- **Prime-factorization formula for the absolute norm of a nonzero ideal.** -/
theorem finprod_pow_count_eq_absNorm {J : Ideal R} (hJ : J ≠ ⊥) :
    (∏ᶠ v : HeightOneSpectrum R,
        Nat.card (R ⧸ v.asIdeal) ^ (Associates.mk v.asIdeal).count (Associates.mk J).factors) =
      Ideal.absNorm J := by
  have hJ0 : J ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hfact := congrArg Ideal.absNorm.toMonoidHom
    (Ideal.finprod_heightOneSpectrum_factorization hJ0)
  rw [MonoidHom.map_finprod _ (Ideal.hasFiniteMulSupport _)] at hfact
  refine Eq.trans ?_ hfact
  refine finprod_congr fun v ↦ ?_
  simp [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, Ideal.absNorm_of_ne_bot v.ne_bot,
    Submodule.cardQuot_apply, Ideal.count_associates_factors_eq_multiplicity]

open _root_.IsDedekindDomain in
/-- For a nonzero ideal `J` of a Dedekind domain, the family `v ↦ f v ^ count v J` in any monoid has
finite multiplicative support, since only finitely many `v` divide `J`. This is the support
condition for `finprod_pow_count_eq_absNorm` and its images under monoid homomorphisms. -/
theorem hasFiniteMulSupport_pow_count {M : Type*} [Monoid M] (f : HeightOneSpectrum R → M)
    {J : Ideal R} (_hJ : J ≠ ⊥) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum R ↦
      f v ^ (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
  simp_rw [Ideal.count_associates_factors_eq_multiplicity]
  exact Function.HasFiniteSupport.hasFiniteMulSupport_fun_pow f
    (Ideal.hasFiniteSupport_multiplicity J)

end Ideal

namespace Ideal

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S] [Module.Finite ℤ S]

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `S` that is infinite and finite over `ℤ`, a prime factor `P` of an ideal
`I` lies over a prime factor `p` of the absolute norm of `I`. -/
theorem exists_mem_primesOverFinset_of_mem_normalizedFactors {I P : Ideal S}
    (hP : P ∈ normalizedFactors I) :
    ∃ p, ∃ _ : p ∈ (absNorm I).primeFactors, P ∈ primesOverFinset (span {(p : ℤ)}) S := by
  have := TauCeti.charZero_of_infinite_of_moduleFinite_int S
  have : Ring.HasFiniteQuotients S := .of_module_finite ℤ S
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [← Ideal.zero_eq_bot, normalizedFactors_zero] at hP
    exact Multiset.notMem_zero P hP
  obtain ⟨hPprime, hIP⟩ := (Ideal.mem_normalizedFactors_iff hI0).1 hP
  have hPmax : P.IsMaximal := hPprime.isMaximal (ne_zero_of_mem_normalizedFactors hP)
  -- The norm of `P` is a power of a rational prime `p ∈ P`, and it divides the norm of `I`.
  obtain ⟨p, k, hk, hpP, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hdvd : p ∣ absNorm I :=
    (Dvd.dvd.trans (dvd_pow_self p hk.ne') hnorm.symm.dvd).trans (absNorm_dvd_absNorm_of_le hIP)
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hdvd, mt absNorm_eq_zero_iff.1 hI0⟩,
    (mem_primesOverFinset_iff hp0 S).2 ⟨hPprime,
      (liesOver_span_iff hPprime.ne_top (Nat.prime_iff_prime_int.mp hp)).2 (by simpa using hpP)⟩⟩

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `S` that is infinite and finite over `ℤ`, a prime `P` over a rational
prime `p` occurs in an ideal `I` with multiplicity at most the exponent of `p` in the absolute norm
of `I`. For `I = ⊥` both sides are `0`. -/
theorem _root_.Nat.Prime.count_normalizedFactors_le_factorization [DecidableEq (Ideal S)]
    {I P : Ideal S} {p : ℕ} (hp : p.Prime) (hP : P ∈ primesOverFinset (span {(p : ℤ)}) S) :
    (normalizedFactors I).count P ≤ (absNorm I).factorization p := by
  have := TauCeti.charZero_of_infinite_of_moduleFinite_int S
  have : Ring.HasFiniteQuotients S := .of_module_finite ℤ S
  rcases eq_or_ne I ⊥ with rfl | hI0
  · rw [← Ideal.zero_eq_bot, normalizedFactors_zero, Multiset.count_zero]
    exact Nat.zero_le _
  have hn : absNorm I ≠ 0 := mt absNorm_eq_zero_iff.1 hI0
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨-, hPover⟩ := (mem_primesOverFinset_iff hp0 _).1 hP
  have hPmax : P.IsMaximal := isMaximal_of_mem_primesOverFinset hP
  -- `I = P ^ c * Q` for the multiplicity `c` of `P`, so `p ^ (f c) ∣ absNorm I` for the inertia
  -- degree `f ≥ 1`.
  obtain ⟨Q, -, hQ⟩ := Ideal.eq_prime_pow_mul_coprime hI0 P
  have hnorm : absNorm P ^ (normalizedFactors I).count P ∣ absNorm I := by
    rw [← map_pow]
    refine map_dvd absNorm (Dvd.intro Q ?_)
    -- `hQ` is stated with the classical decidable equality of ideals.
    convert hQ.symm
  rw [← pow_inertiaDeg p P, ← pow_mul] at hnorm
  exact (Nat.le_mul_of_pos_left _ (inertiaDeg_pos P ℤ)).trans
    ((hp.pow_dvd_iff_le_factorization hn).1 hnorm)

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `S` that is infinite and finite over `ℤ`, if the absolute norm of an ideal
`I` divides a power `p ^ a` of a rational prime `p`, then every prime factor `Q` of `I` lies over
`p`. -/
theorem mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow {p a : ℕ}
    (hp : p.Prime) {I Q : Ideal S} (hI : absNorm I ∣ p ^ a) (hQ : Q ∈ normalizedFactors I) :
    Q ∈ primesOverFinset (span {(p : ℤ)}) S := by
  obtain ⟨q, hq, hQq⟩ := exists_mem_primesOverFinset_of_mem_normalizedFactors hQ
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).mp
      ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow
        ((Nat.dvd_of_mem_primeFactors hq).trans hI))
  rwa [← hqp]

open _root_.IsDedekindDomain UniqueFactorizationMonoid in
/-- In a Dedekind domain `S` that is infinite and finite over `ℤ`, if an ideal `I` has prime-power
absolute norm `p ^ a` for a rational prime `p`, then the residue-degree-weighted multiplicity sum
over the primes of `S` above `p` equals `a`: `∑_{P ∣ p} f(P) · v_P(I) = a`. -/
theorem sum_primesOverFinset_inertiaDeg_mul_count_normalizedFactors_eq {p a : ℕ}
    (hp : p.Prime) {I : Ideal S} (hI : absNorm I = p ^ a) :
    ∑ P ∈ primesOverFinset (span {(p : ℤ)}) S,
      P.inertiaDeg ℤ * (normalizedFactors I).count P = a := by
  classical
  have := TauCeti.charZero_of_infinite_of_moduleFinite_int S
  have : Ring.HasFiniteQuotients S := .of_module_finite ℤ S
  have hI0 : I ≠ ⊥ := mt absNorm_eq_zero_iff.2 (hI.trans_ne (pow_ne_zero a hp.ne_zero))
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  -- Factor `I` into its prime factors, all of which lie over `p`, and take norms.
  have hnorm_prod : absNorm I =
      ∏ P ∈ primesOverFinset (span {(p : ℤ)}) S, absNorm P ^ (normalizedFactors I).count P := by
    conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hI0]
    rw [Finset.prod_multiset_count_of_subset (normalizedFactors I)
      (primesOverFinset (span {(p : ℤ)}) S)
      (fun Q hQ ↦ mem_primesOverFinset_of_mem_normalizedFactors_of_absNorm_dvd_pow hp hI.dvd
        (Multiset.mem_toFinset.mp hQ)), map_prod]
    exact Finset.prod_congr rfl fun P _ ↦ map_pow _ _ _
  have hpow : p ^ a = p ^ ∑ P ∈ primesOverFinset (span {(p : ℤ)}) S,
      P.inertiaDeg ℤ * (normalizedFactors I).count P := by
    rw [← hI, hnorm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have := isMaximal_of_mem_primesOverFinset hP
    obtain ⟨-, hPover⟩ := (mem_primesOverFinset_iff hp0 _).mp hP
    rw [← pow_inertiaDeg p P, ← pow_mul]
  exact (Nat.pow_right_injective hp.two_le hpow).symm

end Ideal

namespace Ideal

variable {S : Type*} [CommRing S] [IsDedekindDomain S] {v : Ideal S}

/-- An ideal of prime absolute norm is nonzero. -/
theorem ne_bot_of_prime_absNorm (hv : (absNorm v).Prime) : v ≠ ⊥ := by
  rintro rfl
  exact Nat.not_prime_zero (by simpa using hv)

/-- In a Dedekind domain, an ideal of prime absolute norm is maximal. -/
theorem isMaximal_of_prime_absNorm (hv : (absNorm v).Prime) : v.IsMaximal :=
  (isPrime_of_irreducible_absNorm hv).isMaximal (ne_bot_of_prime_absNorm hv)

/-- The residue field at an ideal of prime absolute norm `p` has characteristic `p`. -/
theorem charP_residueField_of_prime_absNorm [v.IsPrime] (hv : (absNorm v).Prime) :
    CharP v.ResidueField (absNorm v) :=
  (CharP.charP_iff_prime_eq_zero hv).mpr <| by
    rw [← map_natCast (algebraMap S _), algebraMap_residueField_eq_zero]
    exact absNorm_mem v

/-- An ideal of prime absolute norm `p` lies over the rational prime `p`. -/
theorem liesOver_span_absNorm_of_prime (hv : (absNorm v).Prime) :
    v.LiesOver (span {(absNorm v : ℤ)}) :=
  ⟨span_singleton_absNorm hv⟩

/-- In a Dedekind domain that is infinite and finite over `ℤ`, an ideal of prime absolute norm `p`
has residue degree one over `ℤ`: its residue field is `𝔽_p`. -/
theorem inertiaDeg_int_eq_one_of_prime_absNorm [Infinite S] [Module.Finite ℤ S]
    (hv : (absNorm v).Prime) : v.inertiaDeg ℤ = 1 := by
  have := liesOver_span_absNorm_of_prime hv
  have := isMaximal_of_prime_absNorm hv
  exact Nat.pow_right_injective hv.two_le ((pow_inertiaDeg (absNorm v) v).trans (pow_one _).symm)

/-- Modulo an ideal `v` of prime absolute norm, every element is congruent to an integer multiple
of any given `a ∉ v`. -/
theorem exists_sub_intCast_mul_mem_of_prime_absNorm (hv : (absNorm v).Prime) {a : S} (ha : a ∉ v)
    (y : S) : ∃ c : ℤ, y - c * a ∈ v := by
  have : Fact (absNorm v).Prime := ⟨hv⟩
  have hcard : Nat.card (S ⧸ v) = absNorm v := by
    rw [absNorm_of_ne_bot (ne_bot_of_prime_absNorm hv), Submodule.cardQuot_apply]
  -- The quotient has prime order, so the nonzero class of `a` generates its additive group.
  obtain ⟨c, hc⟩ := mem_zmultiples_of_prime_card hcard (g' := Quotient.mk v y)
    (mt Quotient.eq_zero_iff_mem.mp ha)
  exact ⟨c, Quotient.eq.mp (by simpa [zsmul_eq_mul] using hc.symm)⟩

/-- The quotient by an ideal of prime absolute norm `p` is isomorphic to `ZMod p`. -/
theorem nonempty_ringEquiv_zmod_of_absNorm_eq {p : ℕ} [hp : Fact p.Prime] (hv : absNorm v = p) :
    Nonempty (ZMod p ≃+* S ⧸ v) := by
  have hcard : Nat.card (S ⧸ v) = p := by
    rw [← hv, absNorm_of_ne_bot (ne_bot_of_prime_absNorm (hv ▸ hp.out)), Submodule.cardQuot_apply]
  have : Finite (S ⧸ v) := Nat.finite_of_card_ne_zero (hcard ▸ hp.out.ne_zero)
  let := Fintype.ofFinite (S ⧸ v)
  exact ⟨ZMod.ringEquivOfPrime (S ⧸ v) hp.out (Nat.card_eq_fintype_card (α := S ⧸ v) ▸ hcard)⟩

/-- An integer is a square modulo an ideal of prime absolute norm `p` exactly when it is a square
modulo `p`: the residue ring is `𝔽_p`. -/
theorem isSquare_quotientMk_intCast_iff_of_absNorm_eq {p : ℕ} [Fact p.Prime]
    (hv : absNorm v = p) (n : ℤ) : IsSquare (Quotient.mk v (n : S)) ↔ IsSquare (n : ZMod p) := by
  obtain ⟨e⟩ := nonempty_ringEquiv_zmod_of_absNorm_eq hv
  rw [map_intCast (Quotient.mk v) n, ← map_intCast e n, IsSquare.map_iff]

end Ideal

open IsDedekindDomain in
/-- If the product of the prime norms is coprime to `M`, none of the primes contain the image of
`M` in the Dedekind domain. This generalizes the separation argument in
`New.Data.normQ_mem_and_notMem_of_mem_Q` of lsernau/grh-lean (revision `72fead1`). -/
theorem Finset.disjoint_setOf_natCast_mem_of_coprime_prod_absNorm {R : Type*} [CommRing R]
    [IsDedekindDomain R] (Q : Finset (HeightOneSpectrum R)) {M : ℕ}
    (hM : (∏ w ∈ Q, w.asIdeal.absNorm).Coprime M) :
    Disjoint (Q : Set (HeightOneSpectrum R)) {w | (M : R) ∈ w.asIdeal} := by
  refine Set.disjoint_left.mpr fun w hw ↦ ?_
  have h := Nat.coprime_prod_left_iff.mp hM w hw
  exact Ideal.natCast_notMem_of_coprime_absNorm w.isPrime.ne_top h.symm

namespace IsDedekindDomain.HeightOneSpectrum

/-- The absolute norm of a height-one prime of a Dedekind domain with finite quotients stays
nonzero when cast into any `AddMonoidWithOne` of characteristic zero. This is
`Ideal.natCast_absNorm_ne_zero` for `P.asIdeal`, stated for use with dot notation. -/
theorem natCast_absNorm_ne_zero {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {α : Type*} [AddMonoidWithOne α] [CharZero α]
    (P : HeightOneSpectrum R) : (Ideal.absNorm P.asIdeal : α) ≠ 0 :=
  Ideal.natCast_absNorm_ne_zero P.ne_bot

/-- A rational prime `p` in a height-one prime `P` of a Dedekind domain with finite quotients is
prime to `N P - 1`: it divides the norm `N P`, which is not zero. -/
theorem coprime_absNorm_sub_one_of_natCast_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] (P : HeightOneSpectrum R) {p : ℕ} (hp : p.Prime)
    (hpP : (p : R) ∈ P.asIdeal) : p.Coprime (Ideal.absNorm P.asIdeal - 1) := by
  have hdvd : p ∣ Ideal.absNorm P.asIdeal := by
    by_contra hnd
    exact Ideal.natCast_notMem_of_coprime_absNorm P.isPrime.ne_top
      (hp.coprime_iff_not_dvd.mpr hnd) hpP
  have h0 : Ideal.absNorm P.asIdeal ≠ 0 := by simpa using P.natCast_absNorm_ne_zero (α := ℕ)
  refine Nat.Coprime.of_dvd_left hdvd ?_
  simpa using (Nat.coprime_self_sub_right (Nat.one_le_iff_ne_zero.mpr h0)).mpr
    (Nat.coprime_one_right _)

end IsDedekindDomain.HeightOneSpectrum

namespace Int

/-- The absolute norm of the ideal of `ℤ` generated by `n` is `|n|`. -/
theorem absNorm_span_singleton (n : ℤ) : Ideal.absNorm (Ideal.span {n}) = n.natAbs := by
  rw [Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply]

/-- An ideal of `ℤ` dividing the ideal generated by a nonzero `n` has absolute norm at most
`|n|`. -/
theorem absNorm_le_natAbs_of_dvd_span_singleton {I : Ideal ℤ} {n : ℤ} (hn : n ≠ 0)
    (h : I ∣ Ideal.span {n}) : Ideal.absNorm I ≤ n.natAbs := by
  rw [← absNorm_span_singleton]
  exact Nat.le_of_dvd (by simpa [absNorm_span_singleton] using hn)
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h))

end Int

section AbsNormCongruence

variable {S : Type*} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]

/-- Coprimality of an ideal to the ideal generated by a natural number implies coprimality of
its absolute norm to that number. -/
theorem Ideal.absNorm_coprime_of_isCoprime_span_natCast [IsDedekindDomain S]
    {I : Ideal S} {n : ℕ} (hcop : IsCoprime I (Ideal.span {(n : S)})) :
    (Ideal.absNorm I).Coprime n := by
  by_contra h
  obtain ⟨p, hp, hpI, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨P, hPmax, hPunder, hPI⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpI
  have hIle : I ≤ P := Ideal.dvd_iff_le.mp hPI
  have hnmem : (n : S) ∈ P := by
    have hnunder : (n : ℤ) ∈ P.under ℤ := by
      rw [hPunder, Ideal.mem_span_singleton]
      exact_mod_cast hpn
    have hnmap : algebraMap ℤ S (n : ℤ) ∈ P := by
      rw [← Ideal.mem_under]
      exact hnunder
    simpa using hnmap
  have hnle : Ideal.span {(n : S)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hnmem
  have htop : (⊤ : Ideal S) ≤ P := by
    rw [← hcop.sup_eq]
    exact sup_le hIle hnle
  exact hPmax.ne_top (top_unique htop)

/-- **Congruent elements with norms of nonnegative product generate ideals of congruent norms.**
If `a ≡ b` modulo the ideal `(m)` of a Dedekind domain `S` that is free of finite rank over `ℤ`,
and `N(a) N(b) ≥ 0`, then the absolute norms of `(a)` and `(b)` are congruent modulo `m`. -/
theorem Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem [IsDedekindDomain S]
    {m : ℕ}
    {a b : S} (hab : 0 ≤ Algebra.norm ℤ a * Algebra.norm ℤ b)
    (h : a - b ∈ Ideal.span {(m : S)}) :
    (Ideal.absNorm (Ideal.span {a}) : ZMod m) = Ideal.absNorm (Ideal.span {b}) := by
  rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton]
  exact Int.natCast_natAbs_eq_of_mul_nonneg hab (Algebra.intCast_norm_eq_of_sub_mem_span_natCast h)

end AbsNormCongruence

namespace Submodule

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.IsTorsionFree R M]

/-- **The index of the multiples of `a • s`** in a torsion-free module is the index of `(a)` in `R`
times the index of the multiples of `s`, for `s ≠ 0`: the multiples of `s` form a copy of `R` in
which those of `a • s` are the ideal `(a)`. Both sides are `0` when an index is infinite. -/
theorem cardQuot_span_singleton_smul (a : R) {s : M} (hs : s ≠ 0) :
    (span R {a • s}).cardQuot = (Ideal.span {a}).cardQuot * (span R {s}).cardQuot := by
  let f := LinearMap.toSpanSingleton R M s
  have hmap : span R {a • s} = Submodule.map f (Ideal.span {a}) := by
    rw [← Ideal.submodule_span_eq, map_span, Set.image_singleton, LinearMap.toSpanSingleton_apply]
  rw [hmap, cardQuot_map_of_injective (smul_left_injective R hs), LinearMap.range_toSpanSingleton]

end Submodule

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The absolute norm of a height-one prime is the cardinality of the residue field at it. -/
theorem absNorm_eq_natCard_residueField (P : HeightOneSpectrum R) :
    Ideal.absNorm P.asIdeal =
      Nat.card (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal)) :=
  (Ideal.absNorm_of_ne_bot P.ne_bot).trans ((Submodule.cardQuot_apply P.asIdeal).trans
    (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
      (Localization.AtPrime P.asIdeal)).toEquiv))

/-- Localizing a Dedekind domain with finite quotients at a height-one prime gives a finite
residue field. -/
theorem finite_residueField [Ring.HasFiniteQuotients R] (P : HeightOneSpectrum R) :
    Finite (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal)) :=
  let _ : Finite (R ⧸ P.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient P.ne_bot
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal P.asIdeal
    (Localization.AtPrime P.asIdeal)).toEquiv

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

open IsDedekindDomain in
/-- In a Dedekind domain with finite quotients, the product of the absolute norms of the
height-one primes in any set `S`, cast into a strict ordered semiring, is positive. -/
theorem finprod_mem_absNorm_pos {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] {α : Type*} [CommSemiring α] [PartialOrder α]
    [IsStrictOrderedRing α] (S : Set (HeightOneSpectrum R)) :
    0 < ∏ᶠ v ∈ S, (Ideal.absNorm v.asIdeal : α) :=
  finprod_mem_induction (0 < ·) one_pos (fun _ _ ↦ mul_pos)
    fun v _ ↦ Nat.cast_pos.2 (Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top).pos

end TauCeti

namespace Ideal

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

open scoped nonZeroDivisors

/-- The fibre of nonzero ideals of absolute norm `i` is finite. -/
theorem finite_absNormFiber (i : ℕ) : {J : (Ideal R)⁰ | absNorm (J : Ideal R) = i}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq (S := R) i).preimage Subtype.val_injective.injOn

/-- The finite set of nonzero ideals of absolute norm `i` in a Dedekind domain with finite
quotients. -/
noncomputable def absNormFiber (i : ℕ) : Finset (Ideal R)⁰ :=
  (finite_absNormFiber R i).toFinset

variable {R} in
/-- A nonzero ideal belongs to the fibre at `i` exactly when its absolute norm is `i`. -/
@[simp]
theorem mem_absNormFiber {i : ℕ} {J : (Ideal R)⁰} :
    J ∈ absNormFiber R i ↔ absNorm (J : Ideal R) = i := by
  simp [absNormFiber]

/-- The absolute-norm fibre, viewed as a set, is the preimage of `{i}` under the absolute norm. -/
theorem coe_absNormFiber (i : ℕ) :
    (absNormFiber R i : Set (Ideal R)⁰) = (fun J : (Ideal R)⁰ ↦ absNorm (J : Ideal R)) ⁻¹' {i} := by
  ext J
  simp

/-- No nonzero ideal has absolute norm zero. -/
@[simp]
theorem absNormFiber_zero : absNormFiber R 0 = ∅ := by
  ext J
  simpa only [mem_absNormFiber, Finset.notMem_empty, iff_false] using
    absNorm_ne_zero_of_nonZeroDivisors J

/-- The unit ideal is the unique nonzero ideal of absolute norm one. -/
@[simp]
theorem absNormFiber_one : absNormFiber R 1 = {1} := by
  ext J
  simp [absNorm_eq_one_iff, Subtype.ext_iff]

end Ideal
