/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Free
public import TauCeti.LinearAlgebra.FreeModule.Filtration

import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.Localization.Module

/-!
# The free locus over a reduced ring, and of a filtered module

Every module over a reduced ring is free at each minimal prime. For a finitely presented
module, Mathlib's openness of the free locus therefore gives an open neighbourhood of the
minimal primes where it is locally free.

A module with an exhaustive increasing filtration is free at every prime where all the
subquotients of the filtration are free. No finiteness is assumed, so this applies to modules
that are not finitely generated over the base, as in the proof of generic freeness in
`TauCeti.RingTheory.Spectrum.Prime.GenericFreeness`.
If a surjection has torsion kernel, then its target is free at every prime where its source is
free.

The rank of `R^k` at every prime is `k`, with no nontriviality hypothesis on `R`: a ring with a
prime ideal is nontrivial.
Every locus where the rank of a finitely presented flat module `M` lies in a given set is the
basic open set of an idempotent. In particular its support is the basic open set of an idempotent
`e`, and `M × R ⧸ (e)` has positive rank at every prime. If the rank of `M` is at most `n`, adding
`n` factors `R ⧸ (1 - e j)` of rank `0` or `1` pads `M` to constant rank `n`. The rank of a base
change of a finite flat module is constant when the base change sees the elements cutting out the
rank loci uniformly.
At a maximal ideal `P`, the rank of a finite flat module is the dimension of its reduction modulo
`P`, the form in which Mathlib's freeness criterion over semilocal rings,
`Module.free_of_flat_of_finrank_eq`, takes its hypothesis.
Over a ring whose total ring of fractions is semilocal, for instance a Noetherian ring, it follows
that a finitely generated projective module of constant rank `r` becomes free of rank `r` after
inverting a single non-zero-divisor: its basis over the total ring of fractions spreads out by
`Module.FinitePresentation.exists_basis_localizedModule_powers`.

## Main declarations

* `Module.exists_finset_span_eq_top_free_tensor_away`: a finitely presented flat module is free
  after inverting any one of finitely many elements generating the unit ideal.
* `Module.exists_finset_span_eq_top_free_tensorProduct_of_ker_le_jacobson`: for an
  algebra `R` over a ring `B`, a finite projective `B`-module becomes free, locally on `Spec R`,
  over `B`-algebras that surject onto the localizations of `R` with kernel in the Jacobson radical.
* `Module.exists_forall_isUnit_nonempty_basis_tensorProduct`: around a field-valued point, a finite
  projective module is free of rank the dimension of its fibre there.
* `Module.mem_freeLocus_of_mem_minimalPrimes`: over a reduced ring, every module is free at the
  minimal primes.
* `Module.iInter_freeLocus_subquotient_subset_freeLocus`: a filtered module is free wherever all
  subquotients of the filtration are.
* `Module.mem_freeLocus_of_surjective_of_ker_le_torsion`: if a surjection has torsion kernel, the
  free locus of its source is contained in the free locus of its target.
* `Module.freeLocus_subset_singleton_bot`: a field containing a domain is not free over it at any
  prime other than the generic point.
* `Module.Basis.rankAtStalk_eq_nat_card`: a module with a basis indexed by `ι` has rank `Nat.card ι`
  at every prime.
* `Module.rankAtStalk_fin_fun`: the free module `R^k` has rank `k` at every prime.
* `Module.rankAtStalk_eq_finrank_of_isDomain`: over a domain, the rank of a module at every prime
  is its rank over the domain.
* `Module.rankAtStalk_eq_finrank_of_baseChangeEquiv`: this rank persists under arbitrary
  base change for finite flat modules.
* `Module.rankAtStalk_prod_of_subsingleton`: adding a module that vanishes at `p` does not change
  the rank at `p`.
* `Module.exists_isIdempotentElem_basicOpen_eq_rankAtStalk_preimage`: the locus where the rank of
  a finitely presented flat module lies in a given set is the basic open set of an idempotent.
* `Module.exists_isIdempotentElem_basicOpen_eq_support`: the support of a finitely presented flat
  module is the basic open set of an idempotent.
* `Module.rankAtStalk_quotient_span_one_sub`: for an idempotent `e`, `R ⧸ (1 - e)` has rank `1`
  on the basic open set of `e` and rank `0` off it.
* `Module.exists_rankAtStalk_prod_quotient_eq_max`: adding the complement of the support of a
  finitely presented flat module gives a module of positive rank at every prime.
* `Module.exists_rankAtStalk_prod_pi_quotient_eq`: a finitely presented flat module of rank at
  most `n` is a direct factor of a module of constant rank `n`.
* `Module.finrank_quotient_tensorProduct_eq_rankAtStalk`: the rank of a finite flat module at a
  maximal ideal `P` is the dimension of its reduction modulo `P`.
* `Module.finrank_tensorProduct_of_flat`: the base change of a finite flat module over a domain to
  any domain, for example to a field, has the same rank.
* `TauCeti.Module.finrank_eq_of_rankAtStalk_eq`: a free module of constant rank `n` over a
  nontrivial ring has `Module.finrank` equal to `n`.
* `TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq`: a finite flat module of constant rank
  `n` whose base change to a nontrivial ring is free has a base change of `Module.finrank` `n`.
* `TauCeti.Module.exists_rankAtStalk_tensorProduct_eq`: a finite flat module whose rank is
  constant on the primes under a base change acquires constant rank after that base change.
* `TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis`: a finitely presented module that is
  free over the localization at a submonoid `S`, for instance over the total ring of fractions,
  is free, with a basis indexed by the same type, after inverting some element of `S`.
* `TauCeti.exists_mem_nonZeroDivisors_basis_of_isLocalizedModule`: over a ring whose total ring
  of fractions is semilocal, a finite projective module of constant rank `r` is free of rank `r`
  after inverting some non-zero-divisor.
* `PrimeSpectrum.flat_of_isLocalizedModule_of_comap_mem_freeLocus`: for an `R`-algebra `S` and an
  `S`-module `N`, the localization `N_q` at a prime `q` of `S` is flat over `R` whenever `N` is
  free over `R` at the prime of `R` below `q`.

## References

* The Stacks Project, Tags 051R and 051Z, for generic freeness.
-/

public section

namespace Module

section SimultaneousFreeness

open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- Freeness after inverting an element persists after inverting a multiple of it. -/
theorem free_tensor_away_of_dvd (M : Type*) [AddCommGroup M] [Module R M]
    {r s : R} (h : r ∣ s)
    [Module.Free (Localization.Away r) (LocalizedModule.Away r M)] :
    Module.Free (Localization.Away s) (Localization.Away s ⊗[R] M) := by
  let A := Localization.Away r
  let B := Localization.Away s
  have hu : IsUnit (algebraMap R B r) := IsLocalization.Away.isUnit_of_dvd s h
  let f : A →+* B := IsLocalization.Away.lift r hu
  let : Algebra A B := f.toAlgebra
  let : IsScalarTower R A B := .of_algebraMap_eq' (IsLocalization.Away.lift_comp r hu).symm
  have : Module.Free A (A ⊗[R] M) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers r) M)
  exact Module.Free.of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M)

/-- Finitely many finitely presented modules that are free at a prime become free
after inverting a single element outside that prime. -/
theorem exists_free_tensor_away {ι : Type*} (s : Finset ι) (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : PrimeSpectrum R)
    (hM : ∀ i ∈ s, Module.FinitePresentation R (M i) ∧ p ∈ Module.freeLocus R (M i)) :
    ∃ f ∉ p.asIdeal, ∀ i ∈ s, Module.Free (Localization.Away f)
      (Localization.Away f ⊗[R] M i) := by
  classical
  have hlocal (i : s) : ∃ r ∈ p.asIdeal.primeCompl,
      Module.Free (Localization.Away r) (LocalizedModule.Away r (M i)) := by
    have : Module.FinitePresentation R (M i) := (hM i i.property).1
    have : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl (M i)) := Module.mem_freeLocus.mp (hM i i.property).2
    obtain ⟨r, hr, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl (M i))
      (Localization.AtPrime p.asIdeal)
    exact ⟨r, hr, hfree⟩
  -- The product of the localizing elements is a common multiple outside the prime.
  choose r hr hfree using hlocal
  refine ⟨∏ i ∈ s.attach, r i, Submonoid.prod_mem _ (fun i _ ↦ hr i), fun i hi ↦ ?_⟩
  let j : s := ⟨i, hi⟩
  let : Module.Free (Localization.Away (r j)) (LocalizedModule.Away (r j) (M i)) := hfree j
  exact free_tensor_away_of_dvd (M i) (Finset.dvd_prod_of_mem r (Finset.mem_attach s j))

/-- **Finitely presented flat modules are Zariski-locally free.** There are finitely many elements
of `R` generating the unit ideal such that `M` becomes free after inverting any one of them. -/
theorem exists_finset_span_eq_top_free_tensor_away (M : Type*) [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Module.Flat R M] :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ r ∈ s, Module.Free (Localization.Away r) (Localization.Away r ⊗[R] M) := by
  have hlocal (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal,
      Module.Free (Localization.Away f) (Localization.Away f ⊗[R] M) := by
    obtain ⟨f, hf, hfree⟩ := exists_free_tensor_away {()} (fun _ : Unit ↦ M) p
      fun _ _ ↦ ⟨inferInstance, by simp [Module.freeLocus_eq_univ]⟩
    exact ⟨f, hf, hfree () (Finset.mem_singleton_self _)⟩
  choose f hf hfree using hlocal
  -- The chosen elements lie in no maximal ideal, so they generate the unit ideal.
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hf ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  refine ⟨s, hs', fun r hr ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hs hr
  exact hfree p

/-- **Local freeness lifts along radical quotients.** Let `R` be an algebra over a commutative ring
`B`, and for every `f : R` let `C f → R_f` be a surjection of `B`-algebras whose kernel lies in the
Jacobson radical. For a finite projective `B`-module `P` there are finitely many `f` generating the
unit ideal of `R` such that `C f ⊗[B] P` is free over `C f`. For instance, `B` and `C f` can be
power series or Witt vectors over `R` and `R_f`. -/
theorem exists_finset_span_eq_top_free_tensorProduct_of_ker_le_jacobson {B : Type*} [CommRing B]
    [Algebra B R] (C : R → Type*) [∀ f, CommRing (C f)] [∀ f, Algebra B (C f)]
    [∀ f, Algebra (C f) (Localization.Away f)] [∀ f, IsScalarTower B (C f) (Localization.Away f)]
    (hC : ∀ f, Function.Surjective (algebraMap (C f) (Localization.Away f)))
    (hker : ∀ f, RingHom.ker (algebraMap (C f) (Localization.Away f)) ≤ Ring.jacobson (C f))
    (P : Type*) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P] :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧ ∀ f ∈ s, Module.Free (C f) (C f ⊗[B] P) := by
  have := Module.finitePresentation_of_projective R (R ⊗[B] P)
  obtain ⟨s, hs, hfree⟩ := exists_finset_span_eq_top_free_tensor_away (R := R) (R ⊗[B] P)
  refine ⟨s, hs, fun f hf ↦ ?_⟩
  have := hfree f hf
  -- The base change of `P` to `R_f` is the localization of its base change to `R`.
  have : Module.Free (Localization.Away f) (Localization.Away f ⊗[B] P) :=
    .of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange B R _ (Localization.Away f) P)
  exact free_tensorProduct_of_ker_le_jacobson (hC f) (hker f)

/-- **A finite projective module is free around a field-valued point**, of rank the dimension of its
fibre there: some `f : R` which is nonzero at the point `R → K` works for every `R`-algebra `L` in
which `f` is invertible. -/
theorem exists_forall_isUnit_nonempty_basis_tensorProduct {M : Type*} (K : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] [Field K]
    [Algebra R K] :
    ∃ f : R, algebraMap R K f ≠ 0 ∧ ∀ (L : Type*) [CommRing L] [Algebra R L],
      IsUnit (algebraMap R L f) →
        Nonempty (Module.Basis (Fin (Module.finrank K (K ⊗[R] M))) L (L ⊗[R] M)) := by
  obtain ⟨f, hf, hfree⟩ := exists_free_tensor_away {()} (fun _ : Unit ↦ M)
    (PrimeSpectrum.comap (algebraMap R K) ⊥) fun _ _ ↦
      ⟨Module.finitePresentation_of_projective R M, by simp [Module.freeLocus_eq_univ]⟩
  have hf : algebraMap R K f ≠ 0 := by simpa using hf
  let A := Localization.Away f
  have : Module.Free A (A ⊗[R] M) := hfree () (Finset.mem_singleton_self _)
  -- An algebra in which `f` is invertible is an algebra over `A = R[1/f]`.
  let : Algebra A K := (IsLocalization.Away.lift (S := A) f hf.isUnit).toAlgebra
  have : IsScalarTower R A K :=
    .of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := A) f hf.isUnit).symm
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  have hrank : Module.finrank A (A ⊗[R] M) = Module.finrank K (K ⊗[R] M) := by
    rw [← Module.finrank_baseChange (R := K),
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A K K M).finrank_eq]
  refine ⟨f, hf, fun L _ _ hL ↦ ?_⟩
  let : Algebra A L := (IsLocalization.Away.lift (S := A) f hL).toAlgebra
  have : IsScalarTower R A L :=
    .of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := A) f hL).symm
  exact ⟨(((Module.finBasis A (A ⊗[R] M)).reindex (finCongr hrank)).baseChange L).map
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A L L M)⟩

end SimultaneousFreeness

section Reduced

variable {R : Type*} (M : Type*) [CommRing R] [IsReduced R] [AddCommGroup M] [Module R M]

/-- Over a reduced ring, every module is free at each minimal prime, where the localization of
the ring is a field. -/
theorem mem_freeLocus_of_mem_minimalPrimes {p : Ideal R} (hp : p ∈ minimalPrimes R) :
    ⟨p, hp.1.1⟩ ∈ freeLocus R M := by
  have := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hp _
  let : Field (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced.toField
  exact Module.Free.of_divisionRing _ _

variable (R) [Nontrivial R]

/-- A module over a nonzero reduced ring has nonempty free locus. -/
theorem freeLocus_nonempty : (freeLocus R M).Nonempty := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes (R := R) (I := ⊥) bot_ne_top
  exact ⟨_, mem_freeLocus_of_mem_minimalPrimes M hp⟩

end Reduced

section Filtration

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A module is free at every prime at which all subquotients `N (j + 1) ⧸ N j` of an exhaustive
increasing filtration `⊥ = N 0 ≤ N 1 ≤ ⋯` are free.

No finiteness is assumed, so this applies to filtrations of modules that are not finitely
generated over the base ring. -/
theorem iInter_freeLocus_subquotient_subset_freeLocus (N : ℕ → Submodule R M)
    (hN : Monotone N) (h0 : N 0 = ⊥) (htop : ⨆ j, N j = ⊤) :
    ⋂ j, freeLocus R (N (j + 1) ⧸ (N j).submoduleOf (N (j + 1))) ⊆ freeLocus R M := by
  intro p hp
  rw [Set.mem_iInter] at hp
  let S := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let L : ℕ → Submodule Rp (LocalizedModule S M) := fun j ↦ (N j).localized S
  have hL : Monotone L := fun _ _ hij ↦
    (Submodule.localized'gi Rp S (LocalizedModule.mkLinearMap S M)).gc.monotone_l (hN hij)
  have hL0 : L 0 = ⊥ := by simp [L, h0]
  refine Module.Free.of_filtration L hL (by rw [hL0]; infer_instance)
    (by simp only [L]; rw [← Submodule.localized'_iSup, htop, Submodule.localized'_top])
    fun j ↦ ?_
  -- Localize the subquotient through the localization of `N (j + 1)`.
  let g := (N (j + 1)).toLocalized' Rp S (LocalizedModule.mkLinearMap S M)
  let W := (N j).submoduleOf (N (j + 1))
  have hcoe (m : N (j + 1)) (s : S) :
      ((IsLocalizedModule.mk' g m s : L (j + 1)) : LocalizedModule S M) =
        IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S M) (m : M) s := by
    rw [eq_comm, IsLocalizedModule.mk'_eq_iff, ← Submodule.coe_smul_of_tower,
      IsLocalizedModule.mk'_cancel', Submodule.toLocalized'_apply_coe]
  have heq : W.localized' Rp S g = (L j).submoduleOf (L (j + 1)) := by
    ext x
    rw [Submodule.mem_localized']
    constructor
    · rintro ⟨m, hm, s, rfl⟩
      exact ⟨m, hm, s, (hcoe m s).symm⟩
    · rintro ⟨m, hm, s, hx⟩
      exact ⟨⟨m, hN j.le_succ hm⟩, hm, s, Subtype.ext ((hcoe _ s).trans hx)⟩
  have hfree : Module.Free Rp (L (j + 1) ⧸ W.localized' Rp S g) :=
    (mem_freeLocus_of_isLocalization p Rp _ (W.toLocalizedQuotient' Rp S g)).mp (hp j)
  exact Module.Free.of_equiv (Submodule.quotEquivOfEq _ _ heq)

end Filtration

/-- If `q : M →ₗ[R] N` is surjective with torsion kernel and `M` is free at `p`, then `N` is free
at `p`. -/
theorem mem_freeLocus_of_surjective_of_ker_le_torsion {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (q : M →ₗ[R] N)
    (hq : Function.Surjective q) (htors : LinearMap.ker q ≤ Submodule.torsion R M)
    {p : PrimeSpectrum R} (hp : p ∈ freeLocus R M) : p ∈ freeLocus R N := by
  rw [mem_freeLocus] at hp ⊢
  exact Module.Free.of_equiv (LinearEquiv.ofBijective _
    ⟨LocalizedModule.map_injective_of_ker_le_torsion p.asIdeal.primeCompl q htors,
      LocalizedModule.map_surjective p.asIdeal.primeCompl q hq⟩)

/-- If a domain `A` embeds in a field `K`, then `K` is not free over `A` at any prime other than the
generic point of `Spec A`. -/
theorem freeLocus_subset_singleton_bot (A K : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [FaithfulSMul A K] :
    freeLocus A K ⊆ {⊥} := by
  -- A nonzero element of `q` is invertible in `K`, so `q K_q = K_q`. If `K_q` is free over `A_q`,
  -- this forces `q = 0`.
  intro q hq
  refine PrimeSpectrum.ext ((Submodule.eq_bot_iff _).2 fun x hx ↦ by_contra fun hx0 ↦ ?_)
  have hinj := FaithfulSMul.algebraMap_injective A K
  have : Module.Free (Localization.AtPrime q.asIdeal)
      (LocalizedModule q.asIdeal.primeCompl K) := Module.mem_freeLocus.1 hq
  have : Nontrivial (LocalizedModule q.asIdeal.primeCompl K) := by
    rw [← not_subsingleton_iff_nontrivial, LocalizedModule.subsingleton_iff]
    intro h
    obtain ⟨r, hr, hr0⟩ := h 1
    rw [Algebra.smul_def, mul_one, map_eq_zero_iff _ hinj] at hr0
    exact hr (hr0 ▸ zero_mem _)
  let b := Module.Free.chooseBasis (Localization.AtPrime q.asIdeal)
    (LocalizedModule q.asIdeal.primeCompl K)
  obtain ⟨i⟩ := b.index_nonempty
  -- Divide the basis vector `b i` by `x`.
  obtain ⟨m, hm⟩ : ∃ m, algebraMap A (Localization.AtPrime q.asIdeal) x • m = b i := by
    induction hbi : b i using LocalizedModule.induction_on with
    | _ y s =>
      refine ⟨LocalizedModule.mk ((algebraMap A K x)⁻¹ * y) s, ?_⟩
      rw [algebraMap_smul, LocalizedModule.smul'_mk, Algebra.smul_def, mul_inv_cancel_left₀]
      exact (map_ne_zero_iff _ hinj).2 hx0
  refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal) q.asIdeal x).1
    (IsUnit.of_mul_eq_one (b.repr m i) ?_) hx
  rw [← smul_eq_mul, ← smul_apply, ← map_smul, hm, b.repr_self, Finsupp.single_eq_same]

/-- A module over a commutative ring `R` with a basis indexed by `ι` has rank `Nat.card ι` at every
prime of `R`; this number is zero if `ι` is infinite. -/
theorem Basis.rankAtStalk_eq_nat_card {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) (p : PrimeSpectrum R) : rankAtStalk M p = Nat.card ι := by
  have : Nontrivial R := p.nontrivial
  have := Free.of_basis b
  rw [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id, finrank_eq_nat_card_basis b]

/-- The free module `R^k` has rank `k` at every prime of `R`. -/
theorem rankAtStalk_fin_fun {R : Type*} [CommRing R] (k : ℕ) (p : PrimeSpectrum R) :
    rankAtStalk (R := R) (Fin k → R) p = k := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  simp

/-- Adding a module whose localization at `p` vanishes does not change the rank at `p`. -/
theorem rankAtStalk_prod_of_subsingleton {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {p : PrimeSpectrum R}
    [Subsingleton (LocalizedModule p.asIdeal.primeCompl N)] :
    rankAtStalk (R := R) (M × N) p = rankAtStalk M p := by
  have : Unique (LocalizedModule p.asIdeal.primeCompl N) := uniqueOfSubsingleton 0
  let e : LocalizedModule p.asIdeal.primeCompl (M × N) ≃ₗ[Localization.AtPrime p.asIdeal]
      LocalizedModule p.asIdeal.primeCompl M × LocalizedModule p.asIdeal.primeCompl N :=
    IsLocalizedModule.linearEquiv p.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ _)
      (.prodMap (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N))
      |>.extendScalarsOfIsLocalization p.asIdeal.primeCompl _
  exact (e ≪≫ₗ LinearEquiv.prodUnique).finrank_eq

/-- The locus where the rank of a finitely presented flat module lies in a given set of ranks is
cut out by an idempotent: it is a preimage under the locally constant rank function, hence
clopen. -/
theorem exists_isIdempotentElem_basicOpen_eq_rankAtStalk_preimage {R : Type*} (M : Type*)
    [CommRing R] [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] [Module.Flat R M]
    (s : Set ℕ) : ∃ e : R, IsIdempotentElem e ∧
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) = rankAtStalk (R := R) M ⁻¹' s := by
  have hloc := isLocallyConstant_rankAtStalk (R := R) (M := M)
  exact (PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    ⟨isOpen_compl_iff.mp (hloc sᶜ), hloc s⟩).imp fun e h ↦ ⟨h.1, h.2.symm⟩

/-- The support of a finitely presented flat module is cut out by an idempotent: it is the locus
where the locally constant rank function is positive, hence clopen. -/
theorem exists_isIdempotentElem_basicOpen_eq_support {R : Type*} (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] [Module.Flat R M] :
    ∃ e : R, IsIdempotentElem e ∧
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) = Module.support R M := by
  obtain ⟨e, he, hU⟩ := exists_isIdempotentElem_basicOpen_eq_rankAtStalk_preimage (R := R) M
    {n | 0 < n}
  exact ⟨e, he, hU.trans (Set.ext fun p ↦ rankAtStalk_pos_iff_mem_support p)⟩

open scoped Classical in
/-- For an idempotent `e`, the quotient `R ⧸ (1 - e)`, the localization away from `e`, has rank `1`
at the primes in the basic open set of `e` and rank `0` at the others. -/
theorem rankAtStalk_quotient_span_one_sub {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (p : PrimeSpectrum R) :
    rankAtStalk (R := R) (R ⧸ Ideal.span {1 - e}) p = if e ∈ p.asIdeal then 0 else 1 := by
  have := Flat.quotient_span_singleton_of_isIdempotentElem he.one_sub
  have h₁ : rankAtStalk (R := R) (R ⧸ Ideal.span {1 - e}) p ≤ 1 :=
    rankAtStalk_le_one_iff_surjective.mpr Ideal.Quotient.mk_surjective p
  have h₀ : 0 < rankAtStalk (R := R) (R ⧸ Ideal.span {1 - e}) p ↔ e ∉ p.asIdeal := by
    -- `R ⧸ (1 - e)` sees exactly the primes of `V(1 - e) = D(e)`.
    simp [PrimeSpectrum.rankAtStalk_pos_iff_mem_range_comap,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      ← PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem e he]
  split_ifs with hp
  · exact Nat.eq_zero_of_not_pos (h₀.not.mpr (not_not.mpr hp))
  · have := h₀.mpr hp
    omega

/-- **Padding to constant rank.** A finitely presented flat module `M` of rank at most `n` is a
direct factor of a module of constant rank `n`: for suitable idempotents `e j`, `j < n`, the module
`M × ∏_{j < n} R ⧸ (1 - e j)` has rank `n` at every prime. -/
theorem exists_rankAtStalk_prod_pi_quotient_eq {R : Type*} (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] [Module.Flat R M] {n : ℕ}
    (hn : ∀ p : PrimeSpectrum R, rankAtStalk (R := R) M p ≤ n) :
    ∃ e : Fin n → R, (∀ j, IsIdempotentElem (e j)) ∧
      rankAtStalk (R := R) (M × Π j, R ⧸ Ideal.span {1 - e j}) = n := by
  choose e he hU using fun j : Fin n ↦
    exists_isIdempotentElem_basicOpen_eq_rankAtStalk_preimage (R := R) M {k | (j : ℕ) + k < n}
  refine ⟨e, he, funext fun p ↦ ?_⟩
  have (j : Fin n) := Flat.quotient_span_singleton_of_isIdempotentElem (he j).one_sub
  have hmem (j : Fin n) : e j ∉ p.asIdeal ↔ (j : ℕ) < n - rankAtStalk (R := R) M p := by
    rw [← PrimeSpectrum.mem_basicOpen, ← SetLike.mem_coe, hU j, Set.mem_preimage,
      Set.mem_ofPred_eq]
    have := hn p
    omega
  have hsum : ∑ j : Fin n, rankAtStalk (R := R) (R ⧸ Ideal.span {1 - e j}) p =
      n - rankAtStalk (R := R) M p := by
    calc ∑ j : Fin n, rankAtStalk (R := R) (R ⧸ Ideal.span {1 - e j}) p
        = ∑ j : Fin n, if (j : ℕ) < n - rankAtStalk (R := R) M p then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            have := hmem j
            rw [rankAtStalk_quotient_span_one_sub (he j)]
            split_ifs <;> simp_all
      _ = n - rankAtStalk (R := R) M p := by
          rw [Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
          omega
  simp only [rankAtStalk_prod, rankAtStalk_pi, finsum_eq_sum_of_fintype, Pi.add_apply,
    Pi.natCast_apply, Nat.cast_id, hsum]
  have := hn p
  omega

/-- Adding the complement `R ⧸ (e)` of the support of a finitely presented flat module `M` gives
a module of rank `max 1 (rank M)` at every prime, hence one of positive rank everywhere. -/
theorem exists_rankAtStalk_prod_quotient_eq_max {R : Type*} (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] [Module.Flat R M] :
    ∃ e : R, IsIdempotentElem e ∧ ∀ p : PrimeSpectrum R,
      rankAtStalk (R := R) (M × R ⧸ Ideal.span {e}) p = max 1 (rankAtStalk (R := R) M p) := by
  obtain ⟨e, he, hsupp⟩ := exists_isIdempotentElem_basicOpen_eq_support (R := R) M
  have := Flat.quotient_span_singleton_of_isIdempotentElem he
  refine ⟨e, he, fun p ↦ ?_⟩
  -- `R ⧸ (e) = R ⧸ (1 - (1 - e))` has rank `1` off `D(e)` and rank `0` on it.
  have hU := rankAtStalk_quotient_span_one_sub he.one_sub p
  rw [sub_sub_cancel] at hU
  -- The support `D(e)` of `M` is `V(1 - e)`.
  have hM : 0 < rankAtStalk (R := R) M p ↔ 1 - e ∈ p.asIdeal := by
    rw [rankAtStalk_pos_iff_mem_support, ← hsupp,
      PrimeSpectrum.basicOpen_eq_zeroLocus_of_isIdempotentElem e he, PrimeSpectrum.mem_zeroLocus,
      Set.singleton_subset_iff, SetLike.mem_coe]
  rw [rankAtStalk_prod, Pi.add_apply, hU]
  split_ifs with hp
  · have := hM.mpr hp
    omega
  · have := hM.not.mpr hp
    omega

/-- Over a domain `R`, the rank of a module `M` at every prime is `finrank R M`. -/
@[simp]
theorem rankAtStalk_eq_finrank_of_isDomain {R : Type*} (M : Type*) [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (p : PrimeSpectrum R) : rankAtStalk M p = finrank R M :=
  (IsLocalization.finrank_eq _ p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors).trans
    (IsLocalizedModule.finrank_eq p.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) p.asIdeal.primeCompl_le_nonZeroDivisors)

open scoped TensorProduct in
/-- A module obtained by base change from a finite flat module over a domain has the
generic rank of the original module at every prime. -/
theorem rankAtStalk_eq_finrank_of_baseChangeEquiv {R S M N : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [Module.Finite R M] [Flat R M]
    [AddCommGroup N] [Module S N] (e : S ⊗[R] M ≃ₗ[S] N) (p : PrimeSpectrum S) :
    rankAtStalk N p = finrank R M := by
  rw [rankAtStalk_eq_of_equiv e.symm, rankAtStalk_baseChange (M := M) p,
    rankAtStalk_eq_finrank_of_isDomain]

open scoped TensorProduct in
/-- The rank of a finite flat module at a maximal ideal `P` is the dimension of its reduction
modulo `P` over the field `R ⧸ P`. -/
theorem finrank_quotient_tensorProduct_eq_rankAtStalk {R : Type*} (M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (P : MaximalSpectrum R) :
    finrank (R ⧸ P.asIdeal) ((R ⧸ P.asIdeal) ⊗[R] M) = rankAtStalk M P.toPrimeSpectrum := by
  let := Ideal.Quotient.field P.asIdeal
  -- the unique point of `Spec (R ⧸ P)` lies over `P`
  have hP : (⊤ : PrimeSpectrum (R ⧸ P.asIdeal)).comap (algebraMap R (R ⧸ P.asIdeal)) =
      P.toPrimeSpectrum := by
    ext1
    simp only [PrimeSpectrum.comap_asIdeal, IsLocalRing.PrimeSpectrum.asIdeal_top,
      IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, Ideal.Quotient.algebraMap_eq,
      Ideal.mk_ker]
    -- `P.toPrimeSpectrum` is `P.asIdeal` viewed as a prime ideal
    rfl
  rw [← hP, ← rankAtStalk_baseChange, rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Nat.cast_id]

open scoped TensorProduct in
/-- The base change of a finite flat module over a domain `R` to any domain `K` over `R`, for
example the quotient by a maximal ideal, has the rank of the module. For torsion-free modules over a
normal Noetherian domain and a kernel of height at most one see
`Module.finrank_tensorProduct_of_height_ker_le_one`. -/
theorem finrank_tensorProduct_of_flat {R : Type*} [CommRing R] [IsDomain R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (K : Type*) [CommRing K]
    [IsDomain K] [Algebra R K] : finrank K (K ⊗[R] M) = finrank R M := by
  rw [← rankAtStalk_eq_finrank_of_isDomain (K ⊗[R] M) ⊥, rankAtStalk_baseChange,
    rankAtStalk_eq_finrank_of_isDomain]

end Module

namespace TauCeti.Module

open _root_.Module

open scoped TensorProduct in
/-- If a finite flat module `M` has the same rank at all primes of `R` lying under primes of `T'`,
then the base change of `M` to `T'` has constant rank. -/
theorem exists_rankAtStalk_tensorProduct_eq {R T' M : Type*} [CommRing R] [CommRing T']
    [Algebra R T'] [AddCommGroup M] [Module R M] [Module.Flat R M] [Module.Finite R M]
    (h : ∀ q q' : PrimeSpectrum T', rankAtStalk (R := R) M (q.comap (algebraMap R T')) =
      rankAtStalk (R := R) M (q'.comap (algebraMap R T'))) :
    ∃ m : ℕ, rankAtStalk (R := T') (T' ⊗[R] M) = m := by
  by_cases hne : Nonempty (PrimeSpectrum T')
  · obtain ⟨q₀⟩ := hne
    exact ⟨rankAtStalk M (q₀.comap (algebraMap R T')), funext fun q ↦ by
      rw [rankAtStalk_baseChange, Pi.natCast_apply, h q₀ q, Nat.cast_id]⟩
  · exact ⟨0, funext fun q ↦ (hne ⟨q⟩).elim⟩

/-- A free module of constant rank `n` over a nontrivial ring has `Module.finrank` equal to `n`. -/
theorem finrank_eq_of_rankAtStalk_eq {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M]
    [Module R M] [Module.Free R M] {n : ℕ} (h : rankAtStalk (R := R) M = n) :
    Module.finrank R M = n := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  simpa [rankAtStalk_eq_finrank_of_free] using congrFun h p

open scoped TensorProduct in
/-- If a finite flat module `M` has constant rank `n` and its base change to a nontrivial ring `T`
is free, then that base change has `Module.finrank` equal to `n`. -/
theorem finrank_tensorProduct_eq_of_rankAtStalk_eq {R T M : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [Nontrivial T] [AddCommGroup M] [Module R M] [Module.Flat R M]
    [Module.Finite R M] [Module.Free T (T ⊗[R] M)] {n : ℕ} (h : rankAtStalk (R := R) M = n) :
    Module.finrank T (T ⊗[R] M) = n :=
  finrank_eq_of_rankAtStalk_eq <| funext fun p ↦ by
    rw [rankAtStalk_baseChange, h, Pi.natCast_apply, Pi.natCast_apply]

end TauCeti.Module

namespace TauCeti

open TensorProduct

variable {R : Type*} [CommRing R]

/-- **Spreading out a basis from a localization.** Let `P` be a finitely presented module over a
ring `R`, `S` a submonoid of `R` and `Rₛ` a localization of `R` at `S`, and suppose `Rₛ ⊗[R] P` is
free over `Rₛ`, with a basis indexed by `ι`. Then `P` becomes free after inverting a single
element `a` of `S`: every localization `M` of `P` at the powers of `a`, over any localization `A`
of `R` at the powers of `a`, has a basis indexed by `ι`. For `S` the non-zero-divisors and `Rₛ`
the total ring of fractions, a basis over the total ring of fractions spreads out to the
localization away from a single non-zero-divisor `a`. -/
theorem exists_mem_basis_of_isLocalizedModule_of_basis (S : Submonoid R)
    (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
    {ι : Type*} (b : Module.Basis ι Rₛ (Rₛ ⊗[R] P)) :
    ∃ a ∈ S, ∀ (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away a A]
      (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (f : P →ₗ[R] M) [IsLocalizedModule.Away a f], Nonempty (Module.Basis ι A M) := by
  -- If `Rₛ` is the zero ring, then `0 ∈ S`, and inverting `0` kills every module.
  rcases subsingleton_or_nontrivial Rₛ with _ | _
  · obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists S Rₛ).mp
      (Subsingleton.elim (algebraMap R Rₛ 1) (algebraMap R Rₛ 0))
    have hc0 : (c : R) = 0 := by simpa using hc
    refine ⟨0, hc0 ▸ c.property, fun A _ _ _ M _ _ _ _ _ _ ↦ ?_⟩
    have : Subsingleton A := IsLocalization.subsingleton (M := .powers (0 : R)) ⟨1, pow_one _⟩
    have : Subsingleton M := Module.subsingleton A M
    exact ⟨.ofRepr (LinearEquiv.ofSubsingleton _ _)⟩
  -- Otherwise the basis of the finite `Rₛ`-module `Rₛ ⊗ P` is finite.
  have : Finite ι := Module.Finite.finite_basis b
  obtain ⟨a, ha, b', -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
    S (TensorProduct.mk R Rₛ P 1) Rₛ b
  refine ⟨a, ha, fun A _ _ _ M _ _ _ _ f _ ↦ ?_⟩
  -- Transport the basis `b'` of `L ⊗ P`, for `L` the standard localization, to
  -- `M ≅ A ⊗[L] (L ⊗ P)`.
  let L := Localization.Away a
  let eA : L ≃ₐ[R] A := IsLocalization.algEquiv (.powers a) L A
  let _ : Algebra L A := eA.toRingHom.toAlgebra
  have : IsScalarTower R L A := .of_algebraMap_eq fun x ↦ (eA.commutes x).symm
  have hcomp := (IsLocalizedModule.isBaseChange (.powers a) L
    (LocalizedModule.mkLinearMap (.powers a) P)).comp
    (TensorProduct.isBaseChange L (LocalizedModule.Away a P) A)
  exact ⟨(b'.baseChange A).map (hcomp.equiv.symm.trans
    (IsLocalizedModule.isBaseChange (.powers a) A f).equiv)⟩

/-- **A projective module of constant rank is free after inverting a non-zero-divisor.** Over a
ring `R` whose total ring of fractions is semilocal, for instance a Noetherian ring, a finitely
generated projective module `P` of constant rank `r` becomes free of rank `r` after inverting
some non-zero-divisor `a`: every localization `M` of `P` at the powers of `a`, over any
localization `A` of `R` at the powers of `a`, has a basis indexed by `Fin r`. Over the semilocal
total ring of fractions `P` is free, and its basis spreads out to the localization at a single
element (`TauCeti.exists_mem_basis_of_isLocalizedModule_of_basis`). -/
theorem exists_mem_nonZeroDivisors_basis_of_isLocalizedModule
    [Finite (MaximalSpectrum (FractionRing R))]
    (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
    [Module.Projective R P] {r : ℕ} (hP : ∀ p, Module.rankAtStalk (R := R) P p = r) :
    ∃ a ∈ nonZeroDivisors R, ∀ (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away a A]
      (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
      (f : P →ₗ[R] M) [IsLocalizedModule.Away a f], Nonempty (Module.Basis (Fin r) A M) := by
  let Q := FractionRing R
  -- Over the semilocal ring `Q`, the module `Q ⊗ P` of constant rank `r` is `Q^r`.
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq Q (Q ⊗[R] P) r fun p ↦ by
    rw [Module.finrank_quotient_tensorProduct_eq_rankAtStalk, Module.rankAtStalk_baseChange, hP]
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  exact exists_mem_basis_of_isLocalizedModule_of_basis (nonZeroDivisors R) Q P b

end TauCeti

namespace PrimeSpectrum

open Module
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- Let `S` be an `R`-algebra, `N` an `S`-module and `q` a prime of `S` lying over the prime `p`
of `R`. If `N` is free over `R` at `p`, then its localization `N_q` (any `S`-module `P` with an
`S`-linear localization map `N → P` at `q`) is flat over `R`. -/
theorem flat_of_isLocalizedModule_of_comap_mem_freeLocus {S N P : Type*} [CommSemiring S]
    [Algebra R S] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommMonoid P] [Module R P] [Module S P] [IsScalarTower R S P] (q : PrimeSpectrum S)
    (g : N →ₗ[S] P) [IsLocalizedModule q.asIdeal.primeCompl g]
    (hq : q.comap (algebraMap R S) ∈ freeLocus R N) :
    Flat R P := by
  let p := q.comap (algebraMap R S)
  let U := Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl
  have hU : U ≤ q.asIdeal.primeCompl := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  -- `N_U` is the localization of `N` at `p` over `R`, hence flat over `R`.
  let f₁ := LocalizedModule.mkLinearMap U N
  have := IsLocalizedModule.restrictScalars (R := R) p.asIdeal.primeCompl f₁
  have : Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl N) :=
    mem_freeLocus.mp hq
  have : Flat R (LocalizedModule p.asIdeal.primeCompl N) :=
    Flat.trans R (Localization.AtPrime p.asIdeal) _
  have : Flat R (LocalizedModule U N) := Flat.of_linearEquiv
    (IsLocalizedModule.iso p.asIdeal.primeCompl (f₁.restrictScalars R)).symm
  -- `P` is the further localization `S_q ⊗[S] N_U`, flat over `R` since `S_q` is flat over `S`.
  let C := Localization.AtPrime q.asIdeal
  have : Flat R (C ⊗[S] LocalizedModule U N) := Flat.tensorProduct_of_flat C
  have : IsLocalizedModule q.asIdeal.primeCompl (TensorProduct.mk S C (LocalizedModule U N) 1) :=
    (isLocalizedModule_iff_isBaseChange q.asIdeal.primeCompl C _).mpr
      (TensorProduct.isBaseChange S _ C)
  exact Flat.of_linearEquiv ((IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
    (TensorProduct.mk S C (LocalizedModule U N) 1)
    (IsLocalizedModule.liftOfLE U q.asIdeal.primeCompl hU f₁ g)).symm.restrictScalars R)

/-- If a base prime belongs to the free locus of an algebra, that algebra is flat
over the base after localizing at any prime above it. -/
theorem flat_localization_of_comap_mem_freeLocus {S : Type*} [CommRing S] [Algebra R S]
    (q : PrimeSpectrum S) (hq : q.comap (algebraMap R S) ∈ freeLocus R S) :
    Flat R (Localization.AtPrime q.asIdeal) :=
  flat_of_isLocalizedModule_of_comap_mem_freeLocus q (Algebra.linearMap S _) hq

end PrimeSpectrum

namespace Ideal

/-- A finitely presented flat module over a ring with preconnected spectrum vanishes if its fibre
at one prime ideal vanishes, since its rank is locally constant. -/
theorem subsingleton_of_subsingleton_fiber {R M : Type*} [CommRing R]
    [PreconnectedSpace (PrimeSpectrum R)] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Module.Flat R M] (p : Ideal R) [p.IsPrime]
    (h : Subsingleton (p.Fiber M)) : Subsingleton M := by
  have hrank_identity : Module.rankAtStalk (R := R) M
      ⟨p, inferInstance⟩ = 0 := by
    rw [Module.rankAtStalk_eq]
    exact Module.finrank_zero_of_subsingleton
  have hrank : Module.rankAtStalk (R := R) M = 0 := by
    apply funext
    intro q
    simp only [Pi.zero_apply]
    calc
      Module.rankAtStalk M q =
          Module.rankAtStalk M ⟨p, inferInstance⟩ :=
        IsLocallyConstant.apply_eq_of_preconnectedSpace
          (Module.isLocallyConstant_rankAtStalk (R := R) (M := M)) _ _
      _ = 0 := hrank_identity
  exact (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := M)).mp hrank

end Ideal
