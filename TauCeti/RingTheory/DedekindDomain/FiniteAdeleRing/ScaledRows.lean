/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import Mathlib.Data.Matrix.Mul
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal

/-!
# Away-from-level classes of row-scaled adelic lattices

For a set of places `S`, take integral matrices, scale their rows, and set their components
on `S` to zero. This is the part vanishing on `S` of any lattice obtained from the row-scaled
lattice by a left matrix action that is the identity off `S`. In particular the away-from-level
coset count in a two-edge theta lift does not require the matrix calculation at the level places.
A common denominator for the row factors off `S` bounds the classes modulo integral matrices.

The application is the away-lattice quotient in `New/UpperBound/Seesaw/NeighbourLattice.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public noncomputable section

open scoped Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K r c : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Integral matrices (indexed by row-column pairs), with row factors `κ` and with their
components on `S` set to zero. -/
def awayRowLattice (S : Set (HeightOneSpectrum R)) (κ : r → 𝔸ᶠ[R, K]) (c : Type*) :
    AddSubgroup (r × c → 𝔸ᶠ[R, K]) :=
  (piIntegralAdeles R K (r × c)).map
    (AddMonoidHom.mulLeft (fun ij ↦ indicatorOne Sᶜ * κ ij.1))

/-- Membership in the away lattice means being a row-scaled integral array, cut off `S`. -/
theorem mem_awayRowLattice_iff {S : Set (HeightOneSpectrum R)} {κ : r → 𝔸ᶠ[R, K]}
    {x : r × c → 𝔸ᶠ[R, K]} :
    x ∈ awayRowLattice S κ c ↔ ∃ z ∈ piIntegralAdeles R K (r × c),
      ∀ ij, x ij = indicatorOne Sᶜ * κ ij.1 * z ij := by
  rw [awayRowLattice, AddSubgroup.mem_map]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ eq_comm.trans funext_iff

/-- The away lattice of the row factors is exactly the part vanishing at `S` of the lattice
obtained by left multiplication by `γ`, provided `γ` is the identity off `S`. No invertibility
or integrality of `γ` on `S` is needed. -/
theorem mem_awayRowLattice_iff_exists_mulVec [Fintype r] [DecidableEq r]
    {S : Set (HeightOneSpectrum R)} {κ : r → 𝔸ᶠ[R, K]} (γ : Matrix r r 𝔸ᶠ[R, K])
    (hγ : ∀ v ∉ S, γ.map (fun a ↦ a v) = 1) {x : r × c → 𝔸ᶠ[R, K]} :
    x ∈ awayRowLattice S κ c ↔ (∀ ij v, v ∈ S → x ij v = 0) ∧
      ∃ z ∈ piIntegralAdeles R K (r × c),
        ∀ i j, x (i, j) = (γ *ᵥ fun k ↦ κ k * z (k, j)) i := by
  have hmap (z : r → 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) (i : r) :
      ((γ *ᵥ z) i) v = ((γ.map (fun a ↦ a v)) *ᵥ fun k ↦ z k v) i := by
    let ev : 𝔸ᶠ[R, K] →+* v.adicCompletion K :=
      RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum R ↦ w.adicCompletion K) v
    exact ev.map_mulVec γ z i
  have hmul (z : r → 𝔸ᶠ[R, K]) (v : HeightOneSpectrum R) (hv : v ∉ S) (i : r) :
      ((γ *ᵥ z) i) v = z i v := by
    rw [hmap, hγ v hv, Matrix.one_mulVec]
  rw [mem_awayRowLattice_iff]
  constructor
  · rintro ⟨z, hz, hx⟩
    have hz' : (fun ij ↦ indicatorOne (K := K) Sᶜ * z ij) ∈ piIntegralAdeles R K (r × c) :=
      mem_piIntegralAdeles.mpr fun ij ↦
        mul_mem (indicatorOne_mem_integralAdeles _) (mem_piIntegralAdeles.mp hz ij)
    refine ⟨fun ij v hv ↦ by simp [hx ij, Set.notMem_compl_iff.mpr hv], _, hz', fun i j ↦ ?_⟩
    apply ext K
    intro v
    by_cases hv : v ∈ S
    · rw [hmap]
      simp [hx (i, j), Set.notMem_compl_iff.mpr hv, Matrix.mulVec, dotProduct]
    · rw [hmul _ v hv i]
      simp [hx (i, j), Set.mem_compl hv]
  · rintro ⟨hzero, z, hz, hx⟩
    refine ⟨z, hz, fun ⟨i, j⟩ ↦ ext K fun v ↦ ?_⟩
    by_cases hv : v ∈ S
    · simp [hzero (i, j) v hv, Set.notMem_compl_iff.mpr hv]
    · rw [hx i j, hmul _ v hv i]
      simp [Set.mem_compl hv]

/-- If `a * κ ij.1` is integral at every place outside `S`, then `a * x ij` is integral for every
`x ∈ awayRowLattice S κ c`. -/
theorem mul_mem_integralAdeles_of_mem_awayRowLattice {S : Set (HeightOneSpectrum R)}
    {κ : r → 𝔸ᶠ[R, K]} {x : r × c → 𝔸ᶠ[R, K]} (hx : x ∈ awayRowLattice S κ c)
    (ij : r × c) {a : 𝔸ᶠ[R, K]}
    (ha : ∀ v ∉ S, (a * κ ij.1) v ∈ v.adicCompletionIntegers K) :
    a * x ij ∈ integralAdeles R K := by
  obtain ⟨z, hz, hxz⟩ := mem_awayRowLattice_iff.mp hx
  rw [mem_integralAdeles]
  intro v
  have hzv := mem_integralAdeles.mp (mem_piIntegralAdeles.mp hz ij) v
  by_cases hv : v ∈ S
  · simp [hxz ij, Set.notMem_compl_iff.mpr hv]
  · simpa [hxz ij, Set.mem_compl hv, mul_assoc] using mul_mem (ha v hv) hzv

/-- When `κ'` is a pointwise left inverse of `κ` off `S`, a matrix vanishing on `S` lies in
`awayRowLattice S κ c` iff `κ' ij.1 * x ij` is integral for every entry `ij`. -/
theorem mem_awayRowLattice_iff_forall_mul_mem_integralAdeles
    {S : Set (HeightOneSpectrum R)} {κ κ' : r → 𝔸ᶠ[R, K]}
    (hκ : ∀ i v, v ∉ S → (κ' i * κ i) v = 1)
    {x : r × c → 𝔸ᶠ[R, K]} (hx : ∀ ij v, v ∈ S → x ij v = 0) :
    x ∈ awayRowLattice S κ c ↔ ∀ ij, κ' ij.1 * x ij ∈ integralAdeles R K := by
  constructor
  · intro hxmem ij
    exact mul_mem_integralAdeles_of_mem_awayRowLattice hxmem ij fun v hv ↦ by
      rw [hκ ij.1 v hv]
      exact one_mem _
  · intro h
    refine mem_awayRowLattice_iff.mpr
      ⟨fun ij ↦ κ' ij.1 * x ij, mem_piIntegralAdeles.mpr h, fun ij ↦ ext K fun v ↦ ?_⟩
    by_cases hv : v ∈ S
    · simp [hx ij v hv, Set.notMem_compl_iff.mpr hv]
    · have hκv : κ ij.1 v * κ' ij.1 v = 1 := by
        rw [mul_comm]
        simpa [FiniteAdeleRing.mul_apply] using hκ ij.1 v hv
      simp [Set.mem_compl hv, ← mul_assoc, hκv]

/-- The number of classes of `awayRowLattice S κ c` modulo integral matrices divides
`Nat.card (r × c → Ô ⧸ (β))`, whenever `β ∈ Ô` clears each row factor `κ i` off `S`. -/
theorem natCard_awayRowLattice_quotient_dvd
    (S : Set (HeightOneSpectrum R)) (κ : r → 𝔸ᶠ[R, K]) (c : Type*) (β : integralAdeles R K)
    (hκ : ∀ i v, v ∉ S → ((β : 𝔸ᶠ[R, K]) * κ i) v ∈ v.adicCompletionIntegers K) :
    Nat.card (awayRowLattice S κ c ⧸
      (piIntegralAdeles R K (r × c)).addSubgroupOf (awayRowLattice S κ c)) ∣
      Nat.card (r × c → integralAdeles R K ⧸ Ideal.span {β}) := by
  rcases finite_or_infinite R with hR | hR
  · -- A finite domain is a field, so it has no height one primes and `𝔸ᶠ[R, K]` is trivial.
    have : IsEmpty (HeightOneSpectrum R) := ⟨fun v ↦ Ring.not_isField_iff_exists_prime.2
      ⟨_, v.ne_bot, v.isPrime⟩ (Finite.isField_of_domain R)⟩
    have : Subsingleton 𝔸ᶠ[R, K] := ⟨fun _ _ ↦ FiniteAdeleRing.ext K fun v ↦ isEmptyElim v⟩
    have : Subsingleton (awayRowLattice S κ c ⧸
        (piIntegralAdeles R K (r × c)).addSubgroupOf (awayRowLattice S κ c)) :=
      Quotient.instSubsingletonQuotient (QuotientAddGroup.leftRel _)
    rw [Nat.card_unique]
    exact one_dvd _
  · by_cases hcard : (Ideal.span {β}).cardQuot = 0
    · rcases isEmpty_or_nonempty (r × c) with hE | hNE
      · have : Subsingleton (awayRowLattice S κ c ⧸
            (piIntegralAdeles R K (r × c)).addSubgroupOf (awayRowLattice S κ c)) :=
          Quotient.instSubsingletonQuotient (QuotientAddGroup.leftRel _)
        rw [Nat.card_unique]
        exact one_dvd _
      · have hInf : Infinite (integralAdeles R K ⧸ Ideal.span {β}) := by
          rw [Submodule.cardQuot_apply] at hcard
          exact (Nat.card_eq_zero.mp hcard).resolve_left (not_isEmpty_of_nonempty _)
        rw [Nat.card_eq_zero_of_infinite (α := r × c → _)]
        exact dvd_zero _
    · have hβ_reg : IsLeftRegular (β : 𝔸ᶠ[R, K]) :=
        (isUnit_coe_of_cardQuot_span_singleton_ne_zero hcard).isRegular.left
      have hdvd := relIndex_piIntegralAdeles_dvd_card (awayRowLattice S κ c) β hβ_reg
        fun x hx ij ↦ mul_mem_integralAdeles_of_mem_awayRowLattice hx ij (hκ ij.1)
      rwa [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at hdvd

/-- Choose one away-lattice representative of each class modulo integral matrices. Their
number divides the number of matrices over `Ô/(β)` if `β` clears each row factor off `S`. -/
theorem exists_finset_awayRowLattice_representatives
    [Ring.HasFiniteQuotients R] [Finite r] [Finite c]
    (S : Set (HeightOneSpectrum R)) (κ : r → 𝔸ᶠ[R, K]) (β : integralAdeles R K)
    (hβ : IsUnit (β : 𝔸ᶠ[R, K]))
    (hκ : ∀ i v, v ∉ S → ((β : 𝔸ᶠ[R, K]) * κ i) v ∈ v.adicCompletionIntegers K) :
    ∃ t : Finset (awayRowLattice S κ c),
      t.card ∣ Nat.card (r × c → integralAdeles R K ⧸ Ideal.span {β}) ∧
        ∀ x : awayRowLattice S κ c, ∃! y, y ∈ t ∧
          x.val - y.val ∈ piIntegralAdeles R K (r × c) :=
  exists_finset_sub_mem_piIntegralAdeles _ β hβ fun _ hx ij ↦
    mul_mem_integralAdeles_of_mem_awayRowLattice hx ij (hκ ij.1)

end IsDedekindDomain.FiniteAdeleRing
