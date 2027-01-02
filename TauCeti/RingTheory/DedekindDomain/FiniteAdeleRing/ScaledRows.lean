/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import Mathlib.Data.Matrix.Mul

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

/-- If `β` clears every row factor `κ i` away from `S`, then multiplying any element of
`awayRowLattice S κ c` by `β` produces integral entries. -/
theorem mul_mem_integralAdeles_of_mem_awayRowLattice {S : Set (HeightOneSpectrum R)}
    {κ : r → 𝔸ᶠ[R, K]} {β : integralAdeles R K}
    (hκ : ∀ i v, v ∉ S → ((β : 𝔸ᶠ[R, K]) * κ i) v ∈ v.adicCompletionIntegers K)
    {x : r × c → 𝔸ᶠ[R, K]} (hx : x ∈ awayRowLattice S κ c) (ij : r × c) :
    (β : 𝔸ᶠ[R, K]) * x ij ∈ integralAdeles R K := by
  obtain ⟨z, hz, hxz⟩ := mem_awayRowLattice_iff.mp hx
  rw [mem_integralAdeles]
  intro v
  have hzv := mem_integralAdeles.mp (mem_piIntegralAdeles.mp hz ij) v
  by_cases hv : v ∈ S
  · simp [hxz ij, Set.notMem_compl_iff.mpr hv]
  · simpa [hxz ij, Set.mem_compl hv, mul_assoc] using mul_mem (hκ ij.1 v hv) hzv

/-- With common integral denominator `β` off `S`, the relative index of integral matrices in
`awayRowLattice S κ c` divides the `Nat.card` of the `(r × c)`-fold product of `Ô/(β)`. The
right-hand side is `Nat.card`, which is `0` (so the divisibility is trivial) when the matrix set is
infinite, for example when `β` vanishes at a place and `r × c` is nonempty. -/
theorem relIndex_awayRowLattice_dvd_card (S : Set (HeightOneSpectrum R)) (κ : r → 𝔸ᶠ[R, K])
    (c : Type*) (β : integralAdeles R K)
    (hκ : ∀ i v, v ∉ S → ((β : 𝔸ᶠ[R, K]) * κ i) v ∈ v.adicCompletionIntegers K) :
    (piIntegralAdeles R K (r × c)).relIndex (awayRowLattice S κ c) ∣
      Nat.card (r × c → integralAdeles R K ⧸ Ideal.span {β}) :=
  relIndex_piIntegralAdeles_dvd_card _ β fun _ hx ij ↦
    mul_mem_integralAdeles_of_mem_awayRowLattice hκ hx ij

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
    mul_mem_integralAdeles_of_mem_awayRowLattice hκ hx ij

end IsDedekindDomain.FiniteAdeleRing
