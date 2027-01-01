/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator
public import Mathlib.Data.Matrix.Mul
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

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

/-- With common integral denominator `β` off `S`, the relative index of integral matrices in
`awayRowLattice S κ c` divides the cardinality of the `(r × c)`-fold product of `Ô/(β)`. -/
theorem relIndex_awayRowLattice_dvd_card (S : Set (HeightOneSpectrum R)) (κ : r → 𝔸ᶠ[R, K])
    (c : Type*) (β : integralAdeles R K)
    (hκ : ∀ i v, v ∉ S → ((β : 𝔸ᶠ[R, K]) * κ i) v ∈ v.adicCompletionIntegers K) :
    (piIntegralAdeles R K (r × c)).relIndex (awayRowLattice S κ c) ∣
      Nat.card (r × c → integralAdeles R K ⧸ Ideal.span {β}) := by
  by_cases hreg : IsLeftRegular (β : 𝔸ᶠ[R, K])
  · refine relIndex_piIntegralAdeles_dvd_card _ β hreg fun x hx ij ↦ ?_
    obtain ⟨z, hz, hxz⟩ := mem_awayRowLattice_iff.mp hx
    rw [mem_integralAdeles]
    intro v
    have hzv := mem_integralAdeles.mp (mem_piIntegralAdeles.mp hz ij) v
    by_cases hv : v ∈ S
    · simp [hxz ij, Set.notMem_compl_iff.mpr hv]
    · simpa [hxz ij, Set.mem_compl hv, mul_assoc] using mul_mem (hκ ij.1 v hv) hzv
  · rcases isEmpty_or_nonempty (r × c) with hemp | hne
    · have : Subsingleton (awayRowLattice S κ c ⧸
          (piIntegralAdeles R K (r × c)).addSubgroupOf (awayRowLattice S κ c)) :=
        ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
          congrArg QuotientAddGroup.mk (Subsingleton.elim a b)⟩
      rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, Nat.card_unique]
      exact one_dvd _
    · have hzero : ∃ v : HeightOneSpectrum R, (β : 𝔸ᶠ[R, K]) v = 0 := by
        by_contra hall
        push Not at hall
        refine hreg fun a b hab ↦ ext K fun v ↦ ?_
        have hv := congrArg (fun x : 𝔸ᶠ[R, K] ↦ x v) hab
        rw [mul_apply, mul_apply] at hv
        exact mul_left_cancel₀ (hall v) hv
      obtain ⟨v, hv⟩ := hzero
      have hker : Ideal.span {β} ≤ RingHom.ker (integralProj K v) :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Subtype.ext ((coe_integralProj_apply v β).trans hv)))
      have hsurj : Function.Surjective (Ideal.Quotient.lift (Ideal.span {β}) (integralProj K v)
          fun _ ha ↦ RingHom.mem_ker.mp (hker ha)) := fun y ↦ by
        classical
        let a : integralAdeles R K :=
          ⟨integralEmbedding (Function.update 0 v y), by
            rw [← SetLike.mem_coe, ← range_integralEmbedding]
            exact ⟨_, rfl⟩⟩
        refine ⟨Ideal.Quotient.mk _ a, ?_⟩
        rw [Ideal.Quotient.lift_mk]
        exact Subtype.ext (by simp [a, coe_integralProj_apply, integralEmbedding_apply])
      have hinf_v : Infinite (v.adicCompletionIntegers K) := by
        obtain ⟨ϖ, hϖ⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
        refine Infinite.of_injective
          (fun n : ℕ ↦ (⟨ϖ, hϖ.le.trans (by simp)⟩ : v.adicCompletionIntegers K) ^ n)
          fun m n h ↦ ?_
        have hval := congrArg
          (fun x : v.adicCompletionIntegers K ↦ Valued.v (x : v.adicCompletion K)) h
        simp only [SubmonoidClass.coe_pow, map_pow, hϖ, ← WithZero.exp_nsmul, smul_neg,
          nsmul_eq_mul, mul_one, WithZero.exp_inj] at hval
        omega
      have : Infinite (integralAdeles R K ⧸ Ideal.span {β}) :=
        Infinite.of_surjective _ hsurj
      have : Infinite (r × c → integralAdeles R K ⧸ Ideal.span {β}) :=
        Pi.infinite_of_right
      rw [Nat.card_eq_zero_of_infinite]
      exact dvd_zero _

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
          x.val - y.val ∈ piIntegralAdeles R K (r × c) := by
  apply exists_finset_sub_mem_piIntegralAdeles _ β hβ
  intro x hx ij
  obtain ⟨z, hz, hxz⟩ := mem_awayRowLattice_iff.mp hx
  rw [mem_integralAdeles]
  intro v
  have hzv := mem_integralAdeles.mp (mem_piIntegralAdeles.mp hz ij) v
  by_cases hv : v ∈ S
  · simp [hxz ij, Set.notMem_compl_iff.mpr hv]
  · simpa [hxz ij, Set.mem_compl hv, mul_assoc] using mul_mem (hκ ij.1 v hv) hzv

end IsDedekindDomain.FiniteAdeleRing
