/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuationIndependent
import Mathlib.Data.Finset.Lattice.Prod
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.RingTheory.Algebraic.LinearIndependent
import TauCeti.RingTheory.Valuation.LinearIndependent
import TauCeti.RingTheory.Valuation.Orthogonality
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The fundamental inequality for an extension of valued fields

Let `vL` be a valuation on a field `L` extending a valuation `vK` on a subfield `K`, with valuation
rings `K₀` and `L₀`. Elements of `L₀` whose residues are linearly independent over the residue
field of `K` behave like an orthonormal family: a combination `∑ cᵢ yᵢ` with `cᵢ ∈ K` has the
value of its largest coefficient (`Valuation.HasExtension.map_sum_smul_eq_sup`). Hence such elements
are linearly independent over `K`, and the residue degree `[k_L : k_K]` is at most the degree
`[L : K]`.

Multiplying them by elements whose values lie in distinct cosets of the value group of `K` keeps
the products valuation independent, hence linearly independent: in a combination, group the terms
by the first factor; each group has the largest value of its terms, which is the value of an
element of `K` times the value of its first factor, so the nonzero groups have pairwise distinct
values and the combination has the largest of them. This gives the **fundamental inequality**
`[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]` for a finite extension, where `Γ_K` is the subgroup of values
of elements of `K` in the value group `Γ_L` of `vL`.

For an algebraic extension `L / K` the residue extension `k_L / k_K` is algebraic by the
independence statements above: if the residue of `y ∈ L₀` were transcendental over `k_K`, then
arbitrarily many powers of `y` would be linearly independent over `K`. The companion statement
that `Γ_L / Γ_K` is torsion, `Valuation.isMulTorsion_quotient_valueGroup`, is in
`TauCeti.RingTheory.Valuation.Ramification.Idx`.

## Main results

* `Valuation.HasExtension.rank_residueField_le_rank`: `rank_{k_K} k_L ≤ rank_K L`, and
  `Valuation.HasExtension.finrank_residueField_le_finrank`: `[k_L : k_K] ≤ [L : K]` when `L / K`
  is finite.
* `Valuation.HasExtension.valuationIndependent_mul_of_linearIndependent_residue`: products of
  elements with values in distinct cosets of `Γ_K` with elements of `L₀` whose residues are
  linearly independent over the residue field of `K` are valuation independent.
* `Valuation.HasExtension.linearIndependent_mul_of_linearIndependent_residue`: products of
  elements with values in distinct cosets of `Γ_K` with elements of `L₀` whose residues are
  linearly independent over the residue field of `K` are linearly independent.
* `Valuation.HasExtension.exists_valuationIndependent_mul`: a standard valuation independent family,
  of products of representatives of `Γ_L / Γ_K` with residually independent units.
* `Valuation.HasExtension.exists_valuationIndependent_fin`: an extension with `Γ_L / Γ_K` finite
  contains a valuation independent family of `[Γ_L : Γ_K] · finrank k_K k_L` nonzero elements.
* `Valuation.HasExtension.ramificationIdx_mul_finrank_residueField_le_finrank`: the fundamental
  inequality `[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]`.
* `Valuation.HasExtension.isAlgebraic_residue` and the instance
  `Valuation.HasExtension.isAlgebraic_residueField`: for `L / K` algebraic, `k_L / k_K` is
  algebraic.
* `ValuationSubring.perfectField_residueField_of_comap_eq`: hence a valuation subring of an
  algebraic extension lying over one with perfect residue field has perfect residue field.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, Proposition 3.19.
* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005,
  Corollary 3.2.3.
* N. Bourbaki, *Commutative Algebra*, Chapter VI, §8, no. 1.
-/

public section

open IsLocalRing Module

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

local notation "K₀" => vK.valuationSubring
local notation "L₀" => vL.valuationSubring

/-- **The residue degree is at most the degree**, as cardinals:
`rank_{k_K} k_L ≤ rank_K L`. -/
theorem rank_residueField_le_rank :
    Module.rank (ResidueField K₀) (ResidueField L₀) ≤ Module.rank K L := by
  let b := Module.Free.chooseBasis (ResidueField K₀) (ResidueField L₀)
  choose y hy using fun i ↦ residue_surjective (b i)
  rw [← b.mk_eq_rank'']
  refine (linearIndependent_of_linearIndependent_residue vK vL (y := y) ?_).cardinal_le_rank
  simpa only [hy] using b.linearIndependent

/-- The residue field extension of a finite extension of valued fields is finite. -/
instance finite_residueField [Module.Finite K L] :
    Module.Finite (ResidueField K₀) (ResidueField L₀) :=
  rank_lt_aleph0_iff.1 ((rank_residueField_le_rank vK vL).trans_lt (rank_lt_aleph0 K L))

/-- **The residue degree is at most the degree**: `[k_L : k_K] ≤ [L : K]`. -/
theorem finrank_residueField_le_finrank [Module.Finite K L] :
    finrank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L := by
  have h := rank_residueField_le_rank vK vL
  rw [← finrank_eq_rank, ← finrank_eq_rank] at h
  exact_mod_cast h

/-- **Value-coset representatives times residually independent elements are valuation
independent.** Let `x k ∈ L` have nonzero values `g k` whose classes modulo the value group of `K`
are pairwise distinct, and let the residues of `y i ∈ L₀` be linearly independent over the
residue field of `K`. Then the products `x k * y i` are valuation independent over `K`: a
combination of them has the largest value of its terms. -/
theorem valuationIndependent_mul_of_linearIndependent_residue {κ ι : Type*} {x : κ → L}
    {g : κ → vL.valueGroup} (hx : ∀ k, vL (x k) = ((g k : Γ₁ˣ) : Γ₁))
    (hg : Function.Injective fun k ↦
      QuotientGroup.mk
        (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g k))
    {y : ι → L₀} (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    vL.ValuationIndependent K fun p : κ × ι ↦ x p.1 * (y p.2 : L) := by
  classical
  -- It suffices to consider combinations indexed by products `T ×ˢ I`.
  refine valuationIndependent_of_exists_superset fun s ↦
    ⟨s.image Prod.fst ×ˢ s.image Prod.snd, fun p hp ↦ Finset.mem_product.2
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩, fun c' ↦ ?_⟩
  set T := s.image Prod.fst
  set I := s.image Prod.snd
  -- Group the terms by their first factor: the group of `k` is `x k * S k`.
  set S : κ → L := fun k ↦ ∑ i ∈ I, c' (k, i) • (y i : L)
  have hgroup : ∑ p ∈ T ×ˢ I, c' p • (x p.1 * (y p.2 : L)) = ∑ k ∈ T, x k * S k := by
    simp only [S, Finset.sum_product, Finset.mul_sum, mul_smul_comm]
  -- Each group has the largest value of its terms.
  have hy1 := map_eq_one_of_linearIndependent_residue vK vL hy
  have hvi := valuationIndependent_of_linearIndependent_residue vK vL hy
  have hS (k : κ) : vL (x k * S k) = I.sup fun i ↦ vL (c' (k, i) • (x k * (y i : L))) := by
    simp only [S, Finset.mul_sum, mul_smul_comm]
    exact (hvi.mul_left (x k)).map_sum I fun i ↦ c' (k, i)
  -- The value of each group is that of a scalar multiple of its first factor.
  have hc₀ (k : κ) : ∃ a : K, vL (x k * S k) = vL (a • x k) := by
    rcases I.eq_empty_or_nonempty with hI | hI
    · exact ⟨0, by simp [S, hI]⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup I hI fun i ↦ vL (c' (k, i) • (x k * (y i : L)))
    exact ⟨c' (k, i), by rw [hS, hi, ← smul_mul_assoc, map_mul, hy1, mul_one]⟩
  choose a ha using hc₀
  -- Nonzero groups have pairwise distinct values, so the sum has the largest of them.
  rw [hgroup, vL.map_sum_eq_sup_of_ne fun k _ k' _ hne h0 ↦ ?_, Finset.sup_product_left]
  · simp only [hS]
  have hak : a k ≠ 0 := fun h ↦ h0 (by rw [ha, h, zero_smul, map_zero])
  rw [ha, ha]
  by_cases hak' : a k' = 0
  · rwa [hak', zero_smul, map_zero, ← ha]
  exact vL.map_smul_ne_of_quotient_valueGroup hx hg hne hak hak'

/-- **Value-coset representatives times residually independent elements are linearly
independent.** Let `x k ∈ L` have nonzero values `g k` whose classes modulo the value group of
`K` are pairwise distinct, and let the residues of `y i ∈ L₀` be linearly independent over the
residue field of `K`. Then the products `x k * y i` are linearly independent over `K`. -/
theorem linearIndependent_mul_of_linearIndependent_residue {κ ι : Type*} {x : κ → L}
    {g : κ → vL.valueGroup} (hx : ∀ k, vL (x k) = ((g k : Γ₁ˣ) : Γ₁))
    (hg : Function.Injective fun k ↦
      QuotientGroup.mk
        (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g k))
    {y : ι → L₀} (hy : LinearIndependent (ResidueField K₀) fun i ↦ residue L₀ (y i)) :
    LinearIndependent K fun p : κ × ι ↦ x p.1 * (y p.2 : L) := by
  refine (valuationIndependent_mul_of_linearIndependent_residue vK vL hx hg hy).linearIndependent
    fun p ↦ ?_
  rw [← vL.ne_zero_iff, map_mul, hx, map_eq_one_of_linearIndependent_residue vK vL hy, mul_one]
  exact Units.ne_zero _

/-- **A standard valuation independent family.** An extension `L / K` of valued fields contains
elements `x q` whose values represent the classes `q` of `Γ_L / Γ_K` and elements `y j` of the
valuation ring whose residues are linearly independent over `k_K`. The number of the `y j` is
`finrank k_K k_L`: it is `[k_L : k_K]` for a finite residue extension, and `0` for an infinite one,
where the family is empty. The products `x q * y j` are nonzero and valuation independent over
`K`. -/
theorem exists_valuationIndependent_mul :
    ∃ (x : vL.valueGroup ⧸ ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup → L)
      (y : Fin (finrank (ResidueField K₀) (ResidueField L₀)) → L₀),
      (∀ q, ∃ g : vL.valueGroup, vL (x q) = ((g : Γ₁ˣ) : Γ₁) ∧ QuotientGroup.mk g = q) ∧
      LinearIndependent (ResidueField K₀) (fun j ↦ residue L₀ (y j)) ∧
      (∀ q j, x q * (y j : L) ≠ 0) ∧
      vL.ValuationIndependent K
        fun p : _ × Fin (finrank (ResidueField K₀) (ResidueField L₀)) ↦ x p.1 * (y p.2 : L) := by
  obtain ⟨x, -, hx⟩ := vL.exists_linearIndependent_quotient_valueGroup (K := K)
  choose g hg hgq using hx
  obtain ⟨B, hB⟩ := exists_linearIndependent_of_le_finrank
    (le_refl (finrank (ResidueField K₀) (ResidueField L₀)))
  choose y hy using fun j ↦ residue_surjective (B j)
  have hinj : Function.Injective fun q ↦ QuotientGroup.mk
      (s := ((vL.comap (algebraMap K L)).valueGroup).subgroupOf vL.valueGroup) (g q) :=
    fun q₁ q₂ h ↦ by simpa only [hgq] using h
  have hyli : LinearIndependent (ResidueField K₀) fun j ↦ residue L₀ (y j) := by
    simpa only [hy] using hB
  exact ⟨x, y, fun q ↦ ⟨g q, hg q, hgq q⟩, hyli,
    fun q j ↦ (linearIndependent_mul_of_linearIndependent_residue vK vL hg hinj hyli).ne_zero
      (q, j), valuationIndependent_mul_of_linearIndependent_residue vK vL hg hinj hyli⟩

/-- **A valuation independent family with `e · f` members.** An extension `L / K` of valued fields
with `Γ_L / Γ_K` finite contains a valuation independent family of `e · f` nonzero elements, where
`e = [Γ_L : Γ_K]` and `f = finrank k_K k_L`, which is `0` for an infinite residue extension. A
finite extension `L / K` satisfies the hypothesis. -/
theorem exists_valuationIndependent_fin
    [((vL.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex vL.valueGroup] :
    ∃ b : Fin (vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀)) → L,
      (∀ i, b i ≠ 0) ∧ vL.ValuationIndependent K b := by
  obtain ⟨x, y, -, -, h0, hvi⟩ := exists_valuationIndependent_mul vK vL
  let E := finProdFinEquiv.symm.trans <| Equiv.prodCongr
    (Finite.equivFinOfCardEq (natCard_quotient_valueGroup_eq_ramificationIdx (K := K) vL)).symm
    (.refl (Fin (finrank (ResidueField K₀) (ResidueField L₀))))
  exact ⟨_, fun i ↦ h0 (E i).1 (E i).2, hvi.comp E E.injective⟩

/-- **The fundamental inequality**: for a finite extension of valued fields,
`[Γ_L : Γ_K] · [k_L : k_K] ≤ [L : K]`, where `[Γ_L : Γ_K]` is `vL.ramificationIdx K`. -/
theorem ramificationIdx_mul_finrank_residueField_le_finrank [Module.Finite K L] :
    vL.ramificationIdx K * finrank (ResidueField K₀) (ResidueField L₀) ≤ finrank K L := by
  obtain ⟨b, hb, hvi⟩ := exists_valuationIndependent_fin vK vL
  simpa using (hvi.linearIndependent hb).fintype_card_le_finrank

/-- **Residues of algebraic elements are algebraic.** If `y ∈ L₀` is algebraic over `K`, its
residue is algebraic over the residue field of `K`. -/
theorem isAlgebraic_residue {y : L₀} (hy : IsAlgebraic K (y : L)) :
    IsAlgebraic (ResidueField K₀) (residue L₀ y) := by
  by_contra h
  -- The powers of the residue are independent, hence so are the powers `y ^ i`, `i ≤ d`.
  obtain ⟨d, hd⟩ := hy.exists_card_le_of_linearIndependent_pow
  have hli : LinearIndependent K fun i : Fin (d + 1) ↦ ((y ^ (i : ℕ) : L₀) : L) :=
    linearIndependent_of_linearIndependent_residue vK vL (by
      simpa only [map_pow, Function.comp_def] using
        (Transcendental.linearIndependent_pow h).comp _ Fin.val_injective)
  simpa using hd (fun i : Fin (d + 1) ↦ (i : ℕ)) (by simpa using hli)

/-- The residue field extension of an algebraic extension of valued fields is algebraic. -/
instance isAlgebraic_residueField [Algebra.IsAlgebraic K L] :
    Algebra.IsAlgebraic (ResidueField K₀) (ResidueField L₀) where
  isAlgebraic a := by
    obtain ⟨y, rfl⟩ := residue_surjective a
    exact isAlgebraic_residue vK vL (Algebra.IsAlgebraic.isAlgebraic _)

end Valuation.HasExtension

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

/-- **A perfect residue field stays perfect along an algebraic extension.** If `B` is a valuation
subring of an algebraic extension `L` of `K` lying over `A`, and the residue field of `A` is
perfect, then so is that of `B`: it is algebraic over the residue field of `A`. -/
theorem perfectField_residueField_of_comap_eq [PerfectField (ResidueField A)]
    (hB : B.comap (algebraMap K L) = A) : PerfectField (ResidueField B) := by
  have : (B.valuation.comap (algebraMap K L)).HasExtension B.valuation := ⟨.refl⟩
  have hA : (B.valuation.comap (algebraMap K L)).valuationSubring = A := by
    rw [Valuation.valuationSubring_comap, valuationSubring_valuation, hB]
  have : PerfectField (ResidueField (B.valuation.comap (algebraMap K L)).valuationSubring) :=
    PerfectField.of_ringEquiv
      (ResidueField.mapEquiv (RingEquiv.subringCongr (congrArg toSubring hA.symm)))
  have : PerfectField (ResidueField B.valuation.valuationSubring) :=
    Algebra.IsAlgebraic.perfectField
      (ResidueField (B.valuation.comap (algebraMap K L)).valuationSubring)
  exact PerfectField.of_ringEquiv (ResidueField.mapEquiv
    (RingEquiv.subringCongr (congrArg toSubring (valuationSubring_valuation B))))

end ValuationSubring
