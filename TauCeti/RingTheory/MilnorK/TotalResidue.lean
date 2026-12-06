/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.Data.DFinsupp.Basic

/-!
# Finite support of the residues and the total residue of Milnor K-theory

Let `(v_i)_{i ∈ ι}` be a family of `ℤᵐ⁰`-valued valuations on a field `F` of **finite character**:
every `f ∈ Fˣ` has nonzero order `ord_{v_i} f` at only finitely many members. The places of an
algebraic function field (`TauCeti.Place.finite_setOf_ord_ne_zero`) and the height-one primes of a
Dedekind domain with fraction field `F`
(`IsDedekindDomain.HeightOneSpectrum.finite_setOfPred_valuation_ne_one`) are such families. Fix
`t_i ∈ Fˣ` of order one at `v_i`; the residue `∂_i : K_*ᴹ(F) → K_*ᴹ(k_i)` to the Milnor K-ring of
the residue field (`Valuation.milnorResidue`) does not depend on this choice.

The residue at `v` kills every integer combination of symbols whose entries have order zero at `v`
(`Valuation.milnorResidue_eq_zero_of_mem_span`). So the residues of
`x = ∑_j n_j {f_{j,1}, …, f_{j,n}}` vanish outside the union of the sets
`{i | ord_{v_i} f_{j,k} ≠ 0}`, which is finite for a family of finite character. As the symbols
span `K_*ᴹ(F)`, every class has nonzero residue at only finitely many members. The support can be
strictly smaller than this union: `{2, -1} = {2, 1 - 2}` vanishes in `K_2ᴹ(ℚ)` although `2` has
nonzero order at the prime `2`.

This finiteness, which makes the maps into the direct sums of Weibel's Theorems III.6.5 and III.7.4
well defined, makes the residues into one additive map `∂ : K_*ᴹ(F) → ⨁_i K_*ᴹ(k_i)` to the
dependent direct sum (`TauCeti.MilnorK.totalResidue`). It is not the direct sum of the coordinate
maps: each class has finite support, while infinitely many of the maps `∂_i` can be nonzero. It
lowers degrees by one. Its coordinates on `{f}` are the orders `ord_{v_i} f`
(`Valuation.milnorResidue_ofUnit`), and on `{f, g}` the tame symbols
(`Valuation.milnorResidue_ofUnit_mul_ofUnit`), whose finite support is
`TauCeti.finite_setOf_tameSymbol_ne_one`.

## Main definitions

* `TauCeti.MilnorK.totalResidue v t ht hfin`: the total residue `K_*ᴹ(F) → ⨁_i K_*ᴹ(k_i)` of a
  family of valuations of finite character.

## Main results

* `TauCeti.MilnorK.setOf_milnorResidue_ne_zero_subset`: the residues of an integer combination of
  symbols vanish outside the union of the supports of the orders of its entries.
* `TauCeti.MilnorK.finite_setOf_milnorResidue_ne_zero`: **finite support of the residues**.
* `TauCeti.MilnorK.totalResidue_apply`: the coordinates of the total residue are the residues.
* `TauCeti.MilnorK.totalResidue_eq_totalResidue`: it does not depend on the elements of order one.
* `TauCeti.MilnorK.eq_totalResidue_iff`: the total residue is the only additive map with these
  coordinates.
* `TauCeti.MilnorK.ker_totalResidue`: its kernel is the intersection of the kernels of the
  residues.
* `TauCeti.MilnorK.support_totalResidue_subset`: the support of the total residue of an integer
  combination of symbols lies in the union of the order supports of its entries.
* `TauCeti.MilnorK.totalResidue_apply_mem_degree`: it lowers degrees by one.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Localization Theorem III.6.5 (p. 236) and Theorem III.7.4 (p. 247).
-/

public section

open scoped DirectSum WithZero

namespace TauCeti.MilnorK

variable {F ι : Type*} [Field F] (v : ι → Valuation F ℤᵐ⁰) (t : ι → Fˣ)
  (ht : ∀ i, (v i).ord (t i : F) = 1)

/-- **The residues of an integer combination of symbols vanish off the supports of its entries.**
If `x` lies in the span of the symbols of a set `L` of lists of units, then `∂_i x = 0` for every
`i` at which all entries of all lists in `L` have order zero. -/
theorem setOf_milnorResidue_ne_zero_subset {L : Set (List Fˣ)} {x : MilnorK F}
    (hx : x ∈ Submodule.span ℤ (symbol '' L)) :
    {i | (v i).milnorResidue (t i) (ht i) x ≠ 0} ⊆
      ⋃ l ∈ L, ⋃ f ∈ l, {i | (v i).ord (f : F) ≠ 0} := by
  intro i hi
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h
  exact hi ((v i).milnorResidue_eq_zero_of_mem_span (t i) (ht i) h hx)

/-- The residues of a symbol `{f₁, …, fₙ}` vanish at every member at which all entries `fₖ` have
order zero. The support can contain members at which only one entry has nonzero order: over `ℚ`,
`∂_5{2, 5} = {2} ≠ 0`. -/
theorem setOf_milnorResidue_symbol_ne_zero_subset (l : List Fˣ) :
    {i | (v i).milnorResidue (t i) (ht i) (symbol l) ≠ 0} ⊆
      ⋃ f ∈ l, {i | (v i).ord (f : F) ≠ 0} := by
  simpa using setOf_milnorResidue_ne_zero_subset v t ht
    (Submodule.subset_span ⟨l, Set.mem_singleton l, rfl⟩)

/-- **Finite support of the residues.** For a family of valuations of finite character, every class
`x ∈ K_*ᴹ(F)` has nonzero residue at only finitely many members. -/
theorem finite_setOf_milnorResidue_ne_zero
    (hfin : ∀ f : Fˣ, {i | (v i).ord (f : F) ≠ 0}.Finite) (x : MilnorK F) :
    {i | (v i).milnorResidue (t i) (ht i) x ≠ 0}.Finite := by
  induction x using induction_on_symbol with
  | symbol l =>
    exact (l.finite_toSet.biUnion fun f _ ↦ hfin f).subset
      (setOf_milnorResidue_symbol_ne_zero_subset v t ht l)
  | zero => simp
  | add x y hx hy =>
    refine (hx.union hy).subset fun i hi ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h hi
    exact hi (by rw [map_add, h.1, h.2, add_zero])
  | zsmul n x hx =>
    refine hx.subset fun i hi h ↦ hi ?_
    rw [map_zsmul, h, smul_zero]

variable (hfin : ∀ f : Fˣ, {i | (v i).ord (f : F) ≠ 0}.Finite)

/-- The **total residue** `∂ : K_*ᴹ(F) → ⨁_i K_*ᴹ(k_i)` of a family of valuations of finite
character: the additive map to the dependent direct sum whose `i`-th coordinate is the residue
`∂_i` (`TauCeti.MilnorK.totalResidue_apply`). It is well defined by the finite support of the
residues, and it does not depend on the elements `t_i` of order one
(`TauCeti.MilnorK.totalResidue_eq_totalResidue`). -/
noncomputable def totalResidue :
    MilnorK F →+ ⨁ i, MilnorK (IsLocalRing.ResidueField (v i).valuationSubring) where
  toFun x := DFinsupp.ofSupportFinite (fun i ↦ (v i).milnorResidue (t i) (ht i) x)
    (finite_setOf_milnorResidue_ne_zero v t ht hfin x)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The `i`-th coordinate of the total residue is the residue `∂_i`. -/
@[simp]
theorem totalResidue_apply (x : MilnorK F) (i : ι) :
    totalResidue v t ht hfin x i = (v i).milnorResidue (t i) (ht i) x :=
  DFinsupp.ofSupportFinite_apply _ _ i

/-- **The total residue does not depend on the elements of order one.** -/
theorem totalResidue_eq_totalResidue (t' : ι → Fˣ) (ht' : ∀ i, (v i).ord (t' i : F) = 1) :
    totalResidue v t' ht' hfin = totalResidue v t ht hfin := by
  ext x i
  simp [(v i).milnorResidue_eq_milnorResidue (t i) (ht i) (t' i) (ht' i)]

/-- **The total residue is determined by its coordinates**: an additive map to the direct sum is the
total residue exactly when its `i`-th coordinate is the residue `∂_i` for every `i`. -/
theorem eq_totalResidue_iff
    {φ : MilnorK F →+ ⨁ i, MilnorK (IsLocalRing.ResidueField (v i).valuationSubring)} :
    φ = totalResidue v t ht hfin ↔ ∀ x i, φ x i = (v i).milnorResidue (t i) (ht i) x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl x i
    exact totalResidue_apply v t ht hfin x i
  · ext x i
    simp [h]

/-- The total residue of `x` vanishes exactly when every residue of `x` does. -/
theorem totalResidue_eq_zero_iff {x : MilnorK F} :
    totalResidue v t ht hfin x = 0 ↔ ∀ i, (v i).milnorResidue (t i) (ht i) x = 0 := by
  simp [DirectSum.ext_iff]

/-- The kernel of the total residue is the intersection of the kernels of the residues. -/
theorem ker_totalResidue :
    (totalResidue v t ht hfin).ker = ⨅ i, ((v i).milnorResidue (t i) (ht i)).ker := by
  ext x
  simp [AddSubgroup.mem_iInf, totalResidue_eq_zero_iff]

/-- **The support of the total residue of an integer combination of symbols** lies in the union of
the order supports of its entries: if `x` lies in the span of the symbols of a set `L` of lists of
units, then `∂ x` is supported on the members at which some entry of some list in `L` has nonzero
order. Equality need not hold. -/
theorem support_totalResidue_subset [DecidableEq ι]
    [∀ i (y : MilnorK (IsLocalRing.ResidueField (v i).valuationSubring)), Decidable (y ≠ 0)]
    {L : Set (List Fˣ)} {x : MilnorK F} (hx : x ∈ Submodule.span ℤ (symbol '' L)) :
    ↑(totalResidue v t ht hfin x).support ⊆ ⋃ l ∈ L, ⋃ f ∈ l, {i | (v i).ord (f : F) ≠ 0} :=
  fun i hi ↦ setOf_milnorResidue_ne_zero_subset v t ht hx (by simpa using hi)

/-- The total residue lowers degrees by one: the coordinates of the total residue of
`x ∈ K_{n+1}ᴹ(F)` lie in `K_nᴹ(k_i)`. -/
theorem totalResidue_apply_mem_degree {n : ℕ} {x : MilnorK F} (hx : x ∈ degree F (n + 1))
    (i : ι) : totalResidue v t ht hfin x i ∈ degree _ n := by
  rw [totalResidue_apply]
  exact (v i).milnorResidue_mem_degree (t i) (ht i) hx

end TauCeti.MilnorK
