/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.GroupTheory.Divisible.Prime
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.Valuation.Surjective

/-!
# Nonunits and domination for valuation subrings

A valuation subring `A` of a field is determined by its nonunits, and a valuation subring dominating
`A` (containing it, with every nonunit of `A` a nonunit) is `A` itself. Pulling a valuation subring
back along a field homomorphism `f` detects nonunits through `f`, so a valuation subring dominates
its pullback, and conversely a valuation subring pulls back to any valuation subring that it
dominates through `f`. An element of the pullback that `a` divides after pushing forward is already
divisible by `a` in the pullback. Units of a valuation subring stay units in any valuation subring
whose pullback contains it, and among finitely many elements of the field, not all zero, one of
largest valuation divides all the others in the valuation subring. A ring embedded in a field is
itself a field if no proper valuation subring contains its image. The valuation ring of a surjective
valuation is a proper subring once the units of its target are nontrivial. Two elements of the
valuation subring `O` of a valuation `v` have the same residue exactly when their difference has
valuation `< 1`, and, for a ring endomorphism `τ` preserving `O` and `y ∈ O` with `y − τ y` a unit,
integrality of `a + τ a`, `b + τ b` and `a + y b` forces integrality of `b`, as used for traces
along an involution of a local field.

For a group acting on `L` by ring automorphisms, the translate `g • A` of a valuation subring is
its pullback along `g⁻¹`, with units and nonunits translated accordingly; automorphisms fixing a
subfield `K` do not change the restriction to `K`.

Membership in the subring of an additive valuation is equivalent to nonnegativity.

The units of the value group are divisible as soon as, for every prime `ℓ`, every value is the
`ℓ`-th power of a value.

## Main results

* `AddValuation.mem_toValuation_valuationSubring_iff`: additive valuation subring membership.

* `ValuationSubring.comap_comap_algebraMap`: pullback along a tower of fields is transitive.
* `Valuation.HasExtension.comap_valuationSubring_eq`: the valuation subring of an extension of `v`
  restricts to that of `v`.
* `Valuation.HasExtension.of_comap_valuationSubring_eq`: conversely, a valuation extends `v` if its
  valuation subring restricts to that of `v`. `ValuationSubring.hasExtension_valuation_of_comap_eq`
  is the case of the valuations of two valuation subrings.
* `ValuationSubring.mem_nonunits_comap`: nonunits of a pulled-back valuation subring.
* `ValuationSubring.pow_mem_iff`, `ValuationSubring.pow_mem_nonunits_iff`: membership in a
  valuation subring and in its nonunits is detected by any nonzero power.
* `ValuationSubring.one_sub_mem_nonunits_iff`: if `x (1 - x)` is a nonunit, exactly one of `x` and
  `1 - x` is a nonunit.
* `ValuationSubring.valuation_eq_one_iff_mem_and_inv_mem`: a nonzero element has valuation `1`
  exactly when it and its inverse lie in the valuation subring.
* `ValuationSubring.isIntegral_iff_forall_comap_eq`: the integral closure of `O` in `L` is the
  intersection of the extensions of `O` to `L`.
* `ValuationSubring.exists_mk0_valuation_eq` and `ValuationSubring.unitsMap_valuation_surjective`:
  every unit of the value group is the valuation of a nonzero element.
* `ValuationSubring.surjective_pow_valueGroup_of_forall_prime_dvd`: every unit of the value group
  is an `n`-th power once every value is an `ℓ`-th power of a value for every prime `ℓ ∣ n`.
* `Valuation.monotone_iff_valuationSubring`: monotonicity under `v` agrees with monotonicity under
  `v.valuationSubring.valuation`.
* `Valuation.mulArchimedean_valueGroup_units_valuationSubring`: `MulArchimedean` on `Γ₀ˣ` transfers
  to `v.valuationSubring.ValueGroupˣ`.
* `Valuation.monotone_iff_valuationSubring`: monotonicity of a family of field elements under a
  valuation `v` agrees with monotonicity under the valuation of `v.valuationSubring`.
* `ValuationSubring.exists_ne_zero_and_div_mem`: among finitely many elements, not all zero, one
  is nonzero and divides all the others in `O`.
* `ValuationSubring.eq_of_le_of_nonunits_le`: a valuation subring equals any valuation subring
  dominating it.
* `ValuationSubring.exists_mem_mul_eq_one_iff`: an element of `A` has a multiple in `A` equal to
  `1` exactly when it lies outside the maximal ideal.
* `ValuationSubring.coe_mem_iff_of_le`: a nonzero element lies in a coarsening `S` of `A` exactly
  when it lies in `A` or is a unit of `S`.
* `ValuationSubring.mem_sup_iff`: the elements of `A ⊔ B` are the products `a * b` with `a ∈ A` and
  `b ∈ B`.
* `Valuation.map_le_map_of_valuationSubring_le`: a coarsening `w` of `v` is monotone in `v`, so
  `v x ≤ v y` implies `w x ≤ w y`.
* `Valuation.le_one_of_isLocalization` and `ValuationSubring.algebraMap_mem_of_isLocalization`: if
  `R` maps into `{v ≤ 1}` (resp. a valuation subring `A`) and a submonoid `M` of `R` maps into
  `{1 ≤ v}`, then the localization `S` of `R` at `M` also maps into `{v ≤ 1}` (resp. `A`).
* `ValuationSubring.valuation_eq_one_of_le`, `ValuationSubring.valuation_eq_one_of_mem_of_notMem`:
  units of `A` are units of every coarsening `B`, and so are the elements of `B` outside `A`.
* `ValuationSubring.isCoatom_toSubring`: a proper valuation subring of Krull dimension at most one
  is maximal among proper subrings, by Mathlib’s `ValuationSubring.ofLE` and
  `ValuationSubring.eq_of_lt`; `ValuationSubring.toSubring_ofLE` identifies the underlying overring.
* `ValuationSubring.isLocalHom_restrict`: a valuation subring dominates its pullback;
  `ValuationSubring.isLocalHom_algebraMap_comap` is the instance form, for the scoped algebra
  structure `ValuationSubring.algebraComap`.
* `ValuationSubring.comap_span_singleton_restrict`: divisibility in a pulled-back valuation subring
  is detected after pushing forward, so its quotient by `a` embeds into the quotient by `f a`.
* `ValuationSubring.under_maximalIdeal_comap`: for the scoped algebra structure
  `ValuationSubring.algebraComap` of `A.comap f` on `A`, the maximal ideal of `A` lies over that of
  `A.comap f`.
* `ValuationSubring.smulCommClass_comap_of_coe_smul` and
  `ValuationSubring.isInvariant_comap_of_coe_smul`: for any action of `G` on `A` restricting one on
  `L`, the actions of `G` and `A ∩ K` on `A` commute if those of `G` and `K` on `L` do, and every
  `G`-invariant element of `A` comes from `A ∩ K` if every `G`-invariant element of `L` comes from
  `K`.
* `ValuationSubring.smulCommClass_comap` and `ValuationSubring.isInvariant_comap`: the same for the
  action of `G` on a `G`-invariant `A` by restriction, as instances.
* `ValuationSubring.continuousSMul_of_isOpen_stabilizer`: if `G` acts on `L` and preserves `A`, and
  the stabilizers of the elements of `A` are open, then `G` acts continuously on the discrete `A`.
* `ValuationSubring.comap_eq_of_map_maximalIdeal_le`: a valuation subring `W` of `L` pulls back to
  a valuation subring `V` of `K` when `V` maps through a ring `S` into `W`, with its maximal ideal
  landing in an ideal of `S` that is sent into the nonunits of `W`.
* `RingHom.isField_of_forall_valuationSubring_eq_top`: a subring of a field lying in no proper
  valuation subring is a field.
* `RingHom.exists_valuationSubring_mem_and_image_subset_nonunits`: a ring map to a field whose
  kernel lies in a proper ideal `Q` maps into a valuation subring with `Q` sent to its nonunits.
* `RingHom.exists_valuationSubring_mem_and_mem_nonunits_iff`: for a ring map `φ` to a field and
  a prime `𝔭` containing its kernel, some valuation subring contains `φ(R)`, and `φ r` is a
  nonunit of it exactly when `r ∈ 𝔭`.
* `RingEquiv.valuationSubringComap`: a field isomorphism `e` restricts to a ring isomorphism from
  the pullback `O.comap e` of a valuation subring onto `O`.
* `ValuationSubring.pointwise_smul_eq_comap`: the translate `g • A` is the pullback of `A` along
  the action of `g⁻¹`.
* `ValuationSubring.comap_algebraMap_pointwise_smul`: translates of `A` by automorphisms fixing
  `K` have the same restriction to `K`.
* `ValuationSubring.isEquiv_comap_valuation`: the valuation of `A`, pulled back along `f`, is
  equivalent to the valuation of the pullback `A.comap f`; hence values for `A.comap f` compare as
  the values for `A` of the images under `f` (`ValuationSubring.valuation_comap_le_iff`,
  `ValuationSubring.valuation_comap_eq_one_iff`).
* `ValuationSubring.valuation_algebraMap_le_iff`: values of elements of `K` compare in a
  prolongation `W` of `V` to `L` as they do in `V`.
* `ValuationSubring.valuationSubringValuationEquiv`: the valuation subring of `A.valuation` is
  `A`, as a ring isomorphism.
* `ValuationSubring.exists_comap_eq`: any valuation subring extends along a field embedding.
* `ValuationSubring.integralClosure_toSubring_le_iff`: containment of the integral closure is
  equivalent to containment of the base valuation subring upon restriction.
* `ValuationSubring.isIntegral_iff_forall_algebraMap_mem`: an element is integral over a ring `R`
  exactly when it lies in every valuation subring containing the image of `R`.
* `ValuationSubring.isIntegral_iff_forall_comap_le`: the integral closure is the intersection of
  valuation subrings whose restrictions contain the base valuation subring.
* `ValuationSubring.algebraMap_integralClosure_mem`: a valuation subring whose restriction
  contains the base valuation subring contains its integral closure.
* `ValuationSubring.mem_of_isAlgebraic`: a valuation subring containing a subfield contains every
  element algebraic over it.
* `ValuationSubring.eq_top_of_forall_algebraMap_mem`: for `L` algebraic over `k`, a valuation
  subring containing `k` is all of `L`.
* `ValuationSubring.exists_fg_subalgebra_isFractionRing`: if `L` is finitely generated as a field
  over `R`, then a valuation subring of `L` containing `R` contains a finitely generated
  `R`-subalgebra with fraction field `L`, which can be chosen to contain a given finite subset.
* `ValuationSubring.valuation_algebraMap_integralClosure_le_one`: the valuation of a
  valuation subring is at most `1` on the image of the integral closure of a ring integral
  over `ℤ`.
* `Valuation.valuationSubring_ne_top_of_surjective`: for a surjective valuation from a field into
  a linearly ordered commutative group with zero `Γ₀` with `Γ₀ˣ` nontrivial, the valuation ring is
  a proper subring.
* `Valuation.residue_eq_residue_iff_sub_lt_one`: two elements of the valuation subring of `v` have
  the same reduction exactly when their difference has valuation `< 1`.
* `Valuation.exists_residue_eq_of_forall_exists_map_sub_lt`: if a zero-preserving map `f` to the
  field approximates every element of valuation `1` with an error of valuation `< 1`, then every
  residue is the residue of some `f a`.
* `Valuation.HasExtension.exists_residue_eq_algebraMap_of_forall_exists_map_sub_lt`: the same for a
  map to an extension of valued fields that approximates the elements of valuation `1` of the
  smaller field; it reaches the image of its residue field.
* `Valuation.mem_valuationSubring_of_add_mul_mem`: for a ring endomorphism `τ` preserving the
  valuation subring `O` and `y ∈ O` with `y − τ y` a unit of `O`, if `a + τ a`, `b + τ b` and
  `a + y b` lie in `O`, then so does `b`.
* `TauCeti.exists_valuationRing_of_isPrime_le`: a prime `P` and an ideal `Q ⊇ P` of an algebra
  over a local ring `V`, lying over the zero ideal and the maximal ideal of `V`, yield a map from
  the algebra to a valuation domain that is injective and local on `V`.
* `ValuationSubring.relIndex_leAddSubgroup_one`: the relative index of `{x | A.valuation x ≤ 1}`
  in `A` is `1`.
* `ValuationSubring.relIndex_leAddSubgroup_eq_card_residueField`: for a uniformizer `ϖ` of `A`,
  the relative index of `{x | A.valuation x ≤ A.valuation ϖ}` in `A` equals
  `Nat.card (IsLocalRing.ResidueField A)`.
* `ValuationSubring.relIndex_leAddSubgroup_mul`: for `x`, `y` in `A` with `y ≠ 0`, the relative
  index of `{z | v z ≤ v (x y)}` in `A` is the product of those of `{z | v z ≤ v x}` and
  `{z | v z ≤ v y}`.
* `ValuationSubring.relIndex_leAddSubgroup_pow`: the index for a nonzero uniformizer power
  is the corresponding power of the residue field cardinality.
* `ValuationSubring.residue_pow_eq_self_iff`: the residue of `x ∈ A` satisfies `x ^ q = x`
  exactly when `|x ^ q - x| < 1`.
* `ValuationSubring.forall_pow_eq_self_residueField_iff`: the identity `x ^ q = x` holds on the
  residue field of `A` exactly when `|x ^ q - x| < 1` for every `x` with `|x| ≤ 1`.

## References

* [Stacks Project, Tag 00IA](https://stacks.math.columbia.edu/tag/00IA) (valuation rings
  dominating a local ring).
* `ValuationSubring.isIntegral_iff_forall_algebraMap_mem` generalizes
  `New.Variety.isIntegralElem_of_valuationSubring` in
  `grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC) to an equivalence.
* `ValuationSubring.algebraComap`, `ValuationSubring.under_maximalIdeal_comap`,
  `ValuationSubring.finite_quotient_under_maximalIdeal`, `ValuationSubring.mulSemiringAction`,
  `ValuationSubring.smulCommClass_comap`, `ValuationSubring.isInvariant_comap` and
  `ValuationSubring.continuousSMul_of_isOpen_stabilizer` are the setup of the adaptation of
  `New.IsLocalGalois.frobenius_spec` in `grh/src/Lib/ClassField/Places/LocalFields.lean` of
  `grh-lean` (same commit and license) in
  `TauCeti/FieldTheory/Galois/IsLocalGaloisGroup/Frobenius.lean`.
-/

public section

universe v

open IsLocalRing

namespace ValuationSubring

instance {K : Type*} [Field K] (V : ValuationSubring K) : IsLocalRing V.toSubring :=
  inferInstanceAs (IsLocalRing V)

variable {K L : Type*} [Field K] [Field L]

/-- Pulling a valuation subring back along the identity does not change it. -/
@[simp]
theorem comap_id (A : ValuationSubring K) : A.comap (RingHom.id K) = A :=
  ext _ _ fun _ ↦ mem_comap

/-- In a tower of fields `L / M / K`, pulling a valuation subring of `L` back to `M` and then to `K`
gives its pullback to `K`. -/
theorem comap_comap_algebraMap {M : Type*} [Field M] [Algebra K M] [Algebra M L] [Algebra K L]
    [IsScalarTower K M L] (A : ValuationSubring L) :
    (A.comap (algebraMap M L)).comap (algebraMap K M) = A.comap (algebraMap K L) := by
  rw [comap_comap, ← IsScalarTower.algebraMap_eq]

/-- An element lies in the nonunits of a pulled-back valuation subring exactly when its image
lies in the nonunits of the original one. -/
@[simp]
theorem mem_nonunits_comap {A : ValuationSubring L} {f : K →+* L} {x : K} :
    x ∈ (A.comap f).nonunits ↔ f x ∈ A.nonunits := by
  simp [mem_nonunits_iff_or, map_inv₀]

/-- A valuation subring contains an element as soon as it contains a nonzero power of it. -/
theorem pow_mem_iff (A : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ A ↔ x ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_pow, pow_le_one_iff hn]

/-- An element is a nonunit of a valuation subring exactly when a nonzero power of it is. -/
theorem pow_mem_nonunits_iff (A : ValuationSubring K) {x : K} {n : ℕ} (hn : n ≠ 0) :
    x ^ n ∈ A.nonunits ↔ x ∈ A.nonunits := by
  rw [mem_nonunits_iff, mem_nonunits_iff, map_pow, pow_lt_one_iff hn]

/-- If `x (1 - x)` is a nonunit of a valuation subring, exactly one of `x` and `1 - x` is a
nonunit. -/
theorem one_sub_mem_nonunits_iff (A : ValuationSubring K) {x : K}
    (h : x * (1 - x) ∈ A.nonunits) : 1 - x ∈ A.nonunits ↔ x ∉ A.nonunits := by
  rw [mem_nonunits_iff, map_mul] at h
  rw [mem_nonunits_iff, mem_nonunits_iff]
  exact ⟨fun h1 h2 ↦ (A.valuation.map_one_sub_of_lt h2).not_lt h1,
    fun h2 ↦ (le_mul_of_one_le_left zero_le (not_lt.1 h2)).trans_lt h⟩

/-- A nonzero element has valuation `1` exactly when it and its inverse both lie in the valuation
subring. -/
theorem valuation_eq_one_iff_mem_and_inv_mem (A : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ ((Valuation.pos_iff _).mpr hx), le_antisymm_iff]

/-- Every unit of the value group of `R` is the valuation `|x|` of some nonzero `x`. -/
theorem exists_mk0_valuation_eq {R : ValuationSubring K} (γ : R.ValueGroupˣ) :
    ∃ x : K, ∃ hx : x ≠ 0, Units.mk0 (R.valuation x) (by simpa using hx) = γ := by
  obtain ⟨x, hx⟩ := R.valuation_surjective γ
  exact ⟨x, (Valuation.ne_zero_iff _).mp (hx ▸ γ.ne_zero), Units.ext hx⟩

/-- The valuation `Kˣ → Γ` onto the value group of a valuation subring is surjective. -/
theorem unitsMap_valuation_surjective (R : ValuationSubring K) :
    Function.Surjective (Units.map (R.valuation : K →* R.ValueGroup)) := by
  intro γ
  obtain ⟨x, hx, rfl⟩ := exists_mk0_valuation_eq γ
  exact ⟨Units.mk0 x hx, Units.ext rfl⟩

/-- Units of `O` are sent to units of every valuation subring `W` of `L` whose pullback along
`f : K →+* L` contains `O`. -/
theorem valuation_map_eq_one {O : ValuationSubring K} {W : ValuationSubring L} {f : K →+* L}
    (hW : O ≤ W.comap f) {a : K} (ha : O.valuation a = 1) : W.valuation (f a) = 1 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h₁ : W.valuation (f a) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (hW ((O.valuation_le_one_iff a).mp ha.le))
  have h₂ : W.valuation (f a⁻¹) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr
      (hW ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, ha, inv_one])))
  have hmul : W.valuation (f a) * W.valuation (f a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  by_contra hne
  exact (mul_lt_one_of_lt_of_le (lt_of_le_of_ne h₁ hne) h₂).ne hmul

/-- **Clearing denominators in a valuation subring.** Among finitely many elements `g i` of `K`,
`i ∈ s`, not all zero, there is a nonzero `g k` dividing all the others in `O`, namely one of
largest valuation. -/
theorem exists_ne_zero_and_div_mem (O : ValuationSubring K) {ι : Type*} {s : Finset ι}
    {g : ι → K} (h : ∃ i ∈ s, g i ≠ 0) : ∃ k ∈ s, g k ≠ 0 ∧ ∀ i ∈ s, g i / g k ∈ O := by
  obtain ⟨i₀, hi₀s, hi₀⟩ := h
  obtain ⟨k, hks, hkmax⟩ := s.exists_max_image (fun i ↦ O.valuation (g i)) ⟨i₀, hi₀s⟩
  have hgk : g k ≠ 0 := by
    intro hk
    have := hkmax i₀ hi₀s
    rw [hk, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at this
    exact hi₀ this
  refine ⟨k, hks, hgk, fun i hi ↦ ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hkmax i hi) zero_le

/-- A valuation subring is determined by any valuation subring dominating it: if `A ≤ B` and
every nonunit of `A` is a nonunit of `B`, then `A = B`. -/
theorem eq_of_le_of_nonunits_le {A B : ValuationSubring K} (h : A ≤ B)
    (h' : A.nonunits ≤ B.nonunits) : A = B :=
  nonunits_injective (le_antisymm h' (nonunits_le_nonunits.mpr h))

/-- A nonzero element of `K` lies in a coarsening `S` of `A` exactly when it lies in `A` or is a
unit of `S`. -/
theorem coe_mem_iff_of_le {A S : ValuationSubring K} (h : A ≤ S) (x : Kˣ) :
    (x : K) ∈ S ↔ (x : K) ∈ A ∨ x ∈ S.unitGroup := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine (A.mem_or_inv_mem x).imp_right fun hinv ↦ ?_
    rw [mem_unitGroup_iff]
    refine le_antisymm ((valuation_le_one_iff S _).mpr hx) ?_
    have := (valuation_le_one_iff S _).mpr (h hinv)
    rwa [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr x.ne_zero))]
      at this
  · rintro (hx | hx)
    · exact h hx
    · exact (valuation_le_one_iff S _).mp ((mem_unitGroup_iff S x).mp hx).le

/-- A unit of a valuation subring `A` is a unit of every coarsening `B` of `A`. -/
theorem valuation_eq_one_of_le {A B : ValuationSubring K} (h : A ≤ B) {x : K}
    (hx : A.valuation x = 1) : B.valuation x = 1 :=
  valuation_map_eq_one (f := RingHom.id K) (by rwa [comap_id]) hx

/-- An element of a coarsening `B` of `A` that does not lie in `A` is a unit of `B`. -/
theorem valuation_eq_one_of_mem_of_notMem {A B : ValuationSubring K} (h : A ≤ B) {x : K}
    (hxB : x ∈ B) (hxA : x ∉ A) : B.valuation x = 1 := by
  have hx0 : x ≠ 0 := fun hx ↦ hxA (hx ▸ A.zero_mem)
  exact (B.valuation_eq_one_iff_mem_and_inv_mem hx0).mpr
    ⟨hxB, h ((A.mem_or_inv_mem x).resolve_left hxA)⟩

/-- The products `a * b` with `a ∈ A` and `b ∈ B` form a valuation subring: the `A`-submodules
`A * b` of `K` are linearly ordered by inclusion. This is `A ⊔ B`, by `mem_sup_iff`. -/
private def mulValuationSubring (A B : ValuationSubring K) : ValuationSubring K where
  carrier := {x | ∃ a ∈ A, ∃ b ∈ B, a * b = x}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a * a', A.mul_mem _ _ ha ha', b * b', B.mul_mem _ _ hb hb', by ring⟩
  one_mem' := ⟨1, one_mem A, 1, one_mem B, one_mul 1⟩
  zero_mem' := ⟨0, zero_mem A, 0, zero_mem B, zero_mul 0⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, A.neg_mem _ ha, b, hb, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · exact ⟨a', ha', b', hb', by ring⟩
    rcases eq_or_ne b' 0 with rfl | hb0'
    · exact ⟨a, ha, b, hb, by ring⟩
    rcases A.mem_or_inv_mem (b / b') with h | h
    · exact ⟨a * (b / b') + a', A.add_mem _ _ (A.mul_mem _ _ ha h) ha', b', hb', by field_simp⟩
    · rw [inv_div] at h
      exact ⟨a + a' * (b' / b), A.add_mem _ _ ha (A.mul_mem _ _ ha' h), b, hb, by field_simp⟩
  mem_or_inv_mem' x := (A.mem_or_inv_mem x).imp (fun h ↦ ⟨x, h, 1, one_mem B, mul_one x⟩)
    fun h ↦ ⟨x⁻¹, h, 1, one_mem B, mul_one x⁻¹⟩

/-- Membership in `mulValuationSubring A B` is its defining condition. -/
private theorem mem_mulValuationSubring_iff {A B : ValuationSubring K} {x : K} :
    x ∈ mulValuationSubring A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x :=
  Iff.rfl

/-- The valuation subring generated by `A` and `B` consists of the products `a * b` with `a ∈ A`
and `b ∈ B`. -/
theorem mem_sup_iff {A B : ValuationSubring K} {x : K} :
    x ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  constructor
  · intro hx
    have hA : A ≤ mulValuationSubring A B := fun a ha ↦
      mem_mulValuationSubring_iff.mpr ⟨a, ha, 1, one_mem B, mul_one a⟩
    have hB : B ≤ mulValuationSubring A B := fun b hb ↦
      mem_mulValuationSubring_iff.mpr ⟨1, one_mem A, b, hb, one_mul b⟩
    exact mem_mulValuationSubring_iff.mp (sup_le hA hB hx)
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (A ⊔ B).mul_mem _ _ ((le_sup_left : A ≤ A ⊔ B) ha) ((le_sup_right : B ≤ A ⊔ B) hb)

/-- The subring underlying the valuation subring obtained by extending `R` to `S`. -/
@[simp] theorem toSubring_ofLE (R : ValuationSubring K) (S : Subring K) (h : R.toSubring ≤ S) :
    (R.ofLE S h).toSubring = S := rfl

/-- A proper valuation subring of Krull dimension at most one is maximal among proper subrings
of the ambient field. -/
theorem isCoatom_toSubring (A : ValuationSubring K) [Ring.KrullDimLE 1 A] (hA : A ≠ ⊤) :
    IsCoatom A.toSubring := by
  refine ⟨fun h ↦ hA (toSubring_injective (h.trans toSubring_top.symm)), fun S hS ↦ ?_⟩
  have hsub : A.toSubring < (A.ofLE S hS.le).toSubring := by
    rwa [toSubring_ofLE]
  have hlt : A < A.ofLE S hS.le :=
    SetLike.coe_ssubset_coe.mp (SetLike.coe_ssubset_coe.mpr hsub)
  rw [← toSubring_ofLE A S hS.le, A.eq_of_lt hlt, toSubring_top]

/-- The inclusion of a pulled-back valuation subring `A.comap f` into `A` is a local
homomorphism: a valuation subring dominates its pullback. -/
theorem isLocalHom_restrict (A : ValuationSubring L) (f : K →+* L) {B : ValuationSubring K}
    (hB : B = A.comap f) : IsLocalHom (f.restrict B A fun _ hx ↦ mem_comap.mp (hB ▸ hx)) := by
  refine ⟨fun ⟨x, hx⟩ ha ↦ ?_⟩
  subst hB
  rw [← notMem_maximalIdeal, ← coe_mem_nonunits_iff] at ha ⊢
  exact mem_nonunits_comap.not.mpr ha

/-- Divisibility in a pulled-back valuation subring `A.comap f` is detected in `A`: the principal
ideal of `A` generated by the image of `a` pulls back to the principal ideal generated by `a`. So
`A.comap f ⧸ (a)` embeds into `A ⧸ (f a)`, by `Ideal.quotientMap_injective'`. -/
theorem comap_span_singleton_restrict (A : ValuationSubring L) (f : K →+* L) (a : A.comap f) :
    (Ideal.span {f.restrict (A.comap f) A (fun _ ↦ mem_comap.mp) a}).comap
        (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp) = Ideal.span {a} := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, map_dvd _⟩
  have hc' : f x = f a * c := by simpa using congrArg Subtype.val hc
  by_cases ha : (a : K) = 0
  · rw [ha, map_zero, zero_mul, map_eq_zero] at hc'
    exact (Subtype.ext hc' : x = 0) ▸ dvd_zero a
  · have hd : (x : K) / a ∈ A.comap f := by
      rw [mem_comap, map_div₀, hc', mul_div_cancel_left₀ _ ((map_ne_zero f).mpr ha)]
      exact c.property
    exact ⟨⟨_, hd⟩, Subtype.ext (by rw [MulMemClass.coe_mul, mul_div_cancel₀ (x : K) ha])⟩

/-- Let `ψ : S →+* L` map into a valuation subring `W` of the field `L`, sending an ideal `Q` into
the nonunits of `W`. If a valuation subring `V` of `K` maps to `S` with its maximal ideal in `Q`,
compatibly with `g : K →+* L`, then `W` dominates the image of `V`, so `W` pulls back to `V`. -/
theorem comap_eq_of_map_maximalIdeal_le {S : Type*} [CommRing S]
    {V : ValuationSubring K} {W : ValuationSubring L} (ι : V →+* S) (ψ : S →+* L) {Q : Ideal S}
    (hQ : (maximalIdeal V).map ι ≤ Q) (hmem : ∀ s, ψ s ∈ W) (hnon : ∀ s ∈ Q, ψ s ∈ W.nonunits)
    (g : K →+* L) (hg : ∀ v : V, g v = ψ (ι v)) : W.comap g = V := by
  refine (eq_of_le_of_nonunits_le (fun x hx ↦ ?_) fun x hx ↦ ?_).symm
  · simpa only [mem_comap, hg ⟨x, hx⟩] using hmem (ι ⟨x, hx⟩)
  · simpa only [mem_nonunits_comap, hg ⟨x, nonunits_subset hx⟩] using
      hnon _ (hQ (Ideal.mem_map_of_mem _ (coe_mem_nonunits_iff.mp hx)))

/-- The maximal ideal `A.nonunits` of a valuation subring absorbs multiplication by
elements of `A` on the right: if `y ∈ A.nonunits` and `s ∈ A` then
`y * s ∈ A.nonunits`. -/
theorem mul_mem_nonunits_right (A : ValuationSubring K) {y s : K} (hy : y ∈ A.nonunits)
    (hs : s ∈ A) : y * s ∈ A.nonunits := by
  rw [mem_nonunits_iff_exists_mem_maximalIdeal] at hy ⊢
  obtain ⟨hyA, hy⟩ := hy
  exact ⟨A.mul_mem _ _ hyA hs, Ideal.mul_mem_right ⟨s, hs⟩ _ hy⟩

/-- The maximal ideal `A.nonunits` of a valuation subring absorbs multiplication by
elements of `A` on the left: if `s ∈ A` and `y ∈ A.nonunits` then
`s * y ∈ A.nonunits`. -/
theorem mul_mem_nonunits_left (A : ValuationSubring K) {y s : K} (hs : s ∈ A)
    (hy : y ∈ A.nonunits) : s * y ∈ A.nonunits := by
  rw [mul_comm]
  exact A.mul_mem_nonunits_right hy hs

/-- For an element `u` of a valuation subring `A`, some multiple of `u` by an element of `A` equals
`1` exactly when `u` is a unit of `A`, that is, when `u` is not in the maximal ideal. -/
theorem exists_mem_mul_eq_one_iff (A : ValuationSubring K) (u : A) :
    (∃ a ∈ A, a * (u : K) = 1) ↔ u ∉ maximalIdeal A := by
  rw [notMem_maximalIdeal, isUnit_iff_exists_inv']
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext h⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, b.property, congrArg Subtype.val hb⟩⟩

section Comap

variable (A : ValuationSubring L) (f : K →+* L)

/-- The pullback `A.comap f` is a subring of `A` through `f`: the algebra structure of the
restriction of `f`. Scoped, since it depends on the choice of `f`. -/
noncomputable scoped instance algebraComap : Algebra (A.comap f) A :=
  (f.restrict (A.comap f) A fun _ ↦ mem_comap.mp).toAlgebra

variable {A f} in
/-- The algebra map of `algebraComap` is the restriction of `f`. -/
@[simp]
theorem coe_algebraMap_comap (x : A.comap f) : ((algebraMap (A.comap f) A x : A) : L) = f x :=
  (rfl)

/-- The algebra map of `algebraComap` is a local homomorphism: a valuation subring dominates its
pullback. Scoped, like `algebraComap`. -/
scoped instance isLocalHom_algebraMap_comap : IsLocalHom (algebraMap (A.comap f) A) :=
  isLocalHom_restrict A f rfl

/-- The maximal ideal of `A` lies over the maximal ideal of the pullback `A.comap f`. -/
theorem under_maximalIdeal_comap :
    (maximalIdeal A).under (A.comap f) = maximalIdeal (A.comap f) :=
  Ideal.ext fun x ↦ by
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, ← coe_mem_nonunits_iff]
    exact mem_nonunits_comap.symm

/-- The residue field of `A.comap f`, read as a quotient by the ideal below the maximal ideal of
`A`, is finite as soon as it is. -/
scoped instance finite_quotient_under_maximalIdeal [Finite (ResidueField (A.comap f))] :
    Finite (A.comap f ⧸ (maximalIdeal A).under (A.comap f)) :=
  A.under_maximalIdeal_comap f ▸ ‹Finite (ResidueField (A.comap f))›

end Comap

/-- The action of `G` on a `G`-invariant valuation subring `A`, by restriction. Scoped, as the
instance `IsInvariantSubring.toMulSemiringAction` acts on `A.toSubring` rather than on `A`. -/
scoped instance mulSemiringAction {G : Type*} [Monoid G] [MulSemiringAction G L]
    (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] : MulSemiringAction G A :=
  IsInvariantSubring.toMulSemiringAction G A.toSubring

/-- The action `mulSemiringAction` of `G` on `A` is the restriction of its action on `L`. -/
@[simp]
theorem coe_smul_of_isInvariantSubring {G : Type*} [Monoid G] [MulSemiringAction G L]
    (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] (g : G) (x : A) :
    ((g • x : A) : L) = g • (x : L) :=
  (rfl)

/-- If `G` acts on a valuation subring `A` by restricting an action on `L` that commutes with that
of `K`, then the actions of `G` and of `A ∩ K` on `A` commute. -/
theorem smulCommClass_comap_of_coe_smul {G : Type*} [Monoid G] [MulSemiringAction G L]
    [Algebra K L] [SMulCommClass G K L] (A : ValuationSubring L) [MulSemiringAction G A]
    (h : ∀ (g : G) (x : A), ((g • x : A) : L) = g • (x : L)) :
    SMulCommClass G (A.comap (algebraMap K L)) A :=
  ⟨fun g r x ↦ Subtype.ext <| by
    -- both actions on `A` are restrictions of those on `L`
    simp only [Algebra.smul_def, MulMemClass.coe_mul, h, coe_algebraMap_comap, smul_mul',
      smul_algebraMap]⟩

/-- If `G` acts on a valuation subring `A` by restricting an action on `L` whose invariant elements
all come from `K`, then every `G`-invariant element of `A` comes from `A ∩ K`. -/
theorem isInvariant_comap_of_coe_smul {G : Type*} [Group G] [MulSemiringAction G L] [Algebra K L]
    [Algebra.IsInvariant K L G] (A : ValuationSubring L) [MulSemiringAction G A]
    (h : ∀ (g : G) (x : A), ((g • x : A) : L) = g • (x : L)) :
    Algebra.IsInvariant (A.comap (algebraMap K L)) A G :=
  ⟨fun x hx ↦ by
    obtain ⟨y, hy⟩ := Algebra.IsInvariant.isInvariant (A := K) (G := G) (x : L)
      fun g ↦ by rw [← h, hx g]
    exact ⟨⟨y, mem_comap.2 (hy ▸ x.property)⟩,
      Subtype.ext <| (coe_algebraMap_comap _).trans hy⟩⟩

/-- If the actions of `G` and `K` on `L` commute, then so do those of `G` and of `A ∩ K` on a
`G`-invariant valuation subring `A`. -/
scoped instance smulCommClass_comap {G : Type*} [Monoid G] [MulSemiringAction G L] [Algebra K L]
    [SMulCommClass G K L] (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] :
    SMulCommClass G (A.comap (algebraMap K L)) A :=
  smulCommClass_comap_of_coe_smul A (coe_smul_of_isInvariantSubring A)

/-- If every `G`-invariant element of `L` comes from `K`, then every `G`-invariant element of a
`G`-invariant valuation subring `A` comes from `A ∩ K`. -/
scoped instance isInvariant_comap {G : Type*} [Group G] [MulSemiringAction G L] [Algebra K L]
    [Algebra.IsInvariant K L G] (A : ValuationSubring L) [IsInvariantSubring G A.toSubring] :
    Algebra.IsInvariant (A.comap (algebraMap K L)) A G :=
  isInvariant_comap_of_coe_smul A (coe_smul_of_isInvariantSubring A)

/-- A topological group `G` acts continuously on a `G`-invariant valuation subring `A` with the
discrete topology when the stabilizers in `G` of the elements of `A` are open. -/
theorem continuousSMul_of_isOpen_stabilizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G L] (A : ValuationSubring L)
    [IsInvariantSubring G A.toSubring] [TopologicalSpace A] [DiscreteTopology A]
    (h : ∀ x ∈ A, IsOpen (MulAction.stabilizer G x : Set G)) : ContinuousSMul G A :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦ by
    have hx : MulAction.stabilizer G x = MulAction.stabilizer G (x : L) := by
      ext g
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        ← coe_smul_of_isInvariantSubring, Subtype.coe_inj]
    exact hx ▸ h x x.property

section Pointwise

open scoped Pointwise

variable {G : Type*} [Group G] [MulSemiringAction G L]

/-- The translate `g • A` of a valuation subring is its pullback along the action of `g⁻¹`. -/
theorem pointwise_smul_eq_comap (g : G) (A : ValuationSubring L) :
    g • A = A.comap (MulSemiringAction.toRingHom G L g⁻¹) := by
  ext x
  rw [mem_comap, mem_pointwise_smul_iff_inv_smul_mem, MulSemiringAction.toRingHom_apply]

/-- `g • x` is a nonunit of `g • A` exactly when `x` is a nonunit of `A`. -/
@[simp]
theorem smul_mem_nonunits_pointwise_smul_iff {g : G} {A : ValuationSubring L} {x : L} :
    g • x ∈ (g • A).nonunits ↔ x ∈ A.nonunits := by
  rw [pointwise_smul_eq_comap, mem_nonunits_comap, MulSemiringAction.toRingHom_apply,
    inv_smul_smul]

/-- `g • x` is a unit of `g • A` exactly when `x` is a unit of `A`. -/
@[simp]
theorem valuation_pointwise_smul_smul_eq_one_iff {g : G} {A : ValuationSubring L} {x : L} :
    (g • A).valuation (g • x) = 1 ↔ A.valuation x = 1 := by
  simp only [eq_iff_le_not_lt, valuation_le_one_iff, ← mem_nonunits_iff,
    smul_mem_pointwise_smul_iff, smul_mem_nonunits_pointwise_smul_iff]

/-- Automorphisms fixing `K` do not change the restriction of a valuation subring to `K`. -/
@[simp]
theorem comap_algebraMap_pointwise_smul [Algebra K L] [SMulCommClass G K L] (g : G)
    (A : ValuationSubring L) :
    (g • A).comap (algebraMap K L) = A.comap (algebraMap K L) := by
  ext a
  rw [mem_comap, mem_comap, mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

/-- Restricting the scalars of a field automorphism does not change its action on valuation
subrings. -/
@[simp]
theorem restrictScalars_smul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra S L]
    [Algebra R L] [IsScalarTower R S L] (σ : L ≃ₐ[S] L) (B : ValuationSubring L) :
    σ.restrictScalars R • B = σ • B := by
  ext x
  simp only [mem_smul_pointwise_iff_exists, AlgEquiv.smul_def, AlgEquiv.restrictScalars_apply]

end Pointwise

end ValuationSubring

namespace RingHom

/-- If `ψ : R →+* L` is a ring map to a field whose kernel lies in a proper ideal `Q`, then some
valuation subring of `L` contains the range of `ψ` and has the image of `Q` among its nonunits. -/
theorem exists_valuationSubring_mem_and_image_subset_nonunits {R L : Type*} [CommRing R]
    [Field L] (ψ : R →+* L) {Q : Ideal R} (hQ : Q ≠ ⊤) (hker : RingHom.ker ψ ≤ Q) :
    ∃ W : ValuationSubring L, (∀ x, ψ x ∈ W) ∧ ∀ x ∈ Q, ψ x ∈ W.nonunits := by
  have hQ' : Q.map ψ.rangeRestrict ≠ ⊤ := fun htop ↦ hQ <| by
    have := Ideal.comap_map_of_surjective _ ψ.rangeRestrict_surjective Q
    rw [htop, Ideal.comap_top, sup_eq_left.mpr] at this
    · exact this.symm
    · intro x hx
      exact hker (congrArg Subtype.val (Ideal.mem_bot.mp hx))
  obtain ⟨W, hrange, hnon⟩ := Ideal.image_subset_nonunits_valuationSubring _ hQ'
  exact ⟨W, fun x ↦ hrange ⟨x, rfl⟩, fun x hx ↦
    hnon ⟨ψ.rangeRestrict x, Ideal.mem_map_of_mem _ hx, rfl⟩⟩

/-- **A valuation subring dominating a prime.** Let `φ : R →+* L` be a ring map to a field and
`𝔭` a prime ideal of `R` containing the kernel of `φ`. Some valuation subring `V` of `L` contains
`φ(R)`, and `φ r` is a nonunit of `V` exactly when `r ∈ 𝔭`. -/
theorem exists_valuationSubring_mem_and_mem_nonunits_iff {R L : Type*} [CommRing R] [Field L]
    (φ : R →+* L) (𝔭 : Ideal R) [𝔭.IsPrime] (hker : RingHom.ker φ ≤ 𝔭) :
    ∃ V : ValuationSubring L, (∀ r, φ r ∈ V) ∧ ∀ r, φ r ∈ V.nonunits ↔ r ∈ 𝔭 := by
  -- the image `P` of `𝔭` in the range of `φ` is prime, and pulls back to `𝔭`
  have hφ : Function.Surjective φ.rangeRestrict := φ.rangeRestrict_surjective
  have hker' : RingHom.ker φ.rangeRestrict ≤ 𝔭 := by rwa [RingHom.ker_rangeRestrict]
  let P : Ideal φ.range := 𝔭.map φ.rangeRestrict
  have : P.IsPrime := Ideal.map_isPrime_of_surjective hφ hker'
  have hP (r : R) : φ.rangeRestrict r ∈ P ↔ r ∈ 𝔭 := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ hφ, sup_eq_left.mpr hker']
  -- a valuation subring `V` dominating the localisation of the range of `φ` at `P`
  obtain ⟨V, hle, hloc⟩ := (LocalSubring.ofPrime φ.range P).exists_le_valuationSubring
  have hmem (r : R) : φ r ∈ V := hle (LocalSubring.le_ofPrime _ _ (φ.rangeRestrict r).property)
  -- domination: `φ r` is a unit of `V` exactly when `r ∉ 𝔭`
  have hunit (r : R) : IsUnit (⟨φ r, hmem r⟩ : V) ↔ r ∉ 𝔭 := by
    rw [← hP, ← Ideal.mem_primeCompl_iff, ← IsLocalization.AtPrime.isUnit_to_map_iff
      (LocalSubring.ofPrime φ.range P).toSubring P, ← isUnit_map_iff (Subring.inclusion hle)]
    -- both elements of `V` have underlying element `φ r` of `L`
    rfl
  refine ⟨V, hmem, fun r ↦ ?_⟩
  rw [ValuationSubring.coe_mem_nonunits_iff (a := ⟨φ r, hmem r⟩), IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, hunit, not_not]

/-- A ring embedded in a field `L` is a field if its image lies in no valuation subring of `L`
other than `L` itself. -/
theorem isField_of_forall_valuationSubring_eq_top {R L : Type*} [CommRing R] [Field L]
    (ψ : R →+* L) (hψ : Function.Injective ψ)
    (h : ∀ W : ValuationSubring L, (∀ x, ψ x ∈ W) → W = ⊤) : IsField R := by
  have : Nontrivial R := ψ.domain_nontrivial
  by_contra hR
  obtain ⟨I, hbot, htop⟩ := Ring.not_isField_iff_exists_ideal_bot_lt_and_lt_top.mp hR
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot.ne'
  obtain ⟨W, hrange, hnon⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits htop.ne
    (by simp [(injective_iff_ker_eq_bot ψ).mp hψ])
  have := (h W hrange ▸ hnon x hxI : ψ x ∈ (⊤ : ValuationSubring L).nonunits)
  rw [ValuationSubring.mem_nonunits_iff_or] at this
  exact this.elim (fun h0 ↦ hx0 (hψ (h0.trans (map_zero ψ).symm)))
    fun h' ↦ h' (ValuationSubring.mem_top _)

end RingHom

namespace RingEquiv

variable {K L : Type*} [Field K] [Field L]

/-- A field isomorphism `e : K ≃+* L` restricts to a ring isomorphism from the pullback
`O.comap e` of a valuation subring `O` of `L` onto `O`. -/
@[expose, simps!]
def valuationSubringComap (e : K ≃+* L) (O : ValuationSubring L) :
    O.comap (e : K →+* L) ≃+* O :=
  e.restrict _ _ fun _ ↦ ValuationSubring.mem_comap

end RingEquiv

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L]

/-- The valuation subring of `A.valuation` is `A` (Mathlib's
`ValuationSubring.valuationSubring_valuation`), as a ring isomorphism. -/
noncomputable def valuationSubringValuationEquiv (A : ValuationSubring K) :
    A.valuation.valuationSubring ≃+* A :=
  RingEquiv.subringCongr (congrArg ValuationSubring.toSubring A.valuationSubring_valuation)

@[simp]
theorem coe_valuationSubringValuationEquiv_apply (A : ValuationSubring K)
    (x : A.valuation.valuationSubring) : (A.valuationSubringValuationEquiv x : K) = x := by
  rw [valuationSubringValuationEquiv]
  exact RingEquiv.coe_subringCongr_apply _ x

@[simp]
theorem coe_valuationSubringValuationEquiv_symm_apply (A : ValuationSubring K) (x : A) :
    (A.valuationSubringValuationEquiv.symm x : K) = x := by
  rw [valuationSubringValuationEquiv, RingEquiv.subringCongr_symm]
  exact RingEquiv.coe_subringCongr_apply _ x

/-- A valuation subring of `K` extends along any embedding into a field `L`. -/
theorem exists_comap_eq (A : ValuationSubring K) (f : K →+* L) :
    ∃ B : ValuationSubring L, B.comap f = A := by
  let ψ := f.comp A.subtype
  obtain ⟨B, hmem, hnon⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits
    (maximalIdeal.isMaximal A).ne_top (by
      rw [(RingHom.injective_iff_ker_eq_bot ψ).mp (f.injective.comp A.subtype_injective)]
      exact bot_le)
  have hmax : (maximalIdeal A).map (RingHom.id A) ≤ maximalIdeal A := by rw [Ideal.map_id]
  -- The composite `ψ` applies `f` to the underlying field element.
  exact ⟨B, comap_eq_of_map_maximalIdeal_le (RingHom.id A) ψ hmax hmem hnon f fun _ ↦ rfl⟩

/-- A valuation subring contains the integral closure of a base valuation subring exactly when
its restriction contains that base valuation subring. -/
theorem integralClosure_toSubring_le_iff [Algebra K L] (B : ValuationSubring L)
    {A : ValuationSubring K} :
    (integralClosure A L).toSubring ≤ B.toSubring ↔ A ≤ B.comap (algebraMap K L) := by
  have : IsIntegrallyClosedIn B.toSubring L := inferInstanceAs (IsIntegrallyClosedIn B L)
  rw [Subring.integralClosure_le_iff]
  simp only [mem_toSubring, IsScalarTower.algebraMap_apply A K L, algebraMap_apply, ← mem_comap,
    Subtype.forall, IsMemLE.le_iff_mem_imp_mem]

/-- An element of `L` is integral over a ring `R` exactly when it lies in every valuation subring
of `L` containing the image of `R`: the integral closure of `R` in `L` is the intersection of these
valuation subrings. -/
theorem isIntegral_iff_forall_algebraMap_mem {R : Type*} [CommRing R] [Algebra R L] {x : L} :
    IsIntegral R x ↔ ∀ V : ValuationSubring L, (∀ a : R, algebraMap R L a ∈ V) → x ∈ V := by
  refine ⟨fun hx V hV ↦ ?_, fun h ↦ ?_⟩
  · have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
    exact Subring.integralClosure_le_iff.mpr hV hx
  · refine (integralClosure R L).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge ?_
    simpa using fun V hV ↦ h V fun a ↦ hV isIntegral_algebraMap

/-- An element is integral over the base valuation subring exactly when it belongs to every
valuation subring whose restriction contains the base. -/
theorem isIntegral_iff_forall_comap_le [Algebra K L] (A : ValuationSubring K) {x : L} :
    IsIntegral A x ↔ ∀ B : ValuationSubring L, A ≤ B.comap (algebraMap K L) → x ∈ B :=
  isIntegral_iff_forall_algebraMap_mem.trans <| forall_congr' fun B ↦ by
    simp only [IsScalarTower.algebraMap_apply A K L, algebraMap_apply, ← mem_comap,
      Subtype.forall, IsMemLE.le_iff_mem_imp_mem]

/-- **The integral closure is the intersection of the extensions.** An element of an extension `L`
of `K`, algebraic or not, is integral over a valuation subring `O` of `K` exactly when it lies in
every valuation subring of `L` restricting to `O`. -/
theorem isIntegral_iff_forall_comap_eq [Algebra K L] (O : ValuationSubring K) {x : L} :
    IsIntegral O x ↔ ∀ W : ValuationSubring L, W.comap (algebraMap K L) = O → x ∈ W := by
  refine ⟨fun hx W hW ↦ (isIntegral_iff_forall_comap_le O).1 hx W hW.ge, fun h ↦ ?_⟩
  by_contra hx
  -- The integral closure `R` has a maximal ideal `M` containing the denominators of `x`, and `M`
  -- contains the maximal ideal of `O`.
  let R := (integralClosure O L).toSubring
  let : Algebra O R := inferInstanceAs (Algebra O (integralClosure O L))
  have : Algebra.IsIntegral O R := inferInstanceAs (Algebra.IsIntegral O (integralClosure O L))
  have hden : Algebra.denIdeal L x ≠ (⊤ : Ideal R) := fun h1 ↦ hx <| by
    obtain ⟨y, hy⟩ := (Algebra.mem_denIdeal_iff L).1 ((Ideal.eq_top_iff_one _).1 h1)
    rw [map_one, one_mul] at hy
    exact hy ▸ y.property
  obtain ⟨M, hM, hdM⟩ := Ideal.exists_le_maximal _ hden
  -- A valuation subring `W ⊇ R` with `x ∉ W` whose nonunits contain the maximal ideal of `O`
  -- restricts to `O`.
  obtain ⟨W, hRW, hxW, hW⟩ := Subring.exists_le_valuationSubring_notMem_valuation_lt_one R
    (ne_top_of_le_ne_top hM.ne_top (sup_le hdM
      (TauCeti.IsLocalRing.map_maximalIdeal_le_of_isMaximal (R := O) hM)))
  exact hxW <| h W <| comap_eq_of_map_maximalIdeal_le (algebraMap O R) R.subtype le_rfl
    (fun b ↦ hRW b.property) (fun b hb ↦ W.mem_nonunits_iff.2 (hW b hb)) (algebraMap K L)
    fun _ ↦ rfl

/-- Every valuation subring of `L` whose restriction to `K` contains `O` contains the integral
closure of `O` in `L`. -/
theorem algebraMap_integralClosure_mem [Algebra K L] {O : ValuationSubring K}
    {A : ValuationSubring L} (hA : O ≤ A.comap (algebraMap K L)) (b : integralClosure O L) :
    algebraMap (integralClosure O L) L b ∈ A :=
  (isIntegral_iff_forall_comap_le O).mp b.property A hA

/-- An element integral over `ℤ` lies in every valuation subring, since a valuation subring
contains `ℤ` and is integrally closed. -/
theorem mem_of_isIntegral_int (A : ValuationSubring L) {x : L} (hx : IsIntegral ℤ x) : x ∈ A :=
  Subring.isIntegrallyClosed_iff.mp inferInstance (hx.tower_top (A := A))

/-- A valuation subring containing the image of a field `k` contains every element algebraic
over `k`, since a valuation subring is integrally closed. -/
theorem mem_of_isAlgebraic {k : Type*} [Field k] [Algebra k L] (A : ValuationSubring L)
    (hk : ∀ c : k, algebraMap k L c ∈ A) {x : L} (hx : IsAlgebraic k x) : x ∈ A := by
  have : A.valuation.IsTrivialOn k := .of_le_one _ fun c ↦ (A.valuation_le_one_iff _).2 (hk c)
  exact Subring.isIntegrallyClosed_iff.mp inferInstance (hx.isIntegral.tower_top (A := A))

/-- **A valuation subring containing `k` is everything, for `L` algebraic over `k`.** Every
element of `L` is algebraic over `k`, so lies in `A` by `mem_of_isAlgebraic`. -/
theorem eq_top_of_forall_algebraMap_mem {k : Type*} [Field k] [Algebra k L]
    [Algebra.IsAlgebraic k L] (A : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ A) :
    A = ⊤ :=
  _root_.eq_top_iff.2 fun x _ ↦ A.mem_of_isAlgebraic hk (Algebra.IsAlgebraic.isAlgebraic x)

/-- **A finitely generated model inside a valuation subring.** Let `L` be a field that is finitely
generated as a field over `R`, let `V` be a valuation subring of `L` containing the image of `R`,
and let `t` be a finite subset of `V`. There is a finitely generated `R`-subalgebra `T` of `L` that
is contained in `V`, contains `t`, and has fraction field `L`. -/
theorem exists_fg_subalgebra_isFractionRing {R : Type*} [CommRing R] [Algebra R L]
    [Algebra.EssFiniteType R L] (V : ValuationSubring L) (hV : ∀ r, algebraMap R L r ∈ V)
    (t : Finset L) (ht : ∀ z ∈ t, z ∈ V) :
    ∃ T : Subalgebra R L, T.FG ∧ (∀ z ∈ T, z ∈ V) ∧ (t : Set L) ⊆ T ∧ IsFractionRing T L := by
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff R L).mp ‹_›
  classical
  let g (s : L) : L := if s ∈ V then s else s⁻¹
  let T := Algebra.adjoin R ((t ∪ σ.image g : Finset L) : Set L)
  refine ⟨T, ⟨_, rfl⟩, fun z hz ↦ ?_, fun z hz ↦ Algebra.subset_adjoin (by simp_all), ?_⟩
  · refine Algebra.adjoin_induction (p := fun z _ ↦ z ∈ V) (fun z hz ↦ ?_) hV
      (fun _ _ _ _ ↦ V.add_mem _ _) (fun _ _ _ _ ↦ V.mul_mem _ _) hz
    obtain hz | hz := Finset.mem_union.mp hz
    · exact ht z hz
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hz
    by_cases hs : s ∈ V
    · simp [g, hs]
    · simpa [g, hs] using (V.mem_or_inv_mem s).resolve_left hs
  -- The fractions of elements of `T` form a subfield containing `σ`, hence `R[σ]`, hence `L`.
  let F := Subfield.closure (T : Set L)
  have hF : ∀ z ∈ Algebra.adjoin R (σ : Set L), z ∈ F := fun z hz ↦ by
    refine Algebra.adjoin_induction (p := fun z _ ↦ z ∈ F) (fun s hs ↦ ?_)
      (fun r ↦ Subfield.subset_closure (T.algebraMap_mem r))
      (fun _ _ _ _ ↦ F.add_mem) (fun _ _ _ _ ↦ F.mul_mem) hz
    have hgs : g s ∈ F := Subfield.subset_closure
      (Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem g hs)))
    by_cases h : s ∈ V <;> simpa [g, h] using hgs
  refine .of_field T L fun z ↦ ?_
  obtain ⟨b, hb, hbu, hzb⟩ := hσ z
  have hz : z ∈ F := by simpa [hbu.ne_zero] using F.div_mem (hF _ hzb) (hF _ hb)
  have hT : Subring.closure (T : Set L) = T.toSubring := T.toSubring.closure_eq
  obtain ⟨c, hc, d, hd, rfl⟩ := Subfield.mem_closure_iff.mp hz
  rw [hT] at hc hd
  exact ⟨⟨c, hc⟩, ⟨d, hd⟩, rfl⟩

/-- The valuation of a valuation subring of `L` is at most `1` on the image of the integral
closure in `L` of a ring `R` integral over `ℤ` (such as `ℤ` itself or the ring of integers of a
number field): an element integral over `ℤ` lies in every valuation subring. -/
theorem valuation_algebraMap_integralClosure_le_one {R : Type*} [CommRing R] [Algebra R L]
    [Algebra.IsIntegral ℤ R] (A : ValuationSubring L) (b : integralClosure R L) :
    A.valuation (algebraMap (integralClosure R L) L b) ≤ 1 :=
  (A.valuation_le_one_iff _).mpr (A.mem_of_isIntegral_int (isIntegral_trans _ b.property))

end ValuationSubring

namespace Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring of a surjective valuation is a proper subring once `Γ₀ˣ` is nontrivial. -/
theorem valuationSubring_ne_top_of_surjective [Nontrivial Γ₀ˣ] (v : Valuation K Γ₀)
    (hv : Function.Surjective v) : v.valuationSubring ≠ ⊤ :=
  fun h ↦ (valuationSubring_eq_top_iff v).mp h (isNontrivial_of_surjective hv)

/-- The valuation subring of a valuation pulled back along a field homomorphism is the
pullback of its valuation subring. -/
@[simp]
theorem valuationSubring_comap {L : Type*} [Field L] (f : K →+* L) (w : Valuation L Γ₀) :
    (w.comap f).valuationSubring = w.valuationSubring.comap f :=
  rfl

/-- The valuation subring of an extension `w` of `v` restricts to that of `v`. -/
theorem HasExtension.comap_valuationSubring_eq {L Δ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Δ] [Algebra K L]
    (v : Valuation K Γ₀) (w : Valuation L Δ) [v.HasExtension w] :
    w.valuationSubring.comap (algebraMap K L) = v.valuationSubring := by
  rw [← valuationSubring_comap, ← (isEquiv_iff_valuationSubring v _).1 val_isEquiv_comap]

/-- If the valuation subring of `w` restricts to that of `v`, then `w` extends `v`. -/
theorem HasExtension.of_comap_valuationSubring_eq {L Δ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Δ] [Algebra K L] {v : Valuation K Γ₀} {w : Valuation L Δ}
    (h : w.valuationSubring.comap (algebraMap K L) = v.valuationSubring) : v.HasExtension w :=
  ⟨(isEquiv_iff_valuationSubring _ _).2 (by rw [valuationSubring_comap, h])⟩

/-- If a valuation subring `W` of `L` restricts to `V`, then its valuation extends that of `V`. -/
theorem _root_.ValuationSubring.hasExtension_valuation_of_comap_eq {L : Type*} [Field L]
    [Algebra K L] {V : ValuationSubring K} {W : ValuationSubring L}
    (h : W.comap (algebraMap K L) = V) : V.valuation.HasExtension W.valuation :=
  .of_comap_valuationSubring_eq <| by
    rwa [ValuationSubring.valuationSubring_valuation, ValuationSubring.valuationSubring_valuation]

/-- The extension of valuation rings inside a field extension is torsion-free. -/
instance isTorsionFree_valuationSubring {L Δ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Δ] [Algebra K L]
    (v : Valuation K Γ₀) (w : Valuation L Δ) [v.HasExtension w] :
    Module.IsTorsionFree v.valuationSubring w.valuationSubring :=
  inferInstanceAs (Module.IsTorsionFree v.integer w.integer)

/-- Two elements of the valuation subring of `v` have the same reduction in its residue field
exactly when their difference has valuation `< 1`. -/
theorem residue_eq_residue_iff_sub_lt_one (v : Valuation K Γ₀) {x y : v.valuationSubring} :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ v ((x : K) - y) < 1 := by
  rw [← sub_eq_zero, ← _root_.map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff,
    AddSubgroupClass.coe_sub]

/-- **Approximation gives the residues of a subfield.** Let `w` on `L` extend `v` on `K`, and let
`f : E → L` preserve zero. If every `y : K` with `v y = 1` has some `a : E` with
`w (f a - y) < 1`, then the image in the residue field of `w` of every residue of `v` is the
residue of some `f a` in the valuation subring of `w`. -/
theorem HasExtension.exists_residue_eq_algebraMap_of_forall_exists_map_sub_lt {L Γ₁ : Type*}
    [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₁] (v : Valuation K Γ₀)
    (w : Valuation L Γ₁) [v.HasExtension w] {E F : Type*} [Zero E] [FunLike F E L]
    [ZeroHomClass F E L] (f : F) (hf : ∀ y : K, v y = 1 → ∃ a : E, w (f a - algebraMap K L y) < 1)
    (r : IsLocalRing.ResidueField v.valuationSubring) :
    ∃ (a : E) (ha : f a ∈ w.valuationSubring), IsLocalRing.residue _ ⟨f a, ha⟩ =
      algebraMap (IsLocalRing.ResidueField v.valuationSubring)
        (IsLocalRing.ResidueField w.valuationSubring) r := by
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
  have hz : w (algebraMap K L z) ≤ 1 :=
    (HasExtension.val_map_le_one_iff v w _).2 ((v.mem_valuationSubring_iff _).1 z.property)
  obtain ⟨a, ha⟩ : ∃ a : E, w (f a - algebraMap K L z) < 1 := by
    rcases hz.lt_or_eq with h | h
    · exact ⟨0, by simpa using h⟩
    · exact hf z ((HasExtension.val_map_eq_one_iff v w _).1 h)
  have hfa : f a ∈ w.valuationSubring := by
    simpa using add_mem ((w.mem_valuationSubring_iff _).2 ha.le)
      ((w.mem_valuationSubring_iff _).2 hz)
  exact ⟨a, hfa, w.residue_eq_residue_iff_sub_lt_one.2 ha⟩

/-- **Approximation gives every residue.** Let `f : E → K` preserve zero, and suppose that every
`y : K` with `v y = 1` has some `a : E` with `v (f a - y) < 1`. Then every element of the residue
field of `v` is the residue of some `f a` in the valuation subring. -/
theorem exists_residue_eq_of_forall_exists_map_sub_lt (v : Valuation K Γ₀) {E F : Type*} [Zero E]
    [FunLike F E K] [ZeroHomClass F E K] (f : F)
    (hf : ∀ y : K, v y = 1 → ∃ a : E, v (f a - y) < 1)
    (r : IsLocalRing.ResidueField v.valuationSubring) :
    ∃ (a : E) (ha : f a ∈ v.valuationSubring), IsLocalRing.residue _ ⟨f a, ha⟩ = r := by
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨a, ha, h⟩ := HasExtension.exists_residue_eq_algebraMap_of_forall_exists_map_sub_lt v v f
    (by simpa using hf) (IsLocalRing.residue _ z)
  refine ⟨a, ha, h.trans ?_⟩
  rw [IsLocalRing.ResidueField.algebraMap_residue]
  exact congrArg _ (Subtype.ext (by simp))

/-- **Integrality from a twisted sum.** Let `τ` be a ring endomorphism of `K` mapping the
valuation subring `O` of `v` into itself, and `y ∈ O` with `v (y − τ y) = 1`. If `a + τ a`,
`b + τ b` and `a + y b` lie in `O`, then so does `b`: applying `τ` to `a + y b` shows that
`a + (τ y) b ∈ O`, so `(y − τ y) b ∈ O`. -/
theorem mem_valuationSubring_of_add_mul_mem {v : Valuation K Γ₀} {τ : K →+* K}
    (hτ : ∀ x ∈ v.valuationSubring, τ x ∈ v.valuationSubring) {y a b : K}
    (hy : y ∈ v.valuationSubring) (hyτ : v (y - τ y) = 1) (ha : a + τ a ∈ v.valuationSubring)
    (hb : b + τ b ∈ v.valuationSubring) (hab : a + y * b ∈ v.valuationSubring) :
    b ∈ v.valuationSubring := by
  have h₁ : a + τ y * b ∈ v.valuationSubring := by
    have e : a + τ y * b = (a + τ a) + τ y * (b + τ b) - τ (a + y * b) := by
      rw [map_add, map_mul]
      ring
    rw [e]
    exact sub_mem (add_mem ha (mul_mem (hτ y hy) hb)) (hτ _ hab)
  have h₂ : (y - τ y) * b ∈ v.valuationSubring := by
    have e : (y - τ y) * b = (a + y * b) - (a + τ y * b) := by ring
    rw [e]
    exact sub_mem hab h₁
  rw [mem_valuationSubring_iff, map_mul, hyτ, one_mul] at h₂
  exact (mem_valuationSubring_iff _ _).2 h₂

end Valuation

namespace ValuationSubring

section Pointwise

open scoped Pointwise

variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L]

/-- For `g` acting on `L` by ring automorphisms, the valuation of `g • A` pulled back along `g`
is equivalent to the valuation of `A`. -/
theorem isEquiv_comap_valuation_pointwise_smul (A : ValuationSubring L) (g : G) :
    ((g • A).valuation.comap (MulSemiringAction.toRingHom G L g)).IsEquiv A.valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
    valuationSubring_valuation, valuationSubring_valuation]
  ext x
  rw [mem_comap, MulSemiringAction.toRingHom_apply, smul_mem_pointwise_smul_iff]

/-- **Translation preserves comparisons of valuations.** For `g` acting on `L` by ring
automorphisms, `g • a` and `g • b` have the same valuation for `g • A` exactly when `a` and `b`
have the same valuation for `A`. -/
@[simp]
theorem valuation_pointwise_smul_smul_eq_iff (A : ValuationSubring L) (g : G) {a b : L} :
    (g • A).valuation (g • a) = (g • A).valuation (g • b) ↔ A.valuation a = A.valuation b :=
  (isEquiv_comap_valuation_pointwise_smul A g).eq_iff (r := a) (s := b)

end Pointwise

section Comap

variable {K L : Type*} [Field K] [Field L] (A : ValuationSubring L) (f : K →+* L)

/-- The valuation of `A`, pulled back along `f`, is equivalent to the valuation of the pullback
`A.comap f`. -/
theorem isEquiv_comap_valuation : (A.valuation.comap f).IsEquiv (A.comap f).valuation := by
  rw [Valuation.isEquiv_iff_valuationSubring, Valuation.valuationSubring_comap,
    valuationSubring_valuation, valuationSubring_valuation]

/-- Values for the pullback `A.comap f` compare as the values for `A` of the images under `f`. -/
@[simp]
theorem valuation_comap_le_iff (a b : K) :
    (A.comap f).valuation a ≤ (A.comap f).valuation b ↔ A.valuation (f a) ≤ A.valuation (f b) := by
  rw [← (A.isEquiv_comap_valuation f).le_iff_le, Valuation.comap_apply, Valuation.comap_apply]

/-- An element has value `1` for the pullback `A.comap f` exactly when its image under `f` has value
`1` for `A`. -/
@[simp]
theorem valuation_comap_eq_one_iff (a : K) :
    (A.comap f).valuation a = 1 ↔ A.valuation (f a) = 1 := by
  rw [← (A.isEquiv_comap_valuation f).eq_one_iff_eq_one, Valuation.comap_apply]

end Comap

/-- Values of elements of `K` compare in a prolongation `W` of `V` to `L` as they do in `V`. -/
theorem valuation_algebraMap_le_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {V : ValuationSubring K} {W : ValuationSubring L} (hVW : W.comap (algebraMap K L) = V)
    (a b : K) :
    W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) ↔
      V.valuation a ≤ V.valuation b := by
  subst hVW
  exact (W.valuation_comap_le_iff (algebraMap K L) a b).symm

end ValuationSubring

namespace TauCeti

/-- Let `T` be an algebra over a local ring `V`, let `P` be a prime of `T` lying over the zero
ideal of `V`, and let `Q ⊇ P` be an ideal of `T` lying over the maximal ideal of `V`. Then there
is a valuation domain `W` and a homomorphism `g : T →+* W` whose restriction to `V` is injective
and local. -/
theorem exists_valuationRing_of_isPrime_le {V : Type*} {T : Type v} [CommRing V] [IsLocalRing V]
    [CommRing T] [Algebra V T] {P Q : Ideal T} [P.IsPrime] (hPQ : P ≤ Q)
    (hP : P.comap (algebraMap V T) = ⊥) (hQ : Q.comap (algebraMap V T) = maximalIdeal V) :
    ∃ (W : Type v) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (g : T →+* W),
      Function.Injective (g.comp (algebraMap V T)) ∧ IsLocalHom (g.comp (algebraMap V T)) := by
  -- `W` is a valuation subring of the fraction field of `T ⧸ P` containing the image of `T`
  -- and carrying the image of `Q` into its nonunits.
  let K := FractionRing (T ⧸ P)
  let ψ : T →+* K := (algebraMap (T ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hker : RingHom.ker ψ = P := by
    ext x
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  have hQtop : Q ≠ ⊤ := by
    rintro rfl
    exact (maximalIdeal.isMaximal V).ne_top (by rw [← hQ, Ideal.comap_top])
  obtain ⟨W, hW, hnon⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits hQtop
    (hker.trans_le hPQ)
  let g : T →+* W := ψ.codRestrict W hW
  refine ⟨W, inferInstance, inferInstance, inferInstance, g, ?_, ⟨fun x hx => ?_⟩⟩
  · -- the kernel of `V → T → K` is the preimage of `P`, which is zero
    rw [injective_iff_map_eq_zero]
    intro x hx
    have : algebraMap V T x ∈ RingHom.ker ψ := RingHom.mem_ker.mpr <| by
      simpa [g, RingHom.codRestrict_apply] using congrArg Subtype.val hx
    rwa [hker, ← Ideal.mem_comap, hP, Ideal.mem_bot] at this
  · -- a nonunit of `V` lies in the maximal ideal, so maps into `Q` and then to a nonunit of `W`
    refine of_not_not fun hxu => ?_
    have hxQ : algebraMap V T x ∈ Q := by
      rw [← Ideal.mem_comap, hQ]
      exact (mem_maximalIdeal x).mpr hxu
    have hgx : g (algebraMap V T x) ∈ maximalIdeal W := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, RingHom.codRestrict_apply]
      exact hnon _ hxQ
    exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hgx) hx

end TauCeti

namespace AddValuation

/-- Membership in the valuation subring is nonnegativity of the additive valuation. -/
@[simp high] -- Apply before `Valuation.mem_valuationSubring_iff`.
theorem mem_toValuation_valuationSubring_iff {K Γ : Type*} [Field K]
    [LinearOrderedAddCommGroupWithTop Γ] (v : AddValuation K Γ) (x : K) :
    x ∈ v.toValuation.valuationSubring ↔ 0 ≤ v x := by
  rw [Valuation.mem_valuationSubring_iff, toValuation_apply,
    ← ofAdd_zero, Multiplicative.ofAdd_le, ← toDual_zero,
    OrderDual.toDual_le_toDual]


end AddValuation

namespace ValuationSubring

/-- If `u : Kˣ` has valuation `1` for `A : ValuationSubring K`, then every diagonal entry of the
torus element `Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u` (equal to `-u⁻¹` at `a` and `u` at `b`
when `a ≠ b`, `-1` at `a` when `a = b`, and `1` elsewhere) has valuation `1`.
Adapted from grh-lean (`src/Lib/LocalGL/Iwahori/QuadraticRelation.lean`,
`New.v_mulSingle_neg_inv_mul_mulSingle_eq_one`, Apache 2.0, Copyright 2026 Anthropic PBC). -/
theorem valuation_mulSingle_neg_inv_mul_mulSingle_eq_one {K m : Type*} [Field K] [DecidableEq m]
    (A : ValuationSubring K) (a b : m) {u : Kˣ} (hu : A.valuation (u : K) = 1) (i : m) :
    A.valuation ((Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u : m → Kˣ) i : K) = 1 := by
  simp only [Pi.mul_apply, Units.val_mul, map_mul, Pi.mulSingle_apply]
  split_ifs <;> simp [Units.val_inv_eq_inv_val, hu]

/-- The additive subgroup `{x : K | A.valuation x ≤ 1}` contains `A`, so its relative index in `A`
is `1`. -/
@[simp]
theorem relIndex_leAddSubgroup_one {K : Type*} [Field K] (A : ValuationSubring K) :
    (A.valuation.leAddSubgroup 1).relIndex A.toSubring.toAddSubgroup = 1 :=
  AddSubgroup.relIndex_eq_one.mpr fun _ hx ↦ A.valuation_le_one ⟨_, hx⟩

/-- For a uniformizer `ϖ : K` of a valuation subring `A`, the relative index of
`{x | A.valuation x ≤ A.valuation ϖ}` in `A` equals `Nat.card (IsLocalRing.ResidueField A)`. -/
theorem relIndex_leAddSubgroup_eq_card_residueField {K : Type*} [Field K] (A : ValuationSubring K)
    {ϖ : K} (hϖ_lt : A.valuation ϖ < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation ϖ) :
    (A.valuation.leAddSubgroup (A.valuation ϖ)).relIndex A.toSubring.toAddSubgroup =
      Nat.card (IsLocalRing.ResidueField A) := by
  have hsub :
      (A.valuation.leAddSubgroup (A.valuation ϖ)).addSubgroupOf A.toSubring.toAddSubgroup =
        (IsLocalRing.residue A).toAddMonoidHom.ker := by
    ext a
    simp only [AddSubgroup.mem_addSubgroupOf, Valuation.mem_leAddSubgroup_iff,
      AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      IsLocalRing.residue_eq_zero_iff (R := A), A.valuation_lt_one_iff]
    exact ⟨fun h ↦ h.trans_lt hϖ_lt, hϖ_max a⟩
  rw [AddSubgroup.relIndex, hsub, AddSubgroup.index]
  exact Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (IsLocalRing.residue A).toAddMonoidHom
      IsLocalRing.residue_surjective).toEquiv

/-- For `x`, `y` in `A` with `y ≠ 0`, the index of `{z | v z ≤ v (x y)}` in `A` is the product of
the indices of `{z | v z ≤ v x}` and of `{z | v z ≤ v y}`: multiplication by `y` carries the first
inclusion `{v z ≤ v x} ⊆ A` onto `{v z ≤ v (x y)} ⊆ {v z ≤ v y}`. -/
theorem relIndex_leAddSubgroup_mul {K : Type*} [Field K] (A : ValuationSubring K) {x y : K}
    (hx : A.valuation x ≤ 1) (hy : A.valuation y ≤ 1) (hy₀ : y ≠ 0) :
    (A.valuation.leAddSubgroup (A.valuation (x * y))).relIndex A.toSubring.toAddSubgroup =
      (A.valuation.leAddSubgroup (A.valuation x)).relIndex A.toSubring.toAddSubgroup *
        (A.valuation.leAddSubgroup (A.valuation y)).relIndex A.toSubring.toAddSubgroup := by
  have hv₀ : A.valuation y ≠ 0 := by simpa using hy₀
  -- Multiplication by `y`, as an injective additive map.
  have hf : Function.Injective (AddMonoidHom.mulLeft y) := mul_right_injective₀ hy₀
  have hmap (γ) : (A.valuation.leAddSubgroup γ).map (AddMonoidHom.mulLeft y) =
      A.valuation.leAddSubgroup (γ * A.valuation y) := by
    ext z
    simp only [AddSubgroup.mem_map, Valuation.mem_leAddSubgroup_iff, AddMonoidHom.coe_mulLeft]
    refine ⟨?_, fun hz ↦ ⟨z / y, ?_, mul_div_cancel₀ z hy₀⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [map_mul, mul_comm]
      gcongr
    · rwa [map_div₀, div_le_iff₀ (pos_iff_ne_zero.2 hv₀)]
  have hO : A.toSubring.toAddSubgroup = A.valuation.leAddSubgroup 1 := by
    ext z
    exact (A.valuation_le_one_iff z).symm
  have hle : A.valuation.leAddSubgroup (A.valuation (x * y)) ≤
      A.valuation.leAddSubgroup (A.valuation y) := fun z hz ↦ by
    rw [Valuation.mem_leAddSubgroup_iff, map_mul] at hz
    exact hz.trans (mul_le_of_le_one_left' hx)
  have hle' : A.valuation.leAddSubgroup (A.valuation y) ≤ A.valuation.leAddSubgroup 1 :=
    fun z hz ↦ (Valuation.mem_leAddSubgroup_iff.1 hz).trans hy
  rw [hO, ← AddSubgroup.relIndex_mul_relIndex _ _ _ hle hle', map_mul]
  congr 1
  rw [← AddSubgroup.relIndex_map_map_of_injective (A.valuation.leAddSubgroup (A.valuation x))
    (A.valuation.leAddSubgroup 1) hf, hmap, hmap, one_mul]

/-- The additive index of the subgroup of elements of valuation at most that of `ϖ ^ n`
is the `n`th power of the residue field cardinality for a nonzero uniformizer `ϖ`. -/
theorem relIndex_leAddSubgroup_pow {K : Type*} [Field K] (A : ValuationSubring K)
    {ϖ : K} (hϖ_lt : A.valuation ϖ < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation ϖ)
    (hϖ_ne : ϖ ≠ 0) (n : ℕ) :
    (A.valuation.leAddSubgroup (A.valuation (ϖ ^ n))).relIndex A.toSubring.toAddSubgroup =
      Nat.card (IsLocalRing.ResidueField A) ^ n := by
  have hpos : 0 < A.valuation ϖ := by simp [pos_iff_ne_zero, hϖ_ne]
  induction n with
  | zero => rw [pow_zero, map_one, relIndex_leAddSubgroup_one, pow_zero]
  | succ n ih =>
    have hn : A.valuation (ϖ ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ hpos.le hϖ_lt.le
    rw [pow_succ, A.relIndex_leAddSubgroup_mul hn hϖ_lt.le hϖ_ne, ih,
      A.relIndex_leAddSubgroup_eq_card_residueField hϖ_lt hϖ_max, pow_succ]

/-- The residue of `x ∈ A` satisfies `x ^ q = x` exactly when `|x ^ q - x| < 1`. -/
theorem residue_pow_eq_self_iff {K : Type*} [Field K] (A : ValuationSubring K) (x : A) (q : ℕ) :
    residue A x ^ q = residue A x ↔ A.valuation ((x : K) ^ q - x) < 1 := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, A.valuation_lt_one_iff]
  simp

/-- Every element `x` of the residue field of `A` satisfies `x ^ q = x` exactly when
`|x ^ q - x| < 1` for every `x : K` with `|x| ≤ 1`. -/
theorem forall_pow_eq_self_residueField_iff {K : Type*} [Field K] (A : ValuationSubring K)
    (q : ℕ) : (∀ x : ResidueField A, x ^ q = x) ↔
      ∀ x : K, A.valuation x ≤ 1 → A.valuation (x ^ q - x) < 1 := by
  rw [residue_surjective.forall]
  simp only [residue_pow_eq_self_iff]
  exact ⟨fun h x hx ↦ h ⟨x, (A.valuation_le_one_iff x).1 hx⟩, fun h x ↦ h x (A.valuation_le_one x)⟩

/-- **Divisibility of the value group from prime exponents.** Let `n ≠ 0`. If, for every prime
`ℓ ∣ n`, every value of `A` is the `ℓ`-th power of a value, then every unit of the value group of
`A` is an `n`-th power. -/
theorem surjective_pow_valueGroup_of_forall_prime_dvd {K : Type*} [Field K]
    (A : ValuationSubring K) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ∀ y : K, ∃ c : K, A.valuation c ^ ℓ = A.valuation y) :
    Function.Surjective fun γ : A.ValueGroupˣ ↦ γ ^ n := by
  refine TauCeti.surjective_pow_of_forall_prime_dvd hn fun ℓ hℓ hℓn γ ↦ ?_
  obtain ⟨y, hy⟩ := A.valuation_surjective γ
  obtain ⟨c, hc⟩ := h ℓ hℓ hℓn y
  obtain ⟨u, hu⟩ := (exists_unit_eq_pow_iff (a := γ) (n := ℓ)).mpr ⟨_, (hc.trans hy).symm⟩
  exact ⟨u, hu.symm⟩

/-- The inclusion between two valuation subrings `R ≤ S` commutes with coercion to the ambient
field `K`. -/
@[simp]
theorem coe_inclusion {K : Type*} [Field K] {R S : ValuationSubring K} (h : R ≤ S) (a : R) :
    ((R.inclusion S h a : S) : K) = (a : K) := by
  rw [ValuationSubring.inclusion]
  exact Subring.coe_inclusion h a

end ValuationSubring

namespace Valuation

/-- Monotonicity of a family of field elements under a valuation `v` agrees with monotonicity under
the valuation of `v.valuationSubring`. -/
theorem monotone_iff_valuationSubring {K Γ₀ m : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Preorder m] (v : Valuation K Γ₀) (f : m → K) :
    (Monotone fun i ↦ v (f i)) ↔ Monotone fun i ↦ v.valuationSubring.valuation (f i) :=
  (Valuation.isEquiv_valuation_valuationSubring v).monotone_valuation_comp_map_iff
    (ι := RingHom.id K) (t := f)

/-- If the valuation subring of `w` contains that of `v`, then `w` is monotone in `v`: from
`v x ≤ v y` it follows that `w x ≤ w y`. -/
theorem map_le_map_of_valuationSubring_le {K Γ₀ Γ₁ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
    {v : Valuation K Γ₀} {w : Valuation K Γ₁} (h : v.valuationSubring ≤ w.valuationSubring)
    {x y : K} (hxy : v x ≤ v y) : w x ≤ w y := by
  apply (isEquiv_valuation_valuationSubring w).le_iff_le.mpr
  have hv := (isEquiv_valuation_valuationSubring v).le_iff_le.mp hxy
  simpa only [ValuationSubring.mapOfLE_valuation_apply] using
    ValuationSubring.monotone_mapOfLE _ _ h hv

/-- If the units of the value group `Γ₀` of `v : Valuation K Γ₀` are multiplicatively Archimedean,
then so are the units of the value group of `v.valuationSubring`. -/
theorem mulArchimedean_valueGroup_units_valuationSubring {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀ˣ] (v : Valuation K Γ₀) :
    MulArchimedean v.valuationSubring.ValueGroupˣ := by
  refine ⟨fun x y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := v.valuationSubring.valuation_surjective x
  obtain ⟨b, hb⟩ := v.valuationSubring.valuation_surjective y
  have heqv := Valuation.isEquiv_valuation_valuationSubring v
  have ha0 : v a ≠ 0 := fun h0 ↦ by
    have := heqv.eq_zero.mp h0; rw [ha] at this; exact Units.ne_zero x this
  have hb0 : v b ≠ 0 := fun h0 ↦ by
    have := heqv.eq_zero.mp h0; rw [hb] at this; exact Units.ne_zero y this
  have hb1 : (1 : Γ₀ˣ) < Units.mk0 (v b) hb0 := by
    rw [← Units.val_lt_val, Units.val_one, Units.val_mk0, ← map_one v]
    exact heqv.lt_iff_lt.mpr (by rw [map_one, hb]; exact Units.val_lt_val.mpr hy)
  obtain ⟨n, hn⟩ := MulArchimedean.arch (Units.mk0 (v a) ha0) hb1
  refine ⟨n, Units.val_le_val.mp ?_⟩
  rw [Units.val_pow_eq_pow_val, ← ha, ← hb, ← map_pow]
  exact heqv.le_iff_le.mp (by simpa [← Units.val_le_val, map_pow] using hn)

/-- If `S` is the localization of `R` at a submonoid `M`, a valuation `v` on a `S`-algebra `K` is
at most `1` on the image of `R`, and at least `1` on the image of `M`, then `v` is at most `1` on
the image of `S`.

Adapted from `New.Variety.algebraMap_mem_of_isLocalization` in `grh/src/Lib/Shimura/Eigenspace.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem le_one_of_isLocalization {R S K Γ₀ : Type*} [CommSemiring R] [CommSemiring S]
    [Ring K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    [LinearOrderedCommMonoidWithZero Γ₀] (M : Submonoid R) [IsLocalization M S]
    (v : Valuation K Γ₀) (hR : ∀ r : R, v (algebraMap R K r) ≤ 1)
    (hM : ∀ m ∈ M, 1 ≤ v (algebraMap R K m)) (x : S) :
    v (algebraMap S K x) ≤ 1 := by
  obtain ⟨⟨c, m⟩, hx⟩ := IsLocalization.surj M x
  calc
    v (algebraMap S K x) = v (algebraMap S K x) * 1 := (mul_one _).symm
    _ ≤ v (algebraMap S K x) * v (algebraMap R K m) := mul_le_mul' le_rfl (hM m.val m.property)
    _ = v (algebraMap R K c) := by
      rw [← map_mul, IsScalarTower.algebraMap_apply R S K, ← map_mul, hx,
        ← IsScalarTower.algebraMap_apply R S K]
    _ ≤ 1 := hR c

end Valuation

namespace ValuationSubring

/-- If `S` is the localization of `R` at a submonoid `M`, `R` maps into a valuation subring `A` of
`K`, and every element of `M` has valuation at least `1` in `A`, then `S` maps into `A`.

Adapted from `New.Variety.algebraMap_mem_of_isLocalization` in `grh/src/Lib/Shimura/Eigenspace.lean`
of [grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem algebraMap_mem_of_isLocalization {R S K : Type*} [CommSemiring R] [CommSemiring S]
    [Field K] [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
    (M : Submonoid R) [IsLocalization M S] (A : ValuationSubring K)
    (hR : ∀ r : R, algebraMap R K r ∈ A)
    (hM : ∀ m ∈ M, 1 ≤ A.valuation (algebraMap R K m)) (x : S) :
    algebraMap S K x ∈ A :=
  (A.valuation_le_one_iff _).mp <|
    Valuation.le_one_of_isLocalization M A.valuation
      (fun r ↦ (A.valuation_le_one_iff _).mpr (hR r)) hM x

end ValuationSubring

namespace RingHom

/-- Restricting a field homomorphism `l : K →+* L` to a smaller valuation subring `O ≤ U.comap l`
factors through `O.inclusion (U.comap l) h_le`. -/
theorem restrict_eq_comp_inclusion {K L : Type*} [Field K] [Field L]
    (l : K →+* L) (U : ValuationSubring L) (O : ValuationSubring K) (h_le : O ≤ U.comap l) :
    l.restrict O U h_le =
      (l.restrict (U.comap l) U (fun _ h ↦ h)).comp (O.inclusion (U.comap l) h_le) := by
  ext a
  rw [RingHom.comp_apply, RingHom.coe_restrict_apply l O U h_le,
    RingHom.coe_restrict_apply l (U.comap l) U (fun _ h ↦ h), ValuationSubring.coe_inclusion]

end RingHom
