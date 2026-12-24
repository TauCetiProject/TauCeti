/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.FiniteLevel
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Basic

import TauCeti.RepresentationTheory.Induction.FiniteDimensional.LeftCoset

/-!
# Geometric representations under induction and restriction

Let `ι : W' →* W` be an injective homomorphism whose image has finite index, for instance the
inclusion of the Weil group of a finite extension `L/K` of local fields, and let `d` be a
homomorphism from `W` to a commutative group, for instance the degree. This file compares the
weights of a representation `ρ` of `W'` with those of the coinduced representation
`Representation.coind ι ρ`, which is the induced one because the index is finite.

Let `ρ` have finite image on the kernel of `d ∘ ι`. If `d w ^ f = d (ι w')` with `f ≠ 0`, then the
induced representation is mixed at `w` relative to `q` exactly when `ρ` is mixed at `w'` relative
to `q ^ f`, and every weight of `ρ(w')` relative to `q ^ f` occurs in the induced representation at
`w`, relative to `q`, with its multiplicity multiplied by the index
(`Representation.isMixed_coind_apply_iff`, `Representation.weightMultiset_coind_apply`). A power of
`w` lies in the normal core of the image and acts on the induced representation through the
conjugates of an element of `W'`, all with the same value under `d`.

For Weil groups `d (ι w') = f · d' w'`, where `d'` is the degree of `W_L` and `f` the residue
degree, so one takes for `w` an element of `W_K` with the same degree as `w'`. Thus the induced
representation is geometric relative to `q` exactly when `ρ` is geometric relative to `q ^ f`
(`Representation.isGeometric_coind_iff`). The base has to change: relative to `q` itself, `ρ` could
be geometric with weights not divisible by `f`, and then the induced representation has weights
which are not integers.

The same change of base governs restriction: `ρ` is geometric relative to `q` exactly when its
restriction along `ι` is geometric relative to `q ^ f` (`Representation.isGeometric_comp_iff`).

## Main results

* `Representation.isMixed_coind_apply_iff`, `Representation.weightMultiset_coind_apply`: weights
  of an induced representation.
* `Representation.isGeometric_coind_iff`: induction and geometricity.
* `Representation.isMixed_apply_iff_of_pow_eq`, `Representation.weightMultiset_apply_eq_of_pow_eq`,
  `Representation.isGeometric_comp_iff`: the same for restriction.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §3.2, proof of Proposition 3.10(2).
-/

public section

open Module TauCeti

namespace Representation

variable {E W W' V N : Type*} [Field E] [Algebra ℚ E] [Group W] [Group W']
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] {q : ℝ} {f : ℕ}

/-! ### Elements whose degrees are related by a power -/

section Restriction

variable {ρ : Representation E W V}

/-- Let `ρ` have finite image on the kernel of `d`, and let `d w ^ f = d w'` with `f ≠ 0`. Then
`ρ(w)` is mixed relative to `q` exactly when `ρ(w')` is mixed relative to `q ^ f`. -/
theorem isMixed_apply_iff_of_pow_eq [Monoid N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) (hf : f ≠ 0) (hq : 0 ≤ q) {w w' : W}
    (h : d w ^ f = d w') : IsMixed q (ρ w) ↔ IsMixed (q ^ f) (ρ w') := by
  rw [← isMixed_pow_iff hf hq, ← map_pow]
  exact isMixed_apply_iff_of_finite_image_ker hd (by rw [map_pow, h])

/-- Let `ρ` have finite image on the kernel of `d`, and let `d w ^ f = d w'` with `f ≠ 0`. Then the
weights of `ρ(w)` relative to `q` are those of `ρ(w')` relative to `q ^ f`. -/
theorem weightMultiset_apply_eq_of_pow_eq [Monoid N] {d : W →* N}
    (hd : (ρ '' (d.ker : Set W)).Finite) (hf : f ≠ 0) (hq : 0 ≤ q) {w w' : W}
    (h : d w ^ f = d w') : weightMultiset q (ρ w) = weightMultiset (q ^ f) (ρ w') := by
  rw [← weightMultiset_pow hf hq, ← map_pow]
  exact weightMultiset_apply_eq_of_finite_image_ker hd (by rw [map_pow, h])

/-- **Restriction and geometricity.** Let `ρ` have finite image on the kernel of `d`, and let
`ι : W' →* W` be such that the values of `d` on the image of `ι` are the `f`-th powers of the values
of `d`, as for the Weil group of a finite extension with residue degree `f`. Then the restriction of
`ρ` along `ι` is geometric relative to `q ^ f` exactly when `ρ` is geometric relative to `q`. -/
theorem isGeometric_comp_iff [CommGroup N] {d : W →* N} (hd : (ρ '' (d.ker : Set W)).Finite)
    (ι : W' →* W) (hf : f ≠ 0) (hq : 0 ≤ q)
    (h : (d.comp ι).range = (d ^ f).range) :
    IsGeometric (ρ.comp ι) (q ^ f) ↔ ρ.IsGeometric q := by
  simp only [isGeometric_iff, MonoidHom.comp_apply]
  refine ⟨fun hρ w ↦ ?_, fun hρ w' ↦ ?_⟩
  · obtain ⟨w', hw'⟩ : (d ^ f) w ∈ (d.comp ι).range := h ▸ ⟨w, rfl⟩
    exact (isMixed_apply_iff_of_pow_eq hd hf hq hw'.symm).mpr (hρ w')
  · obtain ⟨w, hw⟩ : (d.comp ι) w' ∈ (d ^ f).range := h ▸ ⟨w', rfl⟩
    exact (isMixed_apply_iff_of_pow_eq hd hf hq hw).mp (hρ w)

end Restriction

/-! ### Induced representations -/

section Induction

variable {ι : W' →* W} [ι.range.FiniteIndex] {ρ : Representation E W' V} [CommGroup N] {d : W →* N}
  {w : W} {w' : W'}

omit [Algebra ℚ E] [FiniteDimensional E V] in
/-- The computation behind the weights of an induced representation. If `d w ^ f = d (ι w')`, then
some power `w ^ (f * m)` acts on the induced representation, in coset coordinates, diagonally
through elements `u i` of `W'` with `d (ι (u i)) = d (ι (w' ^ m))`. -/
private theorem exists_conj_coind_pow_eq_piMap (hι : Function.Injective ι)
    (ρ : Representation E W' V) (h : d w ^ f = d (ι w')) :
    ∃ m ≠ 0, ∃ (e : coindV ι ρ ≃ₗ[E] (W ⧸ ι.range → V)) (u : W ⧸ ι.range → W'),
      (∀ i, d.comp ι (u i) = d.comp ι (w' ^ m)) ∧
        e.conj (coind ι ρ w ^ (f * m)) = LinearMap.piMap fun i ↦ ρ (u i) := by
  have hmem : w ^ (f * ι.range.normalCore.index) ∈ ι.range.normalCore := by
    rw [mul_comm, pow_mul]
    exact pow_mem (ι.range.normalCore.pow_index_mem w) f
  let e := MonoidHom.ofInjective hι
  refine ⟨ι.range.normalCore.index, Subgroup.FiniteIndex.index_ne_zero,
    (LinearEquiv.ofEq _ _ (coindV_range_subtype ι hι ρ)).symm.trans (coindVEquivPi ι.range _),
    fun i ↦ e.symm ⟨((QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm i).out * _ * _,
      hmem _⟩, fun i ↦ ?_, ?_⟩
  · rw [MonoidHom.comp_apply, ← MonoidHom.ofInjective_apply hι, e.apply_symm_apply]
    simp [pow_mul, h]
  · rw [← map_pow, ← LinearEquiv.conj_trans, LinearEquiv.trans_apply, conj_coind_range_subtype,
      coindVEquivPi_conj_coind_of_mem_normalCore _ _ hmem]
    -- `ρ.comp e.symm` takes at `x` the value `ρ (e.symm x)` by definition.
    rfl

/-- **The induced representation at an element.** Let `ι : W' →* W` be injective with image of
finite index, let `d` be a homomorphism from `W` to a commutative group, and let `ρ` have finite
image on the kernel of `d ∘ ι`. If `d w ^ f = d (ι w')` with `f ≠ 0`, then the induced
representation is mixed at `w` relative to `q` exactly when `ρ(w')` is mixed relative to `q ^ f`. -/
theorem isMixed_coind_apply_iff (hι : Function.Injective ι)
    (hd : (ρ '' ((d.comp ι).ker : Set W')).Finite) (hf : f ≠ 0) (hq : 0 ≤ q)
    (h : d w ^ f = d (ι w')) :
    IsMixed q (coind ι ρ w) ↔ IsMixed (q ^ f) (ρ w') := by
  obtain ⟨m, hm, e, u, hu, he⟩ := exists_conj_coind_pow_eq_piMap hι ρ h
  rw [← isMixed_pow_iff (mul_ne_zero hf hm) hq, ← isMixed_conj_iff e, he, isMixed_piMap_iff,
    ← isMixed_pow_iff hm (pow_nonneg hq f), ← pow_mul, ← map_pow]
  simp only [isMixed_apply_iff_of_finite_image_ker hd (hu _), forall_const]

/-- **The weights of an induced representation.** Let `ι : W' →* W` be injective with image of
finite index, let `d` be a homomorphism from `W` to a commutative group, and let `ρ` have finite
image on the kernel of `d ∘ ι`. If `d w ^ f = d (ι w')` with `f ≠ 0`, then the weights of the
induced representation at `w` relative to `q` are those of `ρ(w')` relative to `q ^ f`, each with
its multiplicity multiplied by the index. -/
theorem weightMultiset_coind_apply (hι : Function.Injective ι)
    (hd : (ρ '' ((d.comp ι).ker : Set W')).Finite) (hf : f ≠ 0) (hq : 0 ≤ q)
    (h : d w ^ f = d (ι w')) :
    weightMultiset q (coind ι ρ w) = ι.range.index • weightMultiset (q ^ f) (ρ w') := by
  obtain ⟨m, hm, e, u, hu, he⟩ := exists_conj_coind_pow_eq_piMap hι ρ h
  have := Fintype.ofFinite (W ⧸ ι.range)
  rw [← weightMultiset_pow (mul_ne_zero hf hm) hq, ← weightMultiset_conj e, he,
    weightMultiset_piMap, ← weightMultiset_pow hm (pow_nonneg hq f), ← pow_mul, ← map_pow]
  simp only [weightMultiset_apply_eq_of_finite_image_ker hd (hu _), Finset.sum_const,
    Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- **Induction and geometricity.** Let `ι : W' →* W` be injective with image of finite index, let
`ρ` have finite image on the kernel of `d ∘ ι`, and let the values of `d` on the image of `ι` be the
`f`-th powers of the values of `d`, as for the Weil group of a finite extension with residue degree
`f`. Then the representation induced from `ρ` is geometric relative to `q` exactly when `ρ` is
geometric relative to `q ^ f`. -/
theorem isGeometric_coind_iff (hι : Function.Injective ι)
    (hd : (ρ '' ((d.comp ι).ker : Set W')).Finite) (hf : f ≠ 0) (hq : 0 ≤ q)
    (h : (d.comp ι).range = (d ^ f).range) :
    (coind ι ρ).IsGeometric q ↔ ρ.IsGeometric (q ^ f) := by
  simp only [isGeometric_iff]
  refine ⟨fun hρ w' ↦ ?_, fun hρ w ↦ ?_⟩
  · obtain ⟨w, hw⟩ : (d.comp ι) w' ∈ (d ^ f).range := h ▸ ⟨w', rfl⟩
    exact (isMixed_coind_apply_iff hι hd hf hq hw).mp (hρ w)
  · obtain ⟨w', hw'⟩ : (d ^ f) w ∈ (d.comp ι).range := h ▸ ⟨w, rfl⟩
    exact (isMixed_coind_apply_iff hι hd hf hq hw'.symm).mpr (hρ w')

end Induction

end Representation
