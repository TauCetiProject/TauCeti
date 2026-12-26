/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Root enumerations

Let `f` be a polynomial over a commutative semiring `R` and let `L` be an `R`-algebra that is a
domain. A family `x : ι → L` indexed by a finite type is a *root enumeration* of `f` when it lists
the roots of `f` in `L` with multiplicity: the multiset of roots of the image of `f` in `L[X]` is
the image of `x`.

Resolvents, discriminants and the elementary symmetric functions of the roots are all computed
from such a listing, and two facts are implicit whenever the roots are indexed by a finite set of
the size of the degree. Both are stated here.

* *Splitting.* If `x : ι → L` is a root enumeration of `f` and `ι` has at least as many elements
  as the degree of the image of `f` in `L` (in particular, if it has at least `f.natDegree`
  elements), then the image of `f` in `L` splits. A polynomial whose image in `L` does not split
  can still have a root enumeration in `L`, but any such enumeration has strictly fewer entries
  than the degree of that image.
* *Separability.* Over any domain `L`, a root enumeration is injective if and only if the multiset
  of mapped roots has no repetitions. When `L` is a field and the image of `f` in `L` is nonzero,
  a root enumeration with at least as many entries as the degree of that image is injective if and
  only if the image of `f` in `L` is separable; over a base field `K`, for a nonzero `g` and any
  domain `K`-algebra `L`, a root enumeration with at least `g.natDegree` entries is injective if
  and only if `g` is separable. For a nonzero polynomial with a full-degree root enumeration,
  inseparability forces the listing to repeat a root, so a permutation of the indices is no longer
  determined by the permutation of the roots that it induces.

Conversely, a polynomial whose image in `L` splits has a root enumeration indexed by any finite
type whose size is the degree of the image of `f` in `L`. Reading Vieta's formulas through a
full-degree enumeration expresses the elementary symmetric polynomials evaluated at `x` through
the coefficients of `f`.

Any injective family of roots of `f` in `L` with at least as many entries as the degree of the
image of `f` in `L` (in particular, a numbering of the distinct root set by `Fin f.natDegree`) is
already a root enumeration: its entries exhaust the root-count bound, so no multiplicity can exceed
one. Any enumeration with at least `f.natDegree` entries preserves the degree and leading
coefficient under base change and gives the mapped polynomial as the image of its leading
coefficient times the product of its linear factors, including annihilating base change in degree
zero.

## Main definitions

* `Polynomial.IsRootEnumeration f x`: `x` lists the roots of `f` in `L`, with multiplicity.
* `Polynomial.rootEnumeration f L ι`: a chosen such listing indexed by `ι`, when one exists.

## Main results

* `Polynomial.isRootEnumeration_of_injective`: an injective family of roots with at least as many
  entries as the degree of the image of `f` in `L` is a root enumeration, without a separability
  assumption.
* `Polynomial.isRootEnumeration_numbering`: in particular, a degree-sized numbering of the root set
  by `Fin f.natDegree` is a root enumeration.
* `Polynomial.IsRootEnumeration.natDegree_map`, `Polynomial.IsRootEnumeration.leadingCoeff_map`:
  an enumeration with at least `f.natDegree` entries makes base change preserve the degree and
  leading coefficient.
* `Polynomial.IsRootEnumeration.map_eq_C_mul_prod_X_sub_C`: its factorization retaining the
  image of the source leading coefficient.
* `Polynomial.IsRootEnumeration.splits`: an enumeration with at least as many entries as the
  degree of the image of `f` in `L` makes `f` split in `L`.
* `Polynomial.exists_isRootEnumeration_iff_splits`: a polynomial has an enumeration indexed by a
  type whose size is the degree of its image in `L` if and only if it splits in `L`.
* `Polynomial.exists_isRootEnumeration`, `Polynomial.Monic.exists_isRootEnumeration`: in particular
  every polynomial (and every monic polynomial of degree `Fintype.card ι`) has an enumeration of
  its mapped degree in every algebraically closed field.
* `Polynomial.Monic.isRootEnumeration_algebraMap_comp_iff`: along an injective `R → L`, the
  images of `d : ι → R` enumerate the roots of a monic `f` with `f.natDegree ≤ Fintype.card ι`
  exactly when `f = ∏ i, (X - C (d i))`.
* `Polynomial.isRootEnumeration_rootEnumeration`,
  `Polynomial.isRootEnumeration_rootEnumeration_of_splits`,
  `Polynomial.Monic.isRootEnumeration_rootEnumeration`: the chosen family
  `Polynomial.rootEnumeration f L ι` is a root enumeration whenever one exists, in particular when
  the image of `f` in `L` splits and has degree `Fintype.card ι`, or for a monic polynomial of
  degree `Fintype.card ι` in an algebraically closed field.
* `Polynomial.Monic.roots_eq_map_rootEnumeration`, `Polynomial.Monic.injective_rootEnumeration`:
  for a monic polynomial over an algebraically closed field the chosen family lists its roots, and
  for a monic separable polynomial its entries are distinct.
* `Polynomial.IsRootEnumeration.injective_iff_nodup_roots`: an enumeration is injective if and only
  if the mapped root multiset has no repetitions.
* `Polynomial.IsRootEnumeration.injective_iff_separable`: over a base field, an enumeration in any
  domain of the roots of a nonzero `g` with at least `g.natDegree` entries is injective if and only
  if `g` is separable.
* `Polynomial.IsRootEnumeration.injective_iff_separable_map`: an enumeration in a field `E` with
  at least as many entries as the degree of the nonzero image of `f` in `E` is injective if and
  only if that image is separable.
* `Polynomial.IsRootEnumeration.range_eq_rootSet`: the entries of an enumeration are the roots.
* `Polynomial.IsRootEnumeration.aeval_eq_zero`: every entry of an enumeration is a root.
* `Polynomial.IsRootEnumeration.eq_C_mul_prod_X_sub_C`: an enumeration with enough entries
  gives a complete linear factorization of the mapped polynomial.
* `Polynomial.IsRootEnumeration.leadingCoeff_map_mul_aeval_esymm_eq_coeff`,
  `Polynomial.IsRootEnumeration.aeval_esymm_eq_coeff`: Vieta's formulas, read through an
  enumeration with at least as many entries as the mapped degree (and, for a monic polynomial, at
  least `f.natDegree` entries).
-/

public section

open Finset

namespace Polynomial

section CommSemiring

variable {R L M ι κ : Type*} [CommSemiring R] [CommRing L] [IsDomain L] [Algebra R L]
  [Fintype ι] [Fintype κ]

/-- `x` is a **root enumeration** of `f` in `L`: it lists the roots of `f` in `L` with
multiplicity, so that the multiset of roots of the image of `f` in `L[X]` is the image of `x`. -/
def IsRootEnumeration (f : R[X]) (x : ι → L) : Prop :=
  (f.map (algebraMap R L)).roots = univ.val.map x

variable {f : R[X]} {x : ι → L}

/-- The defining property of a root enumeration. -/
theorem isRootEnumeration_iff : IsRootEnumeration f x ↔
    (f.map (algebraMap R L)).roots = univ.val.map x :=
  Iff.rfl

/-- Reindexing an enumeration along a bijection gives an enumeration. -/
@[simp]
theorem isRootEnumeration_comp_equiv_iff (e : κ ≃ ι) :
    IsRootEnumeration f (x ∘ e) ↔ IsRootEnumeration f x := by
  rw [isRootEnumeration_iff, isRootEnumeration_iff, ← Multiset.map_map,
    Multiset.map_univ_val_equiv]

/-- Base change along a scalar tower preserves root enumerations. -/
@[simp]
theorem isRootEnumeration_map {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] (f : R[X]) (x : ι → L) :
    (f.map (algebraMap R S)).IsRootEnumeration x ↔ f.IsRootEnumeration x := by
  rw [isRootEnumeration_iff, isRootEnumeration_iff, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq]

/-- Base change from `ℤ[X]` along `Int.castRingHom S` preserves root enumerations (`simp`-normal
companion to `isRootEnumeration_map` after `algebraMap_int_eq`). -/
@[simp]
theorem isRootEnumeration_map_intCastRingHom {S : Type*} [CommRing S] [Algebra S L]
    (f : ℤ[X]) (x : ι → L) :
    (f.map (Int.castRingHom S)).IsRootEnumeration x ↔ f.IsRootEnumeration x := by
  simpa only [algebraMap_int_eq] using isRootEnumeration_map (R := ℤ) (S := S) f x

namespace IsRootEnumeration

/-- The number of entries of an enumeration is the number of roots of `f` in `L`. -/
theorem card_roots (hx : IsRootEnumeration f x) :
    Multiset.card (f.map (algebraMap R L)).roots = Fintype.card ι := by
  rw [isRootEnumeration_iff.mp hx, Multiset.card_map, card_val, card_univ]

/-- An enumeration has at most `f.natDegree` entries. -/
theorem card_le_natDegree (hx : IsRootEnumeration f x) : Fintype.card ι ≤ f.natDegree :=
  hx.card_roots ▸ (card_roots' _).trans natDegree_map_le

/-- Every entry of a root enumeration is a root of the polynomial. -/
@[simp]
theorem aeval_eq_zero (hx : IsRootEnumeration f x) (i : ι) : aeval (x i) f = 0 := by
  have hmem : x i ∈ (f.map (algebraMap R L)).roots := by
    rw [isRootEnumeration_iff.mp hx]
    exact Multiset.mem_map_of_mem x (mem_univ i)
  rw [← eval_map_algebraMap]
  exact isRoot_of_mem_roots hmem

/-- An enumeration with at least as many entries as the degree of the image of `f` in `L` has
exactly that many entries, since the number of roots never exceeds the degree. This applies in
particular when the enumeration has at least `f.natDegree` entries, by `natDegree_map_le`. -/
theorem natDegree_map_eq_card (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).natDegree = Fintype.card ι :=
  le_antisymm hdeg (hx.card_roots ▸ card_roots' _)

/-- **An enumeration forces splitting.** If `x` enumerates the roots of `f` in `L` and has at
least as many entries as the degree of the image of `f` in `L` (for instance, at least
`f.natDegree` entries), then `f` splits in `L`. -/
theorem splits (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).Splits :=
  splits_iff_card_roots.mpr (hx.card_roots.trans (hx.natDegree_map_eq_card hdeg).symm)

/-- An enumeration with at least as many entries as the degree of the mapped polynomial gives
its complete linear factorization, including the leading coefficient. -/
theorem eq_C_mul_prod_X_sub_C (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    f.map (algebraMap R L) =
      C (f.map (algebraMap R L)).leadingCoeff * ∏ i, (X - C (x i)) := by
  conv_lhs =>
    rw [(hx.splits hdeg).eq_prod_roots, isRootEnumeration_iff.mp hx,
      Multiset.map_map, ← prod_eq_multiset_prod]
  rfl

/-- An enumeration with at least `f.natDegree` entries makes base change preserve the degree. This
includes annihilating base change in degree zero. -/
theorem natDegree_map (hx : IsRootEnumeration f x) (hdeg : f.natDegree ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).natDegree = f.natDegree :=
  le_antisymm natDegree_map_le (hdeg.trans (hx.card_roots ▸ card_roots' _))

/-- An enumeration with at least `f.natDegree` entries makes base change preserve the leading
coefficient. -/
theorem leadingCoeff_map (hx : IsRootEnumeration f x) (hdeg : f.natDegree ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).leadingCoeff = algebraMap R L f.leadingCoeff := by
  simp only [leadingCoeff, coeff_map, hx.natDegree_map hdeg]

/-- An enumeration with at least `f.natDegree` entries factors the mapped polynomial with the image
of its source leading coefficient, including zero and annihilating base change in degree zero. -/
theorem map_eq_C_mul_prod_X_sub_C (hx : IsRootEnumeration f x)
    (hdeg : f.natDegree ≤ Fintype.card ι) :
    f.map (algebraMap R L) = C (algebraMap R L f.leadingCoeff) * ∏ i, (X - C (x i)) := by
  simpa only [hx.leadingCoeff_map hdeg] using
    hx.eq_C_mul_prod_X_sub_C (natDegree_map_le.trans hdeg)

/-- An enumeration with at least as many entries as the degree of the image of `f` in `L` is
carried by an injective algebra morphism to an enumeration in the target. -/
theorem map [CommRing M] [IsDomain M] [Algebra R M] (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) (φ : L →ₐ[R] M)
    (hφ : Function.Injective φ) :
    IsRootEnumeration f (φ ∘ x) := by
  rw [isRootEnumeration_iff, ← φ.comp_algebraMap, ← Polynomial.map_map,
    (hx.splits hdeg).roots_map_of_injective (i := (φ : L →+* M)) hφ, isRootEnumeration_iff.mp hx,
    Multiset.map_map, RingHom.coe_coe]

/-- An enumeration is injective if and only if the multiset of mapped roots has no repetitions. -/
theorem injective_iff_nodup_roots (hx : IsRootEnumeration f x) :
    Function.Injective x ↔ (f.map (algebraMap R L)).roots.Nodup := by
  rw [isRootEnumeration_iff.mp hx, Multiset.nodup_map_iff_inj_on univ.nodup]
  simp [Function.Injective]

end IsRootEnumeration

/-- An injective family of roots of `f` in `L` with at least as many entries as the degree of the
image of `f` in `L` is a root enumeration. No separability or nonvanishing assumption is needed:
the entries exhaust the root-count bound, so no multiplicity can exceed one. -/
theorem isRootEnumeration_of_injective (hinj : Function.Injective x)
    (hmem : ∀ i, x i ∈ (f.map (algebraMap R L)).roots)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) :
    IsRootEnumeration f x := by
  rw [isRootEnumeration_iff]
  refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
  · refine (Multiset.le_iff_subset (univ.nodup.map hinj)).mpr fun a ha ↦ ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp ha
    exact hmem i
  · simpa using (card_roots' _).trans hdeg

/-- **Root enumerations exist exactly for split polynomials.** If the image of `f` in `L` has
degree `Fintype.card ι`, then `f` has a root enumeration in `L` indexed by `ι` if and only if `f`
splits in `L`. -/
theorem exists_isRootEnumeration_iff_splits
    (hdeg : (f.map (algebraMap R L)).natDegree = Fintype.card ι) :
    (∃ x : ι → L, IsRootEnumeration f x) ↔ (f.map (algebraMap R L)).Splits := by
  classical
  refine ⟨fun ⟨x, hx⟩ ↦ splits_iff_card_roots.mpr (hx.card_roots.trans hdeg.symm), fun hs ↦ ?_⟩
  have hcard : Fintype.card ι = Fintype.card (f.map (algebraMap R L)).roots.ToType := by
    rw [Multiset.card_coe, ← hdeg, hs.natDegree_eq_card_roots]
  let e := Fintype.equivOfCardEq hcard
  refine ⟨fun i ↦ (e i : L), ?_⟩
  have h := Multiset.map_univ_coe (f.map (algebraMap R L)).roots
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map] at h
  exact h.symm

variable (L ι) in
/-- **A chosen root enumeration.** When `f` has a root enumeration in `L` indexed by `ι`,
`f.rootEnumeration L ι` is one (`Polynomial.isRootEnumeration_rootEnumeration`); otherwise it is an
unspecified family. It numbers the roots of `f` once and for all, so that data indexed by `ι` can
be attached to the roots of `f`. -/
noncomputable def rootEnumeration (f : R[X]) : ι → L :=
  Classical.epsilon (IsRootEnumeration f)

/-- If `f` has a root enumeration in `L` indexed by `ι`, then the chosen one is a root
enumeration. -/
theorem isRootEnumeration_rootEnumeration (h : ∃ x : ι → L, IsRootEnumeration f x) :
    IsRootEnumeration f (f.rootEnumeration L ι) :=
  Classical.epsilon_spec h

/-- If the image of `f` in `L` splits and has degree `Fintype.card ι`, then the chosen family
`f.rootEnumeration L ι` is a root enumeration. -/
theorem isRootEnumeration_rootEnumeration_of_splits (hs : (f.map (algebraMap R L)).Splits)
    (hdeg : (f.map (algebraMap R L)).natDegree = Fintype.card ι) :
    IsRootEnumeration f (f.rootEnumeration L ι) :=
  isRootEnumeration_rootEnumeration ((exists_isRootEnumeration_iff_splits hdeg).2 hs)

namespace IsRootEnumeration

/-- **Vieta's formulas, read through a root enumeration.** If `x` enumerates the roots in `L` of
`f` and has at least as many entries as the degree of the image of `f` in `L`, then for every
`k ≤ Fintype.card ι` the leading coefficient of the mapped polynomial times the `k`-th elementary
symmetric polynomial evaluated at `x` is `(-1) ^ k` times the coefficient of `f` in degree
`Fintype.card ι - k`. -/
theorem leadingCoeff_map_mul_aeval_esymm_eq_coeff (hx : IsRootEnumeration f x)
    (hdeg : (f.map (algebraMap R L)).natDegree ≤ Fintype.card ι) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    (f.map (algebraMap R L)).leadingCoeff * MvPolynomial.aeval x (MvPolynomial.esymm ι R k) =
      (-1) ^ k * algebraMap R L (f.coeff (Fintype.card ι - k)) := by
  set g := f.map (algebraMap R L)
  have hdegg : g.natDegree = Fintype.card ι := hx.natDegree_map_eq_card hdeg
  have hvieta := coeff_eq_esymm_roots_of_card (hx.card_roots.trans hdegg.symm)
    (k := Fintype.card ι - k) (hdegg ▸ Nat.sub_le _ _)
  rw [hdegg, Nat.sub_sub_self hk, isRootEnumeration_iff.mp hx, coeff_map] at hvieta
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hvieta]
  calc
    g.leadingCoeff * (univ.val.map x).esymm k =
        ((-1) ^ k * (-1) ^ k) * (g.leadingCoeff * (univ.val.map x).esymm k) := by
      rw [← mul_pow]; simp
    _ = (-1) ^ k * (g.leadingCoeff * (-1) ^ k * (univ.val.map x).esymm k) := by ring

/-- **Vieta's formulas, read through a root enumeration of a monic polynomial.** If `x` enumerates
the roots in `L` of the monic polynomial `f` with `f.natDegree ≤ Fintype.card ι`, then for every
`k ≤ Fintype.card ι` the `k`-th elementary symmetric polynomial evaluated at `x` is `(-1) ^ k`
times the coefficient of `f` in degree `Fintype.card ι - k`. -/
theorem aeval_esymm_eq_coeff (hx : IsRootEnumeration f x) (hf : f.Monic)
    (hdeg : f.natDegree ≤ Fintype.card ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    MvPolynomial.aeval x (MvPolynomial.esymm ι R k) =
      (-1) ^ k * algebraMap R L (f.coeff (Fintype.card ι - k)) := by
  simpa [(hf.map (algebraMap R L)).leadingCoeff] using
    hx.leadingCoeff_map_mul_aeval_esymm_eq_coeff (natDegree_map_le.trans hdeg) hk

end IsRootEnumeration

end CommSemiring

section CommRing

variable {R L ι : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L] [Fintype ι]
  {f : R[X]} {x : ι → L}

/-- The entries of an enumeration are exactly the roots of `f` in `L`. -/
theorem IsRootEnumeration.range_eq_rootSet (hx : IsRootEnumeration f x) :
    Set.range x = f.rootSet L := by
  ext a
  rw [mem_rootSet', ← mem_aroots', aroots_def, isRootEnumeration_iff.mp hx]
  simp

/-- A numbering of the root set by `Fin f.natDegree` enumerates the whole mapped root multiset.
No separability or nonvanishing assumption is needed. If base change annihilates `f`, its root
set is empty, so such a numbering can only exist in degree zero. -/
theorem isRootEnumeration_numbering (e : Fin f.natDegree ≃ f.rootSet L) :
    IsRootEnumeration f (fun i ↦ (e i : L)) :=
  isRootEnumeration_of_injective (Subtype.val_injective.comp e.injective)
    (fun i ↦ (mem_aroots'.trans mem_rootSet'.symm).mpr (e i).property)
    (by simpa using natDegree_map_le)

/-- **Enumerations from the base ring.** If `R → L` is injective, the images in `L` of a family
`d : ι → R` enumerate the roots of a monic `f` with `f.natDegree ≤ Fintype.card ι` exactly when
`f = ∏ i, (X - C (d i))`. For instance, a real polynomial has a real enumeration of its complex
roots exactly when it is the product of the corresponding real linear factors. -/
theorem Monic.isRootEnumeration_algebraMap_comp_iff (hf : f.Monic)
    (hdeg : f.natDegree ≤ Fintype.card ι) (hinj : Function.Injective (algebraMap R L))
    {d : ι → R} : f.IsRootEnumeration (algebraMap R L ∘ d) ↔ f = ∏ i, (X - C (d i)) := by
  constructor
  · intro h
    refine map_injective _ hinj ?_
    simpa [hf.leadingCoeff, Polynomial.map_prod] using h.map_eq_C_mul_prod_X_sub_C hdeg
  · rintro rfl
    rw [isRootEnumeration_iff, Polynomial.map_prod, prod_eq_multiset_prod]
    simpa [Multiset.map_map, Function.comp_def] using
      roots_multiset_prod_X_sub_C (univ.val.map (algebraMap R L ∘ d))

end CommRing

section Field

variable {R E ι : Type*} [CommSemiring R] [Field E] [Algebra R E] [Fintype ι] {f : R[X]}
  {y : ι → E}

/-- **Root enumerations in an algebraically closed field.** Any polynomial `f` has a root
enumeration in any algebraically closed field `E`, indexed by any finite type with as many elements
as the degree of its image in `E`. -/
theorem exists_isRootEnumeration [IsAlgClosed E]
    (hdeg : (f.map (algebraMap R E)).natDegree = Fintype.card ι) :
    ∃ y : ι → E, IsRootEnumeration f y :=
  (exists_isRootEnumeration_iff_splits hdeg).2 (IsAlgClosed.splits _)

/-- **Root enumerations of a monic polynomial in an algebraically closed field.** A monic
polynomial `f` has a root enumeration in any algebraically closed field `E`, indexed by any finite
type with `f.natDegree` elements. -/
theorem Monic.exists_isRootEnumeration [IsAlgClosed E] (hf : f.Monic)
    (hdeg : f.natDegree = Fintype.card ι) : ∃ y : ι → E, IsRootEnumeration f y :=
  Polynomial.exists_isRootEnumeration (by rw [hf.natDegree_map, hdeg])

/-- In an algebraically closed field `E`, the chosen enumeration `f.rootEnumeration E ι` of the
roots of a monic polynomial `f` with `f.natDegree` equal to the size of `ι` is a root
enumeration. -/
theorem Monic.isRootEnumeration_rootEnumeration [IsAlgClosed E] (hf : f.Monic)
    (hdeg : f.natDegree = Fintype.card ι) : IsRootEnumeration f (f.rootEnumeration E ι) :=
  Polynomial.isRootEnumeration_rootEnumeration (hf.exists_isRootEnumeration hdeg)

/-- **An enumeration is injective exactly when the polynomial is separable.** If `y` enumerates
the roots in the field `E` of a polynomial `f` whose image in `E` is nonzero, and has at least as
many entries as the degree of that image, then `y` is injective if and only if the image of `f` in
`E` is separable. -/
theorem IsRootEnumeration.injective_iff_separable_map (hy : IsRootEnumeration f y)
    (hdeg : (f.map (algebraMap R E)).natDegree ≤ Fintype.card ι)
    (hf : f.map (algebraMap R E) ≠ 0) :
    Function.Injective y ↔ (f.map (algebraMap R E)).Separable :=
  hy.injective_iff_nodup_roots.trans (nodup_roots_iff_of_splits hf (hy.splits hdeg))

/-- **An enumeration is injective exactly when the polynomial is separable**, over a base field:
if `x` enumerates in any domain `L` the roots of a nonzero polynomial `g` over `K` and has at least
`g.natDegree` entries, then `x` is injective if and only if `g` is separable. -/
theorem IsRootEnumeration.injective_iff_separable {K L : Type*} [Field K] [CommRing L] [IsDomain L]
    [Algebra K L] {g : K[X]} {x : ι → L} (hx : IsRootEnumeration g x)
    (hdeg : g.natDegree ≤ Fintype.card ι) (hg : g ≠ 0) :
    Function.Injective x ↔ g.Separable := by
  have hj : Function.Injective (IsScalarTower.toAlgHom K L (FractionRing L)) :=
    IsFractionRing.injective L (FractionRing L)
  have hx' := hx.map (natDegree_map_le.trans hdeg) (IsScalarTower.toAlgHom K L (FractionRing L)) hj
  exact (hj.of_comp_iff x).symm.trans
    ((hx'.injective_iff_separable_map (natDegree_map_le.trans hdeg) (map_ne_zero hg)).trans
      (separable_map _))

/-- In an algebraically closed field `E`, the roots of a monic polynomial `f ∈ E[X]` with
`f.natDegree` equal to the size of `ι` are the entries of its chosen enumeration
`f.rootEnumeration E ι`, with multiplicity. -/
theorem Monic.roots_eq_map_rootEnumeration [IsAlgClosed E] {f : E[X]} (hf : f.Monic)
    (hdeg : f.natDegree = Fintype.card ι) : f.roots = univ.val.map (f.rootEnumeration E ι) := by
  simpa [isRootEnumeration_iff] using hf.isRootEnumeration_rootEnumeration (E := E) hdeg

/-- The chosen enumeration of the roots of a monic separable polynomial `g` over a field `K`, in an
algebraically closed field `E` and indexed by a finite type with `g.natDegree` elements, is
injective: the roots are distinct. -/
theorem Monic.injective_rootEnumeration {K : Type*} [Field K] [Algebra K E] [IsAlgClosed E]
    {g : K[X]} (hg : g.Monic) (hsep : g.Separable) (hdeg : g.natDegree = Fintype.card ι) :
    Function.Injective (g.rootEnumeration E ι) :=
  ((hg.isRootEnumeration_rootEnumeration hdeg).injective_iff_separable hdeg.le hg.ne_zero).2 hsep

end Field

end Polynomial
