/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Sets.Clopens
public import TauCeti.Topology.Spectral.WLocal.Basic
import TauCeti.RingTheory.Idempotents.Comparable
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.Tactic.Ring

/-!
# Idempotents and clopen subsets of prime spectra

Idempotents of a commutative ring correspond to clopen subsets of its prime spectrum
(`PrimeSpectrum.isIdempotentElemEquivClopens`), and a ring homomorphism `f : R →+* S` sends the
clopen set `D(e)` of an idempotent `e` to its preimage `D(f e)` under `Spec S → Spec R`: the
idempotent of the preimage of a clopen set is the image of its idempotent
(`PrimeSpectrum.isIdempotentElemEquivClopens_symm_preimage`, and
`PrimeSpectrum.isIdempotentElemEquivClopens_symm_comap` for `TopologicalSpace.Clopens.comap`).
Consequently, topological properties of the spectral map control how `f` acts on idempotents:

* if `Spec S → Spec R` is surjective, then `f` is injective on idempotents;
* if `Spec S → Spec R` is a homeomorphism, then `f` is a bijection between the idempotents of
  `R` and those of `S`;
* every clopen subset of `Spec S` is the preimage under `Spec f` of a clopen subset of `Spec R`
  if and only if `f` maps the idempotents of `R` onto those of `S`
  (`PrimeSpectrum.exists_isClopen_preimage_comap_iff`).

The zero locus of a finitely generated idempotent ideal is open and closed
(`PrimeSpectrum.isClopen_zeroLocus_of_isIdempotentElem`).

The second statement in the list is the mechanism by which universal homeomorphisms preserve
idempotent lifting, and hence henselian pairs.

If any two elements of the ring become comparable for divisibility after partitioning by an
idempotent, every open cover of the prime spectrum splits into clopen pieces
(`PrimeSpectrum.openCoversSplit_of_idempotent_comparability`).

## References

* [Stacks Project, Lemma 10.21.3](https://stacks.math.columbia.edu/tag/00EE), idempotents and
  clopen subsets of the spectrum.
-/

public section

namespace PrimeSpectrum

open TopologicalSpace

/-- The prime spectrum has split open covers if any two elements of the ring become comparable
for divisibility after partitioning by an idempotent. -/
theorem openCoversSplit_of_idempotent_comparability {R : Type*} [CommRing R]
    (hcomp : ∀ a b : R, ∃ e : R, IsIdempotentElem e ∧ a ∣ e * b ∧ b ∣ (1 - e) * a) :
    TauCeti.OpenCoversSplit (PrimeSpectrum R) := by
  apply (TauCeti.openCoversSplit_iff _).mpr
  intro x
  obtain ⟨y, hy, hyclosed⟩ :=
    isClosed_connectedComponent.exists_closed_singleton ⟨x, mem_connectedComponent⟩
  refine ⟨y, ⟨hy, hyclosed⟩, ?_⟩
  rintro z ⟨hz, hzclosed⟩
  by_contra hzy
  have hzmax := (isClosed_singleton_iff_isMaximal z).mp hzclosed
  have hnot : ¬ z.asIdeal ≤ y.asIdeal := fun hle ↦
    hzy (PrimeSpectrum.ext (hzmax.eq_of_le y.isPrime.ne_top hle))
  obtain ⟨g, hgz, hgm⟩ := not_le_iff_exists_mem_notMem.mp hnot
  obtain ⟨e, he', he, hge⟩ := TauCeti.exists_dvd_idempotent_of_notMem hcomp
    ((isClosed_singleton_iff_isMaximal y).mp hyclosed) hgm
  have hclopen : IsClopen (basicOpen e : Set (PrimeSpectrum R)) := isClopen_iff.mpr ⟨e, he, rfl⟩
  have hye : y ∈ basicOpen e := (mem_basicOpen e y).mpr he'
  have hze : z ∈ basicOpen e := hclopen.connectedComponent_subset hye
    (by rwa [← connectedComponent_eq hy])
  exact (mem_basicOpen e z).mp hze (z.asIdeal.mem_of_dvd hge hgz)

/-- The zero locus of a finitely generated idempotent ideal is open and closed. -/
theorem isClopen_zeroLocus_of_isIdempotentElem {R : Type*} [CommRing R] {I : Ideal R} (hfg : I.FG)
    (hI : IsIdempotentElem I) : IsClopen (zeroLocus (I : Set R)) := by
  obtain ⟨e, he, rfl⟩ := (Ideal.isIdempotentElem_iff_of_fg I hfg).mp hI
  exact isClopen_iff_zeroLocus.mpr ⟨e, he, zeroLocus_span {e}⟩

/-- **Idempotents of preimages.** For a ring homomorphism `f : R →+* S` and a clopen subset `U` of
`Spec R` with idempotent `e_U`, the idempotent of the clopen preimage of `U` under
`Spec f : Spec S → Spec R` is `f e_U`. -/
theorem isIdempotentElemEquivClopens_symm_preimage {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : Clopens (PrimeSpectrum R)) :
    isIdempotentElemEquivClopens.symm
        ⟨comap f ⁻¹' U, U.isClopen.preimage (continuous_comap f)⟩ =
      ⟨f (isIdempotentElemEquivClopens.symm U).val,
        (isIdempotentElemEquivClopens.symm U).prop.map f⟩ := by
  rw [OrderIso.symm_apply_eq]
  -- Both sets are the preimage of the basic open set of `e_U`, which is `U`.
  ext x
  rw [coe_isIdempotentElemEquivClopens_apply, ← comap_basicOpen,
    basicOpen_isIdempotentElemEquivClopens_symm]
  simp

/-- The idempotent of the pullback `Clopens.comap (Spec f) U` of a clopen set `U` is `f e_U`. This
is `PrimeSpectrum.isIdempotentElemEquivClopens_symm_preimage` for the bundled preimage. -/
theorem isIdempotentElemEquivClopens_symm_comap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : Clopens (PrimeSpectrum R)) :
    (isIdempotentElemEquivClopens.symm (Clopens.comap ⟨comap f, continuous_comap f⟩ U)).val =
      f (isIdempotentElemEquivClopens.symm U).val := by
  rw [show Clopens.comap ⟨comap f, continuous_comap f⟩ U =
      ⟨comap f ⁻¹' U, U.isClopen.preimage (continuous_comap f)⟩
    from Clopens.ext (Clopens.coe_comap _ _)]
  exact congrArg Subtype.val (isIdempotentElemEquivClopens_symm_preimage f U)

/-- Every clopen subset of `PrimeSpectrum S` is the preimage under `PrimeSpectrum.comap f` of a
clopen subset of `PrimeSpectrum R` if and only if `f` maps the idempotents of `R` onto the
idempotents of `S`. -/
theorem exists_isClopen_preimage_comap_iff {R S : Type*} [CommRing R] [CommSemiring S]
    (f : R →+* S) :
    (∀ U : Set (PrimeSpectrum S), IsClopen U →
        ∃ V : Set (PrimeSpectrum R), IsClopen V ∧ comap f ⁻¹' V = U) ↔
      Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  refine ⟨fun h y hy ↦ ?_, fun hf U hU ↦ ?_⟩
  · have hneg : (1 : S) + f (-1) = 0 := by
      rw [← map_one f, ← map_add, add_neg_cancel, map_zero]
    have hy_clopen : IsClopen (basicOpen y : Set (PrimeSpectrum S)) :=
      isClopen_basicOpen_of_mul_add y (1 + f (-1) * y)
        (calc y * (1 + f (-1) * y) = y + f (-1) * (y * y) := by ring
          _ = (1 + f (-1)) * y := by rw [hy.eq]; ring
          _ = 0 := by rw [hneg, zero_mul])
        (calc y + (1 + f (-1) * y) = 1 + (1 + f (-1)) * y := by ring
          _ = 1 := by rw [hneg, zero_mul, add_zero])
    obtain ⟨V, hV, hVU⟩ := h (basicOpen y) hy_clopen
    obtain ⟨e, he, rfl⟩ := isClopen_iff.mp hV
    refine ⟨e, he, basicOpen_injOn_isIdempotentElem (he.map f) hy (Opens.ext ?_)⟩
    rw [← comap_basicOpen f e, Opens.coe_comap]
    exact hVU
  · obtain ⟨y, z, hyz, hyz1, rfl⟩ := isClopen_iff_mul_add.mp hU
    have hy := (IsIdempotentElem.of_mul_add hyz hyz1).1
    obtain ⟨e, he, hfe⟩ := hf hy
    refine ⟨basicOpen e, isClopen_iff.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [← hfe, ← comap_basicOpen f e, Opens.coe_comap]
    rfl

section Preconnected

variable {A : Type*} [CommRing A] [PreconnectedSpace (PrimeSpectrum A)]

/-- An idempotent of a ring with preconnected prime spectrum is zero or one. -/
theorem eq_zero_or_one_of_isIdempotentElem (e : A) (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  let E := isIdempotentElemEquivClopens (R := A)
  have hc := (E ⟨e, he⟩).isClopen
  rcases _root_.isClopen_iff.mp hc with h | h
  · left
    have hz : E ⟨e, he⟩ = E ⟨0, zero_mul 0⟩ := by
      apply SetLike.coe_injective
      rw [h, coe_isIdempotentElemEquivClopens_apply, basicOpen_zero, TopologicalSpace.Opens.coe_bot]
    exact congrArg Subtype.val (E.injective hz)
  · right
    have ho : E ⟨e, he⟩ = E ⟨1, one_mul 1⟩ := by
      apply SetLike.coe_injective
      rw [h, coe_isIdempotentElemEquivClopens_apply, basicOpen_one, TopologicalSpace.Opens.coe_top]
    exact congrArg Subtype.val (E.injective ho)

end Preconnected

end PrimeSpectrum

namespace RingHom

open PrimeSpectrum

variable {R S : Type*}

/-- If `Spec S → Spec R` is surjective, then two idempotents of `R` with the same image in `S`
are equal. -/
theorem injOn_isIdempotentElem_of_comap_surjective [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (hf : Function.Surjective (comap f)) :
    Set.InjOn f {e | IsIdempotentElem e} := by
  intro e he e' he' hee'
  refine basicOpen_injOn_isIdempotentElem he he' (TopologicalSpace.Opens.ext (Set.ext fun p ↦ ?_))
  obtain ⟨q, rfl⟩ := hf p
  simp only [SetLike.mem_coe, mem_basicOpen, comap_asIdeal, Ideal.mem_comap, hee']

variable [CommRing R] [CommRing S] (f : R →+* S)

/-- If `Spec S → Spec R` is a homeomorphism, then every idempotent of `S` is the image of an
idempotent of `R`. -/
theorem surjOn_isIdempotentElem_of_isHomeomorph_comap (hf : IsHomeomorph (comap f)) :
    Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  intro t (ht : IsIdempotentElem t)
  -- The image of the clopen set `D(t)` is clopen, so it is `D(e)` for an idempotent `e`.
  have hU : IsClopen (comap f '' basicOpen t) :=
    ⟨hf.isClosedMap _ (PrimeSpectrum.isClopen_iff.mpr ⟨t, ht, rfl⟩).isClosed,
      hf.isOpenMap _ (basicOpen t).isOpen⟩
  obtain ⟨e, he, hUe⟩ := PrimeSpectrum.isClopen_iff.mp hU
  refine ⟨e, he, basicOpen_injOn_isIdempotentElem (he.map f) ht
    (TopologicalSpace.Opens.ext (Set.ext fun q ↦ ?_))⟩
  have hq : q ∈ basicOpen (f e) ↔ comap f q ∈ basicOpen e := by
    simp only [mem_basicOpen, comap_asIdeal, Ideal.mem_comap]
  exact hq.trans ((Set.ext_iff.mp hUe _).symm.trans hf.injective.mem_set_image)

/-- If `Spec S → Spec R` is a homeomorphism, then `f` restricts to a bijection between the
idempotents of `R` and those of `S`. -/
theorem bijOn_isIdempotentElem_of_isHomeomorph_comap (hf : IsHomeomorph (comap f)) :
    Set.BijOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} :=
  ⟨fun _ he ↦ he.map f, f.injOn_isIdempotentElem_of_comap_surjective
    hf.surjective, f.surjOn_isIdempotentElem_of_isHomeomorph_comap hf⟩

end RingHom
