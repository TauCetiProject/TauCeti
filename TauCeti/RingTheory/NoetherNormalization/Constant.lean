/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.NoetherNormalization.AffineChart
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Maps to the affine line are constant on the cone of a field-valued tuple

Let `k` be an algebraically closed field, `F ⊇ k` a field and `g : ι → F` a tuple with finitely
many entries. Consider a family of maps `f_C : (ι → C) → C`, one for each `k`-algebra `C`,
defined on the tuples on the homogeneous cone of `g` (`TauCeti.LiesOnCone`) with a unit entry,
that is natural along `k`-algebra maps and invariant under scaling by units: algebraically, a map
from the points with a unit coordinate of the projective variety cut out by the homogeneous
relations of `g` to the affine line. Then `f` is constant: there is `c ∈ k` with `f_C w = c` for
every such `w` (`TauCeti.exists_eq_algebraMap_of_liesOnCone`).

The value `f_F g` lies in every valuation subring `V ⊇ k` of `F`: dividing `g` by its entry of
largest valuation gives a tuple over `V` on the cone of `g`. So `f_F g` is integral over `k`
(`TauCeti.isIntegral_of_liesOnCone`, via `ValuationSubring.isIntegral_iff_forall_algebraMap_mem`),
hence equal to some `c ∈ k`. Every `w` is a specialization of the universal coordinates of the
affine chart `TauCeti.ConeAffineChart`, which embeds into `F` by specialization to `g`; so
`f_C w = c`.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean` (declarations
  `New.Variety.IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution` and
  `New.Variety.isIntegralElem_of_valuationSubring`, the latter as
  `ValuationSubring.isIntegral_iff_forall_algebraMap_mem`), restated for tuples on a cone in place
  of points of a scheme with coordinates in a line bundle.
-/

public section

open MvPolynomial

namespace TauCeti

universe u

variable {k ι F : Type u} [Field k] [Finite ι] [Field F] [Algebra k F]

/-- For a family `f` as in `TauCeti.exists_eq_algebraMap_of_liesOnCone` and a tuple `g` with a
nonzero entry, `f_F g` is integral over `k`: it lies in every valuation subring `V ⊇ k`, since
dividing `g` by its entry of largest valuation gives a tuple over `V` on the cone of `g`. -/
theorem isIntegral_of_liesOnCone {g : ι → F} {i₀ : ι} (hi₀ : g i₀ ≠ 0)
    (f : ∀ (C : Type u) [CommRing C] [Algebra k C], (ι → C) → C)
    (hf : ∀ {C D : Type u} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (φ : C →ₐ[k] D) (w : ι → C), LiesOnCone k g w → (∃ i, IsUnit (w i)) →
        f D (φ ∘ w) = φ (f C w))
    (hsmul : ∀ {C : Type u} [CommRing C] [Algebra k C] (a : C) (w : ι → C), IsUnit a →
      LiesOnCone k g w → (∃ i, IsUnit (w i)) → f C (a • w) = f C w) :
    IsIntegral k (f F g) := by
  have hg₀ : ∃ i, IsUnit (g i) := ⟨i₀, Ne.isUnit hi₀⟩
  refine ValuationSubring.isIntegral_iff_forall_algebraMap_mem.mpr fun V hV ↦ ?_
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (V.valuation ∘ g)
  have hgi : g i ≠ 0 := fun h ↦ hi₀ <| by simpa [h] using hi i₀
  let S : Subalgebra k F := ⟨V.toSubsemiring, hV⟩
  have hmem (l : ι) : (g i)⁻¹ * g l ∈ S := by
    obtain ⟨a, ha⟩ := (V.valuation_le_iff _ _).mp (hi l)
    rw [← ha, mul_comm (a : F), ← mul_assoc, inv_mul_cancel₀ hgi, one_mul]
    exact a.prop
  let w : ι → S := fun l ↦ ⟨(g i)⁻¹ * g l, hmem l⟩
  have hw : S.val ∘ w = (g i)⁻¹ • g := rfl
  have hwc : LiesOnCone k g w := by
    refine LiesOnCone.of_ker (φ := S.val) ?_ (AlgHom.id k S) fun r hr ↦ Subtype.ext hr
    rw [hw, liesOnCone_smul_right_iff (inv_ne_zero hgi).isUnit]
    exact liesOnCone_refl g
  have hwi : IsUnit (w i) := by
    rw [show w i = 1 from Subtype.ext (inv_mul_cancel₀ hgi)]
    exact isUnit_one
  rw [← hsmul _ g (inv_ne_zero hgi).isUnit (liesOnCone_refl g) hg₀, ← hw,
    hf S.val w hwc ⟨i, hwi⟩]
  exact (f S w).prop

/-- **Maps to the affine line are constant on a cone.** Let `g : ι → F` be a tuple over a field
`F ⊇ k`, with `k` algebraically closed, and let `f_C : (ι → C) → C` be maps for the
`k`-algebras `C` that are natural along `k`-algebra maps and invariant under scaling by units on
the tuples on the cone of `g` with a unit entry. Then `f_C w = c` for one `c ∈ k` and every such
tuple `w`. -/
theorem exists_eq_algebraMap_of_liesOnCone [IsAlgClosed k] {g : ι → F}
    (f : ∀ (C : Type u) [CommRing C] [Algebra k C], (ι → C) → C)
    (hf : ∀ {C D : Type u} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (φ : C →ₐ[k] D) (w : ι → C), LiesOnCone k g w → (∃ i, IsUnit (w i)) →
        f D (φ ∘ w) = φ (f C w))
    (hsmul : ∀ {C : Type u} [CommRing C] [Algebra k C] (a : C) (w : ι → C), IsUnit a →
      LiesOnCone k g w → (∃ i, IsUnit (w i)) → f C (a • w) = f C w) :
    ∃ c : k, ∀ {C : Type u} [CommRing C] [Algebra k C] (w : ι → C),
      LiesOnCone k g w → (∃ i, IsUnit (w i)) → f C w = algebraMap k C c := by
  -- Over a nontrivial `C`, an entry `g j` is a unit if `w j` is, as `X j` vanishing at `g` would
  -- vanish at `w`; so if `g = 0` there is nothing to prove.
  have hunit {C : Type u} [CommRing C] [Algebra k C] [Nontrivial C] {w : ι → C}
      (hw : LiesOnCone k g w) {j : ι} (hj : IsUnit (w j)) : IsUnit (g j) := by
    refine isUnit_iff_ne_zero.mpr fun h ↦ hj.ne_zero ?_
    simpa using liesOnCone_iff.mp hw (X j) 1 (isHomogeneous_X k j) (by simp [h])
  rcases eq_or_ne g 0 with rfl | hg
  · refine ⟨0, fun {C} _ _ w hw ⟨j, hj⟩ ↦ ?_⟩
    cases subsingleton_or_nontrivial C
    · exact Subsingleton.elim _ _
    · exact ((hunit hw hj).ne_zero rfl).elim
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
  have hg₀ : ∃ i, IsUnit (g i) := ⟨i₀, Ne.isUnit hi₀⟩
  -- As `k` is algebraically closed, `f_F g`, integral over `k`, has linear minimal polynomial.
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k F c = f F g :=
    minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k
      (minpoly.irreducible (isIntegral_of_liesOnCone hi₀ f hf hsmul)))
  refine ⟨c, fun {C} _ _ w hw ⟨j, hj⟩ ↦ ?_⟩
  cases subsingleton_or_nontrivial C
  · exact Subsingleton.elim _ _
  have hgj : IsUnit (g j) := hunit hw hj
  -- On the universal coordinates `e` of the chart, the value is `c`, as the specialization to
  -- `g` is injective; `w` is a multiple of a specialization of `e`.
  let e := ConeAffineChart.coord (k := k) g hgj
  have he : LiesOnCone k g e := ConeAffineChart.liesOnCone_coord g hgj
  have hej : IsUnit (e j) := by simp [e]
  have hR : f _ e = algebraMap k _ c := by
    refine ConeAffineChart.specialize_self_injective hgj ?_
    have hs : ConeAffineChart.specialize hgj (liesOnCone_refl g) hgj ∘ e =
        (↑hgj.unit⁻¹ : F) • g := funext fun l ↦ by simp [e]
    rw [← hf _ e he ⟨j, hej⟩, AlgHom.commutes, hs,
      hsmul _ g (Units.isUnit _) (liesOnCone_refl g) hg₀, hc]
  have hsj : IsUnit ((ConeAffineChart.specialize hgj hw hj ∘ e) j) := by simp [e]
  rw [← ConeAffineChart.smul_specialize_coord hgj hw hj,
    hsmul _ _ hj (he.map _) ⟨j, hsj⟩, hf _ e he ⟨j, hej⟩, hR, AlgHom.commutes]

end TauCeti
