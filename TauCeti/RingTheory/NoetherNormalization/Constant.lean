/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.NoetherNormalization.AffineChart
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Maps to the affine line are constant on the cone of a field-valued tuple

Let `k` be an algebraically closed field, `F ⊇ k` a field and `g : ι → F` a nonzero tuple with
finitely many entries. Consider a family of maps `f_C : (ι → C) → C`, one for each `k`-algebra `C`,
defined on the tuples on the homogeneous cone of `g` (`TauCeti.LiesOnCone`) with a unit entry,
that is natural along `k`-algebra maps and invariant under scaling by units: algebraically, a map
from the points of the projective variety cut out by the homogeneous relations of `g` to the
affine line. Then `f` is constant: there is `c ∈ k` with `f_C w = c` for every such `w` over a
nonzero `k`-algebra `C` (`TauCeti.exists_eq_algebraMap_of_liesOnCone`).

The value `f_F g` lies in every valuation subring `V ⊇ k` of `F`: dividing `g` by its entry of
largest valuation gives a tuple over `V` on the cone of `g`. So `f_F g` is integral over `k`, hence
equal to some `c ∈ k` (`TauCeti.exists_algebraMap_eq_of_forall_valuationSubring`). Every `w` is a
specialization of the universal coordinates of the affine chart `TauCeti.ConeAffineChart`, which
embeds into `F` by specialization to `g`; so `f_C w = c`.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/Cohomology/PointClass/NoetherNormalization.lean` (declarations
  `New.Variety.IsCoordsWithUnit.exists_app_eq_algebraMap_of_isHomogeneousSolution` and
  `New.Variety.isIntegralElem_of_valuationSubring`), restated for tuples on a cone in place of
  points of a scheme with coordinates in a line bundle.
-/

public section

open MvPolynomial

namespace TauCeti

universe u

/-- An element of a field `F` that lies in every valuation subring containing the image of an
algebraically closed field `k` lies in that image. -/
theorem exists_algebraMap_eq_of_forall_valuationSubring {k F : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] {x : F}
    (h : ∀ V : ValuationSubring F, (∀ a : k, algebraMap k F a ∈ V) → x ∈ V) :
    ∃ c : k, algebraMap k F c = x := by
  -- The integral closure of `k` in `F` is the intersection of the valuation subrings containing
  -- it, so `x` is integral over `k`; its minimal polynomial is irreducible, hence linear.
  have hx : x ∈ (integralClosure k F).toSubring :=
    (integralClosure k F).toSubring.eq_iInf_of_isIntegrallyClosedIn.ge <| by
      simpa using fun V hV ↦ h V fun a ↦ hV isIntegral_algebraMap
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))

variable {k ι F : Type u} [Field k] [IsAlgClosed k] [Finite ι] [Field F] [Algebra k F]

/-- **Maps to the affine line are constant on a cone.** Let `g : ι → F` be a nonzero tuple over a
field `F ⊇ k`, with `k` algebraically closed, and let `f_C : (ι → C) → C` be maps for the
`k`-algebras `C` that are natural along `k`-algebra maps and invariant under scaling by units on
the tuples on the cone of `g` with a unit entry. Then `f_C w = c` for one `c ∈ k` and every such
tuple `w` over a nonzero `k`-algebra `C`. -/
theorem exists_eq_algebraMap_of_liesOnCone {g : ι → F} (hg : g ≠ 0)
    (f : ∀ (C : Type u) [CommRing C] [Algebra k C], (ι → C) → C)
    (hf : ∀ {C D : Type u} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
      (φ : C →ₐ[k] D) (w : ι → C), LiesOnCone k g w → (∃ i, IsUnit (w i)) →
        f D (φ ∘ w) = φ (f C w))
    (hsmul : ∀ {C : Type u} [CommRing C] [Algebra k C] (u : C) (w : ι → C), IsUnit u →
      LiesOnCone k g w → (∃ i, IsUnit (w i)) → f C (u • w) = f C w) :
    ∃ c : k, ∀ {C : Type u} [CommRing C] [Algebra k C] [Nontrivial C] (w : ι → C),
      LiesOnCone k g w → (∃ i, IsUnit (w i)) → f C w = algebraMap k C c := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
  have hg₀ : ∃ i, IsUnit (g i) := ⟨i₀, Ne.isUnit hi₀⟩
  -- The value at `g` lies in every valuation subring `V ⊇ k`: dividing by the entry of largest
  -- valuation gives a tuple `w` over `V` on the cone of `g`.
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k F c = f F g := by
    refine exists_algebraMap_eq_of_forall_valuationSubring fun V hV ↦ ?_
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
      convert isUnit_one
      exact Subtype.ext (inv_mul_cancel₀ hgi)
    rw [← hsmul _ g (inv_ne_zero hgi).isUnit (liesOnCone_refl g) hg₀, ← hw,
      hf S.val w hwc ⟨i, hwi⟩]
    exact (f S w).prop
  refine ⟨c, fun {C} _ _ _ w hw ⟨j, hj⟩ ↦ ?_⟩
  -- The entry `g j` is a unit, since `X j` vanishing at `g` would vanish at `w`.
  have hgj : IsUnit (g j) := by
    refine isUnit_iff_ne_zero.mpr fun h ↦ hj.ne_zero ?_
    simpa using liesOnCone_iff.mp hw (X j) 1 (isHomogeneous_X k j) (by simp [h])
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
