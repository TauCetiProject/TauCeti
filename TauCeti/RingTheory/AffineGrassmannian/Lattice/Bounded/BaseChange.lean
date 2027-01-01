/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded
public import TauCeti.RingTheory.HahnSeries.Map

/-!
# Base change of bounded Laurent lattices

Coefficient extension carries a bounded lattice to a lattice with the same pole bound.
On its finite coefficient window this is ordinary extension of scalars over the coefficient
ring. In particular the bounded-lattice correspondence is natural for arbitrary coefficient
maps, including maps to nonreduced rings.

For each coefficient ring this file uses Mathlib's localization algebra structure of Laurent
series over power series. Between two coefficient rings it uses coefficientwise maps on both
power series and Laurent series.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

noncomputable section

open scoped LaurentSeries PowerSeries
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

variable {ι : Type*}

omit [Algebra R A] in
/-- Applying a coefficient map preserves every Laurent pole bound. -/
theorem map_mem_piLattice {φ : R →+* A} {a : ℤ} {v : ι → R⸨X⸩}
    (hv : v ∈ piLattice R ι a) :
    (fun i ↦ HahnSeries.mapRingHom φ (v i)) ∈ piLattice A ι a :=
  mem_piLattice_iff.mpr fun i ↦ mapRingHom_mem_lattice _ (mem_piLattice_iff.mp hv i)

/-- The scalar extension of a coordinate lattice is the coordinate lattice with the same
exponent over the new coefficient ring. -/
theorem span_image_piLattice [Finite ι] (a : ℤ) :
    Submodule.span A⟦X⟧
      ((fun v : ι → R⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom (algebraMap R A) (v i)) ''
        (piLattice R ι a : Set (ι → R⸨X⸩))) = piLattice A ι a := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact map_mem_piLattice hv
  · intro v hv
    choose p hp using fun i ↦ mem_lattice_iff_exists.mp (mem_piLattice_iff.mp hv i)
    have hsingle (i : ι) : Pi.single i (single a (1 : R)) ∈ piLattice R ι a :=
      mem_piLattice_iff.mpr <| ProjectiveLattice.mem_diagonal_X_iff.mp <|
        ProjectiveLattice.single_mem_diagonal_X (fun _ ↦ a) i
    have heq : v = ∑ i, p i •
        (fun j ↦ HahnSeries.mapRingHom (Γ := ℤ) (algebraMap R A)
          ((Pi.single i (single a (1 : R)) : ι → R⸨X⸩) j)) := by
      apply funext
      intro j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, apply_ite,
        map_zero, mapRingHom_single, map_one]
      simpa [Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap, mul_comm] using (hp j).symm
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hsingle i, rfl⟩)

variable (R A ι) in
/-- The coefficientwise map on a finite Laurent window. -/
noncomputable def piLatticeQuotientMap (a b : ℤ) :
    (piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) →ₛₗ[algebraMap R A]
      (piLattice A ι a ⧸ (piLattice A ι b).comap (piLattice A ι a).subtype) :=
  let c : (ι → Finset.Ico a b → R) →ₛₗ[algebraMap R A] (ι → Finset.Ico a b → A) :=
    { toFun := fun q i m ↦ algebraMap R A (q i m)
      map_add' := fun q q' ↦ by ext; simp
      map_smul' := fun r q ↦ by ext; simp }
  (piLatticeQuotientEquiv A ι a b).symm.toLinearMap.comp
    (c.comp (piLatticeQuotientEquiv R ι a b).toLinearMap)

/-- The map on a Laurent window applies the coefficient map to every coordinate. -/
@[simp]
theorem piLatticeQuotientEquiv_map (a b : ℤ)
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype)
    (i : ι) (m : Finset.Ico a b) :
    piLatticeQuotientEquiv A ι a b (piLatticeQuotientMap R A ι a b q) i m =
      algebraMap R A (piLatticeQuotientEquiv R ι a b q i m) := by
  simp [piLatticeQuotientMap]

/-- Coefficient extension of the class of a Laurent vector is the class of its extension. -/
@[simp]
theorem piLatticeQuotientMap_mk (a b : ℤ) (v : piLattice R ι a) :
    piLatticeQuotientMap R A ι a b (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk
        (⟨fun i ↦ HahnSeries.mapRingHom (algebraMap R A) (v.val i),
          map_mem_piLattice v.property⟩ : piLattice A ι a) := by
  apply (piLatticeQuotientEquiv A ι a b).injective
  ext i m
  simp

/-- The identity coefficient map induces the identity on every Laurent window. -/
@[simp]
theorem piLatticeQuotientMap_self (a b : ℤ)
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) :
    piLatticeQuotientMap R R ι a b q = q := by
  apply (piLatticeQuotientEquiv R ι a b).injective
  ext i m
  rw [piLatticeQuotientEquiv_map, Algebra.algebraMap_self_apply]

/-- Coefficient maps on Laurent windows commute with composition of coefficient extensions. -/
@[simp]
theorem piLatticeQuotientMap_comp {B : Type*} [CommRing B] [Algebra A B] [Algebra R B]
    [IsScalarTower R A B] (a b : ℤ)
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) :
    piLatticeQuotientMap A B ι a b (piLatticeQuotientMap R A ι a b q) =
      piLatticeQuotientMap R B ι a b q := by
  apply (piLatticeQuotientEquiv B ι a b).injective
  ext i m
  simp [← IsScalarTower.algebraMap_apply R A B]

/-- The map on coefficient windows intertwines the power-series actions. -/
@[simp]
theorem piLatticeQuotientMap_smul (a b : ℤ) (p : R⟦X⟧)
    (q : piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype) :
    piLatticeQuotientMap R A ι a b (p • q) =
      PowerSeries.map (algebraMap R A) p • piLatticeQuotientMap R A ι a b q := by
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, piLatticeQuotientMap_mk,
      piLatticeQuotientMap_mk, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    ext i
    simp [Algebra.smul_def, _root_.LaurentSeries.coe_algebraMap,
      HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries, map_mul]

/-- Extending a power-series submodule of a coefficient window over the coefficient ring
preserves stability under multiplication by `X`. -/
theorem X_smul_mem_span_image_piLatticeQuotientMap (a b : ℤ)
    (W : Submodule R⟦X⟧
      (piLattice R ι a ⧸ (piLattice R ι b).comap (piLattice R ι a).subtype))
    {w : piLattice A ι a ⧸ (piLattice A ι b).comap (piLattice A ι a).subtype}
    (hw : w ∈ Submodule.span A (piLatticeQuotientMap R A ι a b '' W)) :
    (PowerSeries.X : A⟦X⟧) • w ∈
      Submodule.span A (piLatticeQuotientMap R A ι a b '' W) := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨q, hq, rfl⟩ := hw
    have h := piLatticeQuotientMap_smul (A := A) a b (PowerSeries.X : R⟦X⟧) q
    rw [PowerSeries.map_X] at h
    rw [← h]
    exact Submodule.subset_span ⟨_, W.smul_mem _ hq, rfl⟩
  | zero => simp
  | add x y hx hy ihx ihy => simpa only [smul_add] using add_mem ihx ihy
  | smul r x hx ih =>
    simpa only [smul_comm (PowerSeries.X : A⟦X⟧) r] using SMulMemClass.smul_mem r ih

private theorem mk_mem_span_image_jetSubmodule {N : ℕ}
    {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)} (hΛ : Λ ≤ piLattice R ι (-N : ℤ))
    {v : ι → A⸨X⸩}
    (hv : v ∈ Submodule.span A⟦X⟧
      ((fun w : ι → R⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom (algebraMap R A) (w i)) '' Λ)) :
    ∀ hU : v ∈ piLattice A ι (-N : ℤ),
      (Submodule.Quotient.mk ⟨v, hU⟩ : boundedLatticeQuotient A ι N) ∈
        Submodule.span A
          (piLatticeQuotientMap R A ι (-N : ℤ) N '' jetSubmodule N Λ) := by
  have hupper : Submodule.span A⟦X⟧
      ((fun w : ι → R⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom (algebraMap R A) (w i)) '' Λ) ≤
        piLattice A ι (-N : ℤ) :=
    Submodule.span_le.mpr fun _ ⟨w, hw, heq⟩ ↦ heq ▸ map_mem_piLattice (hΛ hw)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w, hw, rfl⟩ := hv
    intro hU
    rw [← piLatticeQuotientMap_mk (-N : ℤ) N ⟨w, hΛ hw⟩]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [jetSubmodule_eq]
    exact Submodule.mem_map.mpr ⟨⟨w, hΛ hw⟩, hw, rfl⟩
  | zero =>
    intro hU
    have hz : (⟨0, hU⟩ : piLattice A ι (-N : ℤ)) = 0 := Subtype.ext (by simp)
    rw [hz, Submodule.Quotient.mk_zero]
    exact Submodule.zero_mem _
  | add x y hx hy ihx ihy =>
    intro hU
    have h := add_mem (ihx (hupper hx)) (ihy (hupper hy))
    rw [← Submodule.Quotient.mk_add] at h
    convert h using 1
  | smul p x hx ih =>
    intro hU
    have h := PowerSeries.smul_mem_of_forall_X_smul_mem
      (X_pow_smul_boundedLatticeQuotient_eq_zero N
        (Submodule.Quotient.mk ⟨x, hupper hx⟩))
      (fun _ hw ↦ X_smul_mem_span_image_piLatticeQuotientMap (-N : ℤ) N (jetSubmodule N Λ) hw)
      p (ih (hupper hx))
    rw [← Submodule.Quotient.mk_smul] at h
    convert h using 1

/-- Forming the finite-window image of a submodule commutes with coefficient extension.
Only the upper pole bound is required. -/
theorem jetSubmodule_span_image {N : ℕ}
    {Λ : Submodule R⟦X⟧ (ι → R⸨X⸩)} (hΛ : Λ ≤ piLattice R ι (-N : ℤ)) :
    (jetSubmodule N (Submodule.span A⟦X⟧
      ((fun w : ι → R⸨X⸩ ↦ fun i ↦ HahnSeries.mapRingHom (algebraMap R A) (w i)) ''
        Λ))).restrictScalars A =
        Submodule.span A
          (piLatticeQuotientMap R A ι (-N : ℤ) N '' jetSubmodule N Λ) := by
  apply le_antisymm
  · intro q hq
    rw [Submodule.restrictScalars_mem, jetSubmodule_eq] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    exact mk_mem_span_image_jetSubmodule hΛ hv v.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [jetSubmodule_eq] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    rw [Submodule.mkQ_apply, piLatticeQuotientMap_mk,
      Submodule.coe_restrictScalars, SetLike.mem_coe, jetSubmodule_eq]
    exact Submodule.mem_map.mpr
      ⟨⟨_, map_mem_piLattice v.property⟩, Submodule.subset_span ⟨v.val, hv, rfl⟩, rfl⟩

end TauCeti.LaurentSeries

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Power-series scalars extend by applying the map of coefficient rings. -/
local instance : Algebra R⟦X⟧ A⟦X⟧ :=
  (PowerSeries.map (algebraMap R A)).toAlgebra

/-- Laurent-series scalars extend coefficientwise. -/
local instance : Algebra R⸨X⸩ A⸨X⸩ := coefficientAlgebra ℤ R A

local instance : IsScalarTower R⟦X⟧ R⸨X⸩ A⸨X⸩ :=
  IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    intro p
    simpa only [HahnSeries.algebraMap_apply', RingHom.algebraMap_toAlgebra,
      algebraMap_coefficientAlgebra, RingHom.comp_apply, HahnSeries.mapRingHom_apply,
      Algebra.algebraMap_self_apply] using
      (HahnSeries.map_ofPowerSeries (Γ := ℤ) (algebraMap R A) p).symm)

local instance : IsLocalization
    (Algebra.algebraMapSubmonoid A⟦X⟧ (Submonoid.powers (PowerSeries.X : R⟦X⟧))) A⸨X⸩ := by
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers,
    RingHom.algebraMap_toAlgebra, PowerSeries.map_X] using
    (inferInstance : IsLocalization.Away (PowerSeries.X : A⟦X⟧) A⸨X⸩)

variable {ι : Type*} [Finite ι] {N : ℕ}

/-- Arbitrary extension of the coefficient ring preserves the pole-order bound of a lattice. -/
theorem IsBounded.baseChange
    {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩)} (hΛ : Λ.IsBounded N) :
    (Λ.baseChange A⟦X⟧ (Submonoid.powers (PowerSeries.X : R⟦X⟧))
      (.finitePow ι (.linearMap R⸨X⸩ A⸨X⸩))).IsBounded N := by
  rw [isBounded_iff_isBoundedBy] at hΛ ⊢
  simpa only [RingHom.algebraMap_toAlgebra, map_pow, PowerSeries.map_X] using
    hΛ.baseChange (B' := A⟦X⟧) _

/-- Extension of the coefficient ring carries `X ^ (-N) R⟦X⟧^ι` to `X ^ (-N) A⟦X⟧^ι`. -/
@[simp]
theorem baseChange_windowLattice :
    (windowLattice R ι N).baseChange A⟦X⟧ (Submonoid.powers (PowerSeries.X : R⟦X⟧))
      (.finitePow ι (.linearMap R⸨X⸩ A⸨X⸩)) = windowLattice A ι N := by
  rw [← toSubmodule_inj, toSubmodule_baseChange, ← coe_toSubmodule, toSubmodule_windowLattice,
    toSubmodule_windowLattice]
  exact span_image_piLattice _

/-- The bounded-lattice correspondence is natural under arbitrary base change of coefficients:
its submodule becomes the coefficient-ring span of its image in the new finite window. -/
theorem boundedEquiv_baseChange
    (Λ : {Λ : ProjectiveLattice R⟦X⟧ R⸨X⸩ (ι → R⸨X⸩) // Λ.IsBounded N}) :
    (boundedEquiv A ι N
      ⟨Λ.val.baseChange A⟦X⟧ (Submonoid.powers (PowerSeries.X : R⟦X⟧))
        (.finitePow ι (.linearMap R⸨X⸩ A⸨X⸩)), Λ.property.baseChange⟩).val =
      Submodule.span A (piLatticeQuotientMap R A ι (-N : ℤ) N '' (boundedEquiv R ι N Λ).val) := by
  rw [coe_boundedEquiv_apply, toSubmodule_baseChange, coe_boundedEquiv_apply]
  exact jetSubmodule_span_image (isBounded_iff.mp Λ.property).2

end TauCeti.ProjectiveLattice
