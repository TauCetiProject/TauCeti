/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Bounded
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Cartan

/-!
# Bounded lattices in rank one over a field

Over a field the lattices in a one-dimensional Laurent-series space are exactly the coordinate
lattices of integral exponents. The pole-order bound `N` restricts the exponent to `[-N,N]`.
The equivalence here uses the existing diagonal lattices and Cartan decomposition. For a
diagonal lattice in any finite rank, the bound is the coordinatewise absolute-value bound,
over every nonzero commutative coefficient ring. Since every lattice is bounded, every lattice in
`F⸨X⸩` is `X^a F⟦X⟧` for exactly one integer `a`.

Laurent series carry Mathlib's localization algebra structure over power series.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, §1.1.
-/

public section

open scoped LaurentSeries PowerSeries

namespace TauCeti.ProjectiveLattice

open TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] [Nontrivial R]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-- The pole-order bound for a diagonal lattice is the absolute-value bound on each exponent. -/
theorem isBounded_diagonal_iff (a : ι → ℤ) :
    (diagonal a (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧))).IsBounded N ↔
      ∀ i, |a i| ≤ (N : ℤ) := by
  have hX : ¬IsUnit (PowerSeries.X : R⟦X⟧) := by
    intro h
    have hunit : IsUnit (0 : R) := by
      simpa only [PowerSeries.constantCoeff_X] using h.map PowerSeries.constantCoeff
    exact not_isUnit_zero hunit
  have h := map_smul_diagonal_mem_Icc_iff hX
    (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : R⟦X⟧) (S := R⸨X⸩))
    (1 : GL ι R⟦X⟧) a (N : ℤ)
  rw [isBounded_iff]
  simpa only [map_one, one_smul, Set.mem_Icc, ← toSubmodule_le_toSubmodule,
    toSubmodule_diagonal, isBounded_iff, piLattice] using h

variable (F : Type*) [Field F] (N : ℕ)

/-- The bounded rank-one lattices over a field are parametrized by the integers `a` with
`|a| ≤ N`. The inverse sends `a` to the existing diagonal lattice of exponent `a`. -/
noncomputable def boundedRankOneEquiv :
    {Λ : ProjectiveLattice F⟦X⟧ F⸨X⸩ (Fin 1 → F⸨X⸩) // Λ.IsBounded N} ≃
      {a : ℤ // |a| ≤ (N : ℤ)} := by
  let hX := IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : F⟦X⟧) (S := F⸨X⸩)
  refine (Equiv.ofBijective (fun a : {a : ℤ // |a| ≤ (N : ℤ)} ↦
    (⟨diagonal (fun _ : Fin 1 ↦ a.val) hX,
      isBounded_diagonal_iff _ |>.mpr (fun _ ↦ a.property)⟩ :
        {Λ : ProjectiveLattice F⟦X⟧ F⸨X⸩ (Fin 1 → F⸨X⸩) // Λ.IsBounded N}))
    ⟨?_, ?_⟩).symm
  · intro a b h
    apply Subtype.ext
    have he := (diagonal_inj PowerSeries.irreducible_X.not_isUnit hX).mp (congrArg Subtype.val h)
    exact congrFun he 0
  · intro Λ
    obtain ⟨a, _, g, hg⟩ := exists_monotone_map_smul_diagonal_eq
      PowerSeries.irreducible_X hX Λ.val
    have ha : a = fun _ : Fin 1 ↦ a 0 := funext fun i ↦ congrArg a (Subsingleton.elim i 0)
    rw [ha, map_smul_diagonal_const] at hg
    have hb : |a 0| ≤ (N : ℤ) :=
      (isBounded_diagonal_iff (fun _ : Fin 1 ↦ a 0)).mp (hg ▸ Λ.property) 0
    exact ⟨⟨a 0, hb⟩, Subtype.ext hg⟩

/-- The exponent parametrization recovers the diagonal lattice `X^a F⟦X⟧`. -/
@[simp]
theorem boundedRankOneEquiv_symm_apply (a : {a : ℤ // |a| ≤ (N : ℤ)}) :
    ((boundedRankOneEquiv F N).symm a).val =
      diagonal (fun _ : Fin 1 ↦ a.val)
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : F⟦X⟧)) :=
  (rfl)

/-- Over a field `F`, every lattice in the one-dimensional space `F⸨X⸩` is `X^a F⟦X⟧` for exactly
one integer `a`. -/
theorem existsUnique_diagonal_eq_powerSeries (Λ : ProjectiveLattice F⟦X⟧ F⸨X⸩ (Fin 1 → F⸨X⸩)) :
    ∃! a : ℤ, diagonal (fun _ : Fin 1 ↦ a)
      (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : F⟦X⟧) (S := F⸨X⸩)) = Λ := by
  obtain ⟨N, hN⟩ := Λ.exists_isBounded
  obtain ⟨a, ha⟩ := (boundedRankOneEquiv F N).symm.surjective ⟨Λ, hN⟩
  have hΛ := congr(Subtype.val $ha)
  rw [boundedRankOneEquiv_symm_apply] at hΛ
  refine ⟨a.val, hΛ, fun b hb ↦ congrFun ((diagonal_inj PowerSeries.irreducible_X.not_isUnit
    (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : F⟦X⟧))).mp (hb.trans hΛ.symm)) 0⟩

end TauCeti.ProjectiveLattice
