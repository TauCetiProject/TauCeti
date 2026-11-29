/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
import TauCeti.RingTheory.FormalGroup.Height.Basic
import TauCeti.RingTheory.FormalGroup.Hom.Defect

/-!
# Additive normalization of formal groups to finite order

`FormalGroup.le_order_nsmulSeries_iff_exists_strict_le_order_smul_sub` compares two commutative
laws when the target's `p`-series vanishes below degree `N`. By
`FormalGroup.order_homDefect_eq_order_smul_sub`, a defect of order at least `N` means that
the transported law agrees with the target in every degree below `N`. This makes the approximate
homomorphisms from `FormalGroup.exists_le_order_homDefect_of_le_order_nsmulSeries` usable as
strict changes of coordinate.

`FormalGroup.le_order_nsmulSeries_iff_exists_strict_le_order_smul_sub_𝔾ₐ` specializes the
criterion to the additive law in characteristic `p`.
A commutative formal group law of finite height `h` over a field of characteristic `p` therefore
admits a normalization below degree `p ^ h` by `FormalGroup.height_eq_natCast_iff`, as used in
Lubin–Tate's deformation theorem
(Theorem 3.1).

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups* (1966), p. 50,
  paragraph preceding Proposition 1.1.
-/

public section

open MvPowerSeries TauCeti

namespace FormalGroup

/-- If the `p`-series of the commutative target law `G` vanishes below degree `N`, then a
commutative law `F` agrees with `G` below degree `N` in some strict coordinate if and only if
the `p`-series of `F` vanishes below degree `N`, for a prime `p`. -/
theorem le_order_nsmulSeries_iff_exists_strict_le_order_smul_sub
    {R : Type*} [CommRing R] {F G : FormalGroup R} [F.IsComm] [G.IsComm]
    {p N : ℕ} (hp : p.Prime) (hG : (N : ℕ∞) ≤ (G.nsmulSeries p).order) :
    (N : ℕ∞) ≤ (F.nsmulSeries p).order ↔
      ∃ φ : (FormalCoordinate.linearCoeff (R := R)).ker,
        (N : ℕ∞) ≤ (((φ : FormalCoordinate R) • F).toPowerSeries - G.toPowerSeries).order := by
  constructor
  · intro hF
    obtain ⟨g, hg, hg₁, hord⟩ :=
      F.exists_le_order_homDefect_of_le_order_nsmulSeries hp hF hG
    let φ : FormalCoordinate R := ⟨g, hg, hg₁.symm ▸ isUnit_one⟩
    have hφ : φ ∈ (FormalCoordinate.linearCoeff (R := R)).ker :=
      MonoidHom.mem_ker.mpr (Units.ext (by rw [φ.val_linearCoeff]; exact hg₁))
    have horder : (N : ℕ∞) ≤ (F.homDefect G φ.toPowerSeries).order := hord
    exact ⟨⟨φ, hφ⟩, (F.order_homDefect_eq_order_smul_sub G φ) ▸ horder⟩
  · rintro ⟨φ, hφ⟩
    have hdiff := le_order_nsmulSeries_sub hφ p
    have h := (le_min hdiff hG).trans (PowerSeries.min_order_le_order_add _ _)
    rwa [sub_add_cancel, order_nsmulSeries_smul] at h

/-- A commutative formal group law has a strict coordinate in which it agrees with the additive
law below degree `N` if and only if its `p`-series vanishes below degree `N`, for a prime `p`
that vanishes in the coefficient ring. The finite-height case is the normalization in Lubin–Tate,
*Formal moduli for one-parameter formal Lie groups*, p. 50, preceding Proposition 1.1. -/
theorem le_order_nsmulSeries_iff_exists_strict_le_order_smul_sub_𝔾ₐ
    {R : Type*} [CommRing R] {F : FormalGroup R} [F.IsComm]
    {p N : ℕ} (hp : p.Prime) (hpR : (p : R) = 0) :
    (N : ℕ∞) ≤ (F.nsmulSeries p).order ↔
      ∃ φ : (FormalCoordinate.linearCoeff (R := R)).ker,
        (N : ℕ∞) ≤ (((φ : FormalCoordinate R) • F).toPowerSeries - 𝔾ₐ.toPowerSeries).order := by
  apply le_order_nsmulSeries_iff_exists_strict_le_order_smul_sub hp
  rw [nsmulSeries_𝔾ₐ_eq_zero hpR, PowerSeries.order_zero]
  exact le_top

end FormalGroup
