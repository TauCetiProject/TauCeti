/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Acceptable

/-!
# The Newton order on the twisted conjugacy classes of `GL_n`

Let `σ` be an endomorphism of a field `L` and let `π ∈ L`. For `σ`-conjugacy classes `b` and `c` in
`GL_n(L)` this file defines the relation `b ≤ c` of the *Newton order*: the Newton slopes of `b` are
majorized by those of `c`. Majorization includes the equality of the sums of the slopes, that is,
of the Kottwitz invariants, so classes with different Kottwitz invariants are not comparable.

If `σ` preserves a valuation `v` with `v π ≠ 1`, the slopes of a class are unique up to order and
the relation is transitive. If moreover `σ` fixes `π` and has elements of every minimal period, the
relation is antisymmetric. It is reflexive on the classes which have Newton slopes; by the
theorem of Dieudonné and Manin these are all the classes for the Frobenius of the completed maximal
unramified extension of a nonarchimedean local field.

## Main definitions

* `MonoidHom.TwistedConjClasses.NewtonLE π b c`: the Newton slopes of `b` are majorized by those of
  `c`.

## Main results

* `MonoidHom.TwistedConjClasses.HasNewtonSlopes.newtonLE_iff`: the relation can be read off from any
  tuples of Newton slopes of the two classes.
* `MonoidHom.TwistedConjClasses.newtonLE_both_iff_exists_hasNewtonSlopes`: `b ≤ c` and `c ≤ b` if
  and only if `b` and `c` have a common tuple of Newton slopes.
* `MonoidHom.TwistedConjClasses.NewtonLE.trans` and
  `MonoidHom.TwistedConjClasses.NewtonLE.antisymm`.
* `MonoidHom.TwistedConjClasses.NewtonLE.kottwitzInvariant_eq`: comparable classes have the same
  Kottwitz invariant.
* `TauCeti.GeneralLinear.mem_acceptableClasses_iff_newtonLE`: the acceptable classes for `μ` are
  those below the class of the diagonal matrix with entries `π ^ μ i`. The forward direction
  `TauCeti.GeneralLinear.newtonLE_mk_diagonal_zpow_of_mem_acceptableClasses` needs no valuation.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, §2.
* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §2.
-/

public section

open Function Matrix TauCeti
open scoped WithZero

namespace MonoidHom.TwistedConjClasses

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] {σ : L →+* L} {π : L}
  {b c d : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses} {s t : ι → ℚ}

/-- **The Newton order** on the `σ`-conjugacy classes in `GL_n(L)`: the classes `b` and `c` have
Newton slopes with respect to `π`, and those of `b` are majorized by those of `c`. -/
def NewtonLE (π : L) (b c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses) : Prop :=
  ∃ s t : ι → ℚ, b.HasNewtonSlopes π s ∧ c.HasNewtonSlopes π t ∧ Majorizes s t

/-- Unfolding `MonoidHom.TwistedConjClasses.NewtonLE`. -/
theorem newtonLE_iff : b.NewtonLE π c ↔
    ∃ s t : ι → ℚ, b.HasNewtonSlopes π s ∧ c.HasNewtonSlopes π t ∧ Majorizes s t :=
  Iff.rfl

/-- A class which has Newton slopes is below itself. -/
theorem HasNewtonSlopes.newtonLE_self (hs : b.HasNewtonSlopes π s) : b.NewtonLE π b :=
  ⟨s, s, hs, hs, .refl s⟩

section Valuation

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- The Newton order can be read off from any tuples of Newton slopes of the two classes, if `σ`
preserves a valuation `v` with `v π ≠ 1`. -/
theorem HasNewtonSlopes.newtonLE_iff (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1)
    (hs : b.HasNewtonSlopes π s) (ht : c.HasNewtonSlopes π t) :
    b.NewtonLE π c ↔ Majorizes s t := by
  refine ⟨fun ⟨s', t', hs', ht', h⟩ ↦ ?_, fun h ↦ ⟨s, t, hs, ht, h⟩⟩
  obtain ⟨ε, rfl⟩ := hs.exists_equiv hv hvπ hs'
  obtain ⟨ε', rfl⟩ := ht.exists_equiv hv hvπ ht'
  exact (majorizes_comp_perm_left_iff ε).2 ((majorizes_comp_perm_right_iff ε').2 h)

/-- The Newton order is transitive, if `σ` preserves a valuation `v` with `v π ≠ 1`. -/
theorem NewtonLE.trans (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) (h : b.NewtonLE π c)
    (h' : c.NewtonLE π d) : b.NewtonLE π d := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  obtain ⟨t', r, ht', hr, htr⟩ := h'
  exact ⟨s, r, hs, hr, hst.trans ((ht.newtonLE_iff hv hvπ hr).1 ⟨t', r, ht', hr, htr⟩)⟩

/-- Each of two classes lies below the other in the Newton order if and only if they have a common
tuple of Newton slopes. Here `σ` preserves a valuation `v` with `v π ≠ 1`. -/
theorem newtonLE_both_iff_exists_hasNewtonSlopes (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) :
    b.NewtonLE π c ∧ c.NewtonLE π b ↔
      ∃ s : ι → ℚ, b.HasNewtonSlopes π s ∧ c.HasNewtonSlopes π s := by
  refine ⟨fun ⟨⟨s, t, hs, ht, hst⟩, h⟩ ↦ ?_, fun ⟨s, hs, ht⟩ ↦
    ⟨⟨s, s, hs, ht, .refl s⟩, ⟨s, s, ht, hs, .refl s⟩⟩⟩
  obtain ⟨ε, rfl⟩ := majorizes_both_iff_exists_perm.1 ⟨hst, (ht.newtonLE_iff hv hvπ hs).1 h⟩
  exact ⟨t, (hasNewtonSlopes_comp_equiv_iff ε).1 hs, ht⟩

/-- The Newton order is antisymmetric, if `σ` preserves a valuation `v` with `v π ≠ 1`, fixes `π`
and has elements of every minimal period. -/
theorem NewtonLE.antisymm (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) (hσπ : σ π = π)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) (h : b.NewtonLE π c) (h' : c.NewtonLE π b) :
    b = c := by
  obtain ⟨s, hs, ht⟩ := (newtonLE_both_iff_exists_hasNewtonSlopes hv hvπ).1 ⟨h, h'⟩
  exact hs.eq_of_hasNewtonSlopes hσπ hper ht

end Valuation

/-- Classes which are comparable in the Newton order have the same Kottwitz invariant, if `σ`
preserves the valuation `v` and `v π = exp (-1)`. -/
theorem NewtonLE.kottwitzInvariant_eq {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) (h : b.NewtonLE π c) :
    kottwitzInvariant hv b = kottwitzInvariant hv c := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  exact_mod_cast (hs.sum_eq_kottwitzInvariant hv hvπ).symm.trans
    (hst.sum.trans (ht.sum_eq_kottwitzInvariant hv hvπ))

end MonoidHom.TwistedConjClasses

namespace TauCeti.GeneralLinear

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Field L] {σ : L →+* L} {ϖ : Lˣ}
  {c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses} {μ : ι → ℤ}

/-- Every class in `B(GL_n, {μ})` lies below the class of the diagonal matrix with entries
`ϖ ^ μ i` in the Newton order. The converse is
`TauCeti.GeneralLinear.mem_acceptableClasses_iff_newtonLE`, for which `σ` has to preserve a
suitable valuation. -/
theorem newtonLE_mk_diagonal_zpow_of_mem_acceptableClasses
    (h : c ∈ acceptableClasses σ (ϖ : L) μ) :
    c.NewtonLE (ϖ : L) (.mk _ (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i)) := by
  obtain ⟨s, hs, h⟩ := mem_acceptableClasses.1 h
  exact ⟨s, _, hs, MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_diagonal_zpow σ ϖ μ, h⟩

/-- **The ordinary class is the greatest acceptable class**: the classes in `B(GL_n, {μ})` are those
which lie below the class of the diagonal matrix with entries `ϖ ^ μ i` in the Newton order, if `σ`
preserves a valuation `v` with `v ϖ ≠ 1`. -/
theorem mem_acceptableClasses_iff_newtonLE {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hvϖ : v ϖ ≠ 1) :
    c ∈ acceptableClasses σ (ϖ : L) μ ↔
      c.NewtonLE (ϖ : L) (.mk _ (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i)) := by
  refine ⟨newtonLE_mk_diagonal_zpow_of_mem_acceptableClasses, fun h ↦ ?_⟩
  obtain ⟨s, -, hs, -, -⟩ := id h
  exact mem_acceptableClasses.2 ⟨s, hs, (hs.newtonLE_iff hv hvϖ
    (MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_diagonal_zpow σ ϖ μ)).1 h⟩

end TauCeti.GeneralLinear
