/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.Hom.Basic
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Basic
import TauCeti.Data.Fin.VecNotation
import TauCeti.RingTheory.FormalGroup.AddInv
import TauCeti.RingTheory.FormalGroup.Obstruction
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Symmetric 2-cocycles of a formal group law

Let `F` be a formal group law over a commutative ring `R`. A power series `Φ(X, Y)` is a
**symmetric 2-cocycle** of `F` (`FormalGroup.IsSymmetricCocycle`) if `Φ(Y, X) = Φ(X, Y)` and

  `Φ(X, Y) + Φ(F(X, Y), Z) = Φ(X, F(Y, Z)) + Φ(Y, Z)`.

These are the symmetric 2-cocycles of the formal group `F` with coefficients in the additive group
`R`, as in Lubin and Tate. The cocycle identity is that of Lazard's additive 2-cocycles
(`MvPolynomial.IsAddCocycle₂`), with the additive law `X + Y` replaced by `F` and polynomials by
power series. They are closed under sums, scalar multiples, and base change, and setting either
variable to `0` collapses a symmetric 2-cocycle to its constant term
(`Φ(0, T) = Φ(T, 0) = Φ(0, 0)`), so every symmetric 2-cocycle without constant term automatically
vanishes in degree `1` and has order at least `2` (`FormalGroup.IsSymmetricCocycle.two_le_order`).

The **coboundary** of a power series `g` is its additivity defect `g(F(X, Y)) - g(X) - g(Y)`, the
homomorphism defect `FormalGroup.homDefect F 𝔾ₐ g` towards the additive law
(`FormalGroup.homDefect_𝔾ₐ`). For commutative `F` every coboundary is a symmetric 2-cocycle
(`FormalGroup.isSymmetricCocycle_homDefect_𝔾ₐ`), and the leading term of any symmetric 2-cocycle
without constant term is a multiple of the Lazard cocycle `C_n`
(`FormalGroup.IsSymmetricCocycle.exists_homogeneousComponent_eq_smul_lazardCocycle`).

Lubin and Tate describe the first-order deformations of `F` by symmetric 2-cocycles modulo
coboundaries. For a law of finite height in characteristic `p`, the degrees in which a symmetric
2-cocycle can fail to be a coboundary are determined in
`TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height`.

## Main definitions

* `FormalGroup.IsSymmetricCocycle`: symmetric 2-cocycles of a formal group law.

## Main results

* `FormalGroup.IsSymmetricCocycle.add`, `FormalGroup.IsSymmetricCocycle.sum`,
  `FormalGroup.IsSymmetricCocycle.smul`, `FormalGroup.IsSymmetricCocycle.map`, and their
  consequences: symmetric 2-cocycles are closed under finite sums, scalar multiples, and base
  change, and `-Φ` is a symmetric 2-cocycle exactly when `Φ` is
  (`FormalGroup.IsSymmetricCocycle.neg_iff`).
* `FormalGroup.IsSymmetricCocycle.subst_zero_X`, `FormalGroup.IsSymmetricCocycle.subst_X_zero`,
  `FormalGroup.IsSymmetricCocycle.two_le_order`: setting either variable to `0` reduces `Φ` to its
  constant term, so a symmetric 2-cocycle without constant term has order at least `2`.
* `FormalGroup.isSymmetricCocycle_homDefect_𝔾ₐ`: coboundaries of a commutative formal group law are
  symmetric 2-cocycles.
* `FormalGroup.IsSymmetricCocycle.exists_homogeneousComponent_eq_smul_lazardCocycle`: the degree-`n`
  part of a symmetric 2-cocycle vanishing below degree `n ≠ 0` is a multiple of `C_n`.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), §1.
* M. Lazard, *Sur les groupes de Lie formels à un paramètre*, Bull. Soc. Math. France 83 (1955).
-/

public section

open MvPowerSeries

namespace FormalGroup

variable {R : Type*} [CommRing R] (F : FormalGroup R)

/-- Mapping coefficients through `(F(X₀, X₁), X₂)` gives `((F.map φ)(X₀, X₁), X₂)`. -/
theorem map_comp_subst_left {S : Type*} [CommRing S] (φ : R →+* S) :
    MvPowerSeries.map φ ∘ ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2] =
      ![(F.map φ).toPowerSeries.subst ![X 0, X 1], X 2] := by
  rw [Matrix.comp_vec2, map_subst .X_X, ← Function.comp_def (MvPowerSeries.map φ),
    MvPowerSeries.map_comp_X_pair, ← FormalGroup.map_toPowerSeries, map_X]

/-- Mapping coefficients through `(X₀, F(X₁, X₂))` gives `(X₀, (F.map φ)(X₁, X₂))`. -/
theorem map_comp_subst_right {S : Type*} [CommRing S] (φ : R →+* S) :
    MvPowerSeries.map φ ∘ ![X 0, F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]] =
      ![X 0, (F.map φ).toPowerSeries.subst ![X 1, X 2]] := by
  rw [Matrix.comp_vec2, map_X, map_subst .X_X, ← Function.comp_def (MvPowerSeries.map φ),
    MvPowerSeries.map_comp_X_pair, ← FormalGroup.map_toPowerSeries]

/-- A **symmetric 2-cocycle** of the formal group law `F`, with coefficients in the additive
group: a power series `Φ(X, Y)` with `Φ(Y, X) = Φ(X, Y)` and
`Φ(X, Y) + Φ(F(X, Y), Z) = Φ(X, F(Y, Z)) + Φ(Y, Z)`. -/
structure IsSymmetricCocycle (Φ : MvPowerSeries (Fin 2) R) : Prop where
  /-- Symmetry: `Φ(Y, X) = Φ(X, Y)`. -/
  subst_swap : Φ.subst ![X 1, X 0] = Φ
  /-- The 2-cocycle identity `Φ(X, Y) + Φ(F(X, Y), Z) = Φ(X, F(Y, Z)) + Φ(Y, Z)`. -/
  subst_add_subst_eq : Φ.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1] +
      Φ.subst ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2] =
    Φ.subst ![X 0, F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]] +
      Φ.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]

namespace IsSymmetricCocycle

variable {F} {Φ Ψ : MvPowerSeries (Fin 2) R}

/-- Zero is a symmetric 2-cocycle. -/
@[simp]
theorem zero : F.IsSymmetricCocycle 0 := by
  have h0 {τ : Type} (a : Fin 2 → MvPowerSeries τ R) :
      (0 : MvPowerSeries (Fin 2) R).subst a = 0 := by
    rw [← MvPolynomial.coe_zero, subst_coe, map_zero]
  exact ⟨h0 _, by rw [h0, h0, h0, h0]⟩

/-- The sum of symmetric 2-cocycles is a symmetric 2-cocycle. -/
theorem add (hΦ : F.IsSymmetricCocycle Φ) (hΨ : F.IsSymmetricCocycle Ψ) :
    F.IsSymmetricCocycle (Φ + Ψ) where
  subst_swap := by
    rw [subst_add .X_X, hΦ.subst_swap, hΨ.subst_swap]
  subst_add_subst_eq := by
    rw [subst_add .X_X, subst_add (.cons_subst_zero_left 0 1 2 F.zero_constantCoeff),
      subst_add (.cons_subst_zero_right 0 1 2 F.zero_constantCoeff), subst_add .X_X]
    linear_combination hΦ.subst_add_subst_eq + hΨ.subst_add_subst_eq

/-- A scalar multiple of a symmetric 2-cocycle is a symmetric 2-cocycle. -/
theorem smul (hΦ : F.IsSymmetricCocycle Φ) (c : R) : F.IsSymmetricCocycle (c • Φ) where
  subst_swap := by
    rw [subst_smul .X_X, hΦ.subst_swap]
  subst_add_subst_eq := by
    rw [subst_smul .X_X, subst_smul (.cons_subst_zero_left 0 1 2 F.zero_constantCoeff),
      subst_smul (.cons_subst_zero_right 0 1 2 F.zero_constantCoeff), subst_smul .X_X,
      ← smul_add, ← smul_add,
      hΦ.subst_add_subst_eq]

/-- The negative of a symmetric 2-cocycle is a symmetric 2-cocycle. -/
theorem neg (hΦ : F.IsSymmetricCocycle Φ) : F.IsSymmetricCocycle (-Φ) := by
  simpa using hΦ.smul (-1)

/-- `-Φ` is a symmetric 2-cocycle exactly when `Φ` is. -/
@[simp]
theorem neg_iff : F.IsSymmetricCocycle (-Φ) ↔ F.IsSymmetricCocycle Φ :=
  ⟨fun h ↦ by simpa using h.neg, neg⟩

/-- The difference of symmetric 2-cocycles is a symmetric 2-cocycle. -/
theorem sub (hΦ : F.IsSymmetricCocycle Φ) (hΨ : F.IsSymmetricCocycle Ψ) :
    F.IsSymmetricCocycle (Φ - Ψ) := by
  simpa only [sub_eq_add_neg] using hΦ.add hΨ.neg

/-- Base change preserves symmetric 2-cocycles. -/
theorem map {S : Type*} [CommRing S] (hΦ : F.IsSymmetricCocycle Φ) (φ : R →+* S) :
    (F.map φ).IsSymmetricCocycle (Φ.map φ) where
  subst_swap := by
    have h := congrArg (MvPowerSeries.map φ) hΦ.subst_swap
    simpa only [map_subst .X_X, ← Function.comp_def (MvPowerSeries.map φ),
      MvPowerSeries.map_comp_X_pair] using h
  subst_add_subst_eq := by
    have h := congrArg (MvPowerSeries.map φ) hΦ.subst_add_subst_eq
    simpa only [map_add, map_subst .X_X,
      map_subst (.cons_subst_zero_left (0 : Fin 3) 1 2 F.zero_constantCoeff),
      map_subst (.cons_subst_zero_right (0 : Fin 3) 1 2 F.zero_constantCoeff),
      ← Function.comp_def (MvPowerSeries.map φ), MvPowerSeries.map_comp_X_pair,
      F.map_comp_subst_left φ, F.map_comp_subst_right φ] using h

/-- If `r ↦ c * φ r` is injective, then `c • Φ.map φ` being a symmetric 2-cocycle of `F.map φ`
implies that `Φ` is a symmetric 2-cocycle of `F`. -/
theorem of_smul_map_injective {S : Type*} [CommRing S] {φ : R →+* S} {c : S}
    (h : Function.Injective fun r : R ↦ c * φ r)
    (hΦ : (F.map φ).IsSymmetricCocycle (c • Φ.map φ)) : F.IsSymmetricCocycle Φ := by
  have h1 : c • (Φ.subst ![X 1, X 0]).map φ = c • Φ.map φ := by
    rw [map_subst .X_X, ← Function.comp_def (MvPowerSeries.map φ), MvPowerSeries.map_comp_X_pair,
      ← subst_smul .X_X, hΦ.subst_swap]
  have h2 : c • (Φ.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1] +
      Φ.subst ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2]).map φ =
      c • (Φ.subst ![X 0, F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]] +
        Φ.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]).map φ := by
    simpa only [map_add, smul_add, map_subst .X_X,
      map_subst (.cons_subst_zero_left (0 : Fin 3) 1 2 F.zero_constantCoeff),
      map_subst (.cons_subst_zero_right (0 : Fin 3) 1 2 F.zero_constantCoeff),
      ← Function.comp_def (MvPowerSeries.map φ), MvPowerSeries.map_comp_X_pair,
      F.map_comp_subst_left φ, F.map_comp_subst_right φ, ← subst_smul (.X_X (R := S)),
      ← subst_smul (.cons_subst_zero_left (0 : Fin 3) 1 2 (F.map φ).zero_constantCoeff),
      ← subst_smul (.cons_subst_zero_right (0 : Fin 3) 1 2 (F.map φ).zero_constantCoeff)] using
      hΦ.subst_add_subst_eq
  exact ⟨h.comp_left (α := Fin 2 →₀ ℕ) h1, h.comp_left (α := Fin 3 →₀ ℕ) h2⟩

/-- Setting `X = 0` in a symmetric 2-cocycle collapses it to its constant term:
`Φ(0, T) = Φ(0, 0)`. -/
theorem subst_zero_X (hΦ : F.IsSymmetricCocycle Φ) :
    Φ.subst ![0, PowerSeries.X] = PowerSeries.C (constantCoeff Φ) := by
  have ha : HasSubst ![(0 : PowerSeries R), 0, PowerSeries.X] :=
    hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [PowerSeries.X]
  have h := congrArg (subst ![(0 : PowerSeries R), 0, PowerSeries.X]) hΦ.subst_add_subst_eq
  simp only [subst_add ha, subst_comp_subst_apply .X_X ha,
    subst_comp_subst_apply (.cons_subst_zero_left 0 1 2 F.zero_constantCoeff) ha,
    subst_comp_subst_apply (.cons_subst_zero_right 0 1 2 F.zero_constantCoeff) ha] at h
  have h00 : subst ![(0 : PowerSeries R), 0, PowerSeries.X] ∘
      ![(X 0 : MvPowerSeries (Fin 3) R), X 1] = 0 := by
    rw [Matrix.comp_vec2, subst_X ha, subst_X ha]; ext i; fin_cases i <;> rfl
  have h0X : subst ![(0 : PowerSeries R), 0, PowerSeries.X] ∘
      ![(X 1 : MvPowerSeries (Fin 3) R), X 2] = ![0, PowerSeries.X] := by
    rw [Matrix.comp_vec2, subst_X ha, subst_X ha]; rfl
  have hF00 : subst ![(0 : PowerSeries R), 0, PowerSeries.X] ∘
      ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2] =
      ![0, PowerSeries.X] := by
    rw [Matrix.comp_vec2, subst_comp_subst_apply .X_X ha, ← Function.comp_def, h00,
      subst_zero_of_constantCoeff_zero F.zero_constantCoeff, subst_X ha]; rfl
  have h0FX : subst ![(0 : PowerSeries R), 0, PowerSeries.X] ∘
      ![X 0, F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]] =
      ![0, PowerSeries.X] := by
    rw [Matrix.comp_vec2, subst_X ha, subst_comp_subst_apply .X_X ha, ← Function.comp_def, h0X,
      F.zero_add PowerSeries.HasSubst.X']; rfl
  simp only [← Function.comp_def, h00, hF00, h0FX, h0X, subst_zero_eq_C_constantCoeff,
    Algebra.algebraMap_self, MvPowerSeries.map_id] at h
  exact (add_right_cancel h).symm

/-- Setting `Y = 0` in a symmetric 2-cocycle collapses it to its constant term:
`Φ(T, 0) = Φ(0, 0)`. -/
theorem subst_X_zero (hΦ : F.IsSymmetricCocycle Φ) :
    Φ.subst ![PowerSeries.X, 0] = PowerSeries.C (constantCoeff Φ) := by
  have ha : HasSubst ![(PowerSeries.X : PowerSeries R), 0] := .X_zero
  nth_rw 1 [← hΦ.subst_swap]
  rw [subst_comp_subst_apply .X_X ha, ← Function.comp_def, Matrix.comp_vec2, subst_X ha,
    subst_X ha]
  simpa using hΦ.subst_zero_X

/-- Every pure power `Yⁿ` with `n ≠ 0` has coefficient `0` in a symmetric 2-cocycle. -/
theorem coeff_single_one_eq_zero (hΦ : F.IsSymmetricCocycle Φ) {n : ℕ} (hn : n ≠ 0) :
    coeff (Finsupp.single 1 n) Φ = 0 := by
  rw [← coeff_subst_zero_X, hΦ.subst_zero_X, PowerSeries.coeff_C, ite_eq_right hn]

/-- Every pure power `Xⁿ` with `n ≠ 0` has coefficient `0` in a symmetric 2-cocycle. -/
theorem coeff_single_zero_eq_zero (hΦ : F.IsSymmetricCocycle Φ) {n : ℕ} (hn : n ≠ 0) :
    coeff (Finsupp.single 0 n) Φ = 0 := by
  rw [← coeff_subst_X_zero, hΦ.subst_X_zero, PowerSeries.coeff_C, ite_eq_right hn]

/-- A symmetric 2-cocycle without constant term automatically vanishes in degree `1`, so has
order at least `2`. -/
theorem two_le_order (hΦ : F.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0) :
    ((2 : ℕ) : ℕ∞) ≤ Φ.order := by
  refine le_order fun d hd ↦ ?_
  have hdeg : d.degree < 2 := by exact_mod_cast hd
  obtain h0 | h1 : d.degree = 0 ∨ d.degree = 1 := by omega
  · rw [(Finsupp.degree_eq_zero_iff d).mp h0, coeff_zero_eq_constantCoeff_apply, hΦ₀]
  · obtain ⟨i, rfl⟩ : d ∈ Set.range (fun a : Fin 2 ↦ Finsupp.single a 1) := by
      rw [Finsupp.range_single_one]; exact h1
    fin_cases i
    · exact hΦ.coeff_single_zero_eq_zero one_ne_zero
    · exact hΦ.coeff_single_one_eq_zero one_ne_zero

/-- A finite sum of symmetric 2-cocycles is a symmetric 2-cocycle. -/
theorem sum {ι : Type*} {s : Finset ι} {Φ : ι → MvPowerSeries (Fin 2) R}
    (hΦ : ∀ i ∈ s, F.IsSymmetricCocycle (Φ i)) : F.IsSymmetricCocycle (∑ i ∈ s, Φ i) :=
  Finset.sum_induction Φ F.IsSymmetricCocycle (fun _ _ ↦ add) zero hΦ

/-- **Leading terms of symmetric 2-cocycles.** If a symmetric 2-cocycle `Φ` vanishes below degree
`n ≠ 0`, its degree-`n` part is a multiple `c C_n` of the Lazard cocycle. -/
theorem exists_homogeneousComponent_eq_smul_lazardCocycle (hΦ : F.IsSymmetricCocycle Φ) {n : ℕ}
    (hn : n ≠ 0) (hΦn : n ≤ Φ.order) :
    ∃ c : R, homogeneousComponent n Φ = ↑(c • TauCeti.lazardCocycle n R) := by
  refine F.exists_homogeneousComponent_eq_smul_lazardCocycle hn hΦn hΦ.subst_swap ?_
  rw [hΦ.subst_add_subst_eq, add_sub_cancel_left, sub_self, order_zero]
  exact le_top

end IsSymmetricCocycle

/-- **Coboundaries are cocycles.** For a commutative formal group law `F`, the coboundary
`g(F(X, Y)) - g(X) - g(Y)` of any power series `g` is a symmetric 2-cocycle of `F`. -/
theorem isSymmetricCocycle_homDefect_𝔾ₐ [F.IsComm] (g : PowerSeries R) :
    F.IsSymmetricCocycle (F.homDefect 𝔾ₐ g) where
  subst_swap := by
    have hX (i : Fin 2) := PowerSeries.HasSubst.X (S := R) i
    rw [subst_homDefect_𝔾ₐ F g (hX 1) (hX 0), F.comm' (hX 1) (hX 0), finTwo_X_eq_X, subst_self,
      homDefect_𝔾ₐ]
    simp only [id]
    ring
  subst_add_subst_eq := by
    have hX (i : Fin 3) := PowerSeries.HasSubst.X (S := R) i
    rw [subst_homDefect_𝔾ₐ F g (hX 0) (hX 1),
      subst_homDefect_𝔾ₐ F g (F.hasSubst_subst_pair (hX 0) (hX 1)) (hX 2),
      subst_homDefect_𝔾ₐ F g (hX 0) (F.hasSubst_subst_pair (hX 1) (hX 2)),
      subst_homDefect_𝔾ₐ F g (hX 1) (hX 2), F.assoc' (hX 0) (hX 1) (hX 2)]
    ring

end FormalGroup
