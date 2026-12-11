/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.BaseChange
public import TauCeti.LinearAlgebra.Projectivization.CrossRatio
public import TauCeti.RingTheory.BlochGroup.RefinedPreBloch
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# The refined cross-ratio of four points of the projective line

Let `F` be a field and `RP(F)` its refined pre-Bloch module (`TauCeti.refinedPreBloch`), a module
over `ℤ[Fˣ/(Fˣ)²]`, in which `⟨u⟩` is the square class of `u`. Write the points of the projective
line `ℙ F (Fin 2 → F)` in column coordinates, as `Projectivization.crossRatio` does: `x = [1 : x]`
for `x : F`, `0 = [1 : 0]` and `∞ = [0 : 1]`, and write `[u, v] = u₀ v₁ - u₁ v₀` for the bracket of
two columns. Hutchinson's *refined cross-ratio* of four distinct points `a, b, c, d` is computed by
choosing `g ∈ SL₂(F)` carrying `a` to `0` and `b` to `∞`: if `g` carries `c` and `d` to `[1 : r]`
and `[1 : s]`, the refined cross-ratio is `⟨r⟩[s/r] ∈ RP(F)`. Another choice of `g` multiplies `r`
and `s` by the same square, so the value does not depend on the choice.

This file defines it on representatives (`TauCeti.refinedCrossRatio`) as

  `⟨-[a, b] [a, c] [b, c]⟩ [[d, a] [c, b] / ([d, b] [c, a])]`.

Rescaling a representative multiplies the coefficient by a square and leaves the argument
unchanged (`TauCeti.refinedCrossRatio_mk`). When `a ≠ b` and `c ≠ d` the argument is the
cross-ratio `Projectivization.crossRatio a b c d` (`Projectivization.crossRatio_mk`), and for `g` of
determinant one carrying `a, b, c, d` to `0, ∞, [1 : r], [1 : s]` the value is `⟨r⟩[s/r]`
(`TauCeti.refinedCrossRatio_eq_of_smul_eq`), so this is Hutchinson's refined cross-ratio.

## Main definitions

* `TauCeti.refinedCrossRatio a b c d`: the refined cross-ratio of four points of the projective
  line.

## Main results

* `TauCeti.refinedCrossRatio_mk`: the bracket formula on arbitrary nonzero representatives.
* `TauCeti.refinedCrossRatio_zero_infty` and `TauCeti.refinedCrossRatio_zero_infty_one`: the
  normalization: `(0, ∞, x, y)` has refined cross-ratio `⟨x⟩[y/x]` and `(0, ∞, 1, x)` has `[x]`.
* `TauCeti.refinedCrossRatio_smul`: an invertible matrix `g` multiplies the refined cross-ratio by
  the square class of `det g`. `TauCeti.refinedCrossRatio_smul_of_det_eq_one` is the invariance
  under `SL₂(F)`, and `TauCeti.refinedCrossRatio_eq_of_smul_eq` the computation through a matrix of
  determinant one.
* `TauCeti.refinedPreBloch.forget_refinedCrossRatio`: forgetting the square-class coefficients
  sends the refined cross-ratio of any four points to the pre-Bloch symbol of their cross-ratio.
* `TauCeti.refinedCrossRatio_fiveTerm`: for five distinct points, the alternating sum of the refined
  cross-ratios of the five faces vanishes. On the configuration `(0, ∞, 1, x, y)` this sum is the
  defining relation of `RP(F)` at `(x, y)` (`TauCeti.refinedCrossRatio_faces_zero_infty_one`).
* `TauCeti.refinedCrossRatio_mapProjective`: a homomorphism of fields carries refined cross-ratios
  to refined cross-ratios.

## References

* K. Hutchinson, *A Bloch–Wigner complex for SL₂*, arXiv:1107.0264v2, Lemma 2.1, Corollary 2.2
  and §6.3 (the refined cross-ratio).
-/

public section

namespace TauCeti

open Function Matrix Projectivization
open scoped LinearAlgebra.Projectivization Ring

variable {F : Type*} [Field F]

/-! ### Brackets of columns -/

/-- The bracket of two rescaled columns is the bracket of the columns times both scalars. -/
private theorem det_of_smul_smul (s t : F) (v w : Fin 2 → F) :
    (of ![s • v, t • w]).det = s * t * (of ![v, w]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- The bracket of the images of two columns under a matrix is their bracket times the
determinant. -/
private theorem det_of_mulVec_mulVec (A : Matrix (Fin 2) (Fin 2) F) (v w : Fin 2 → F) :
    (of ![A *ᵥ v, A *ᵥ w]).det = A.det * (of ![v, w]).det := by
  simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-- Two elements that differ by the square of a nonzero element have the same square class. -/
private theorem unitSquareClass_eq_of_eq_mul_self_mul {x y t : F} (ht : t ≠ 0)
    (h : x = t * t * y) : unitSquareClass F x = unitSquareClass F y := by
  rw [h, ← Units.val_mk0 ht, unitSquareClass_mul_self_mul]

/-- Two quotients whose numerators and denominators differ by the same nonzero factor are equal.
This also holds when the denominators vanish. -/
private theorem div_eq_div_of_eq_mul {a b a' b' t : F} (ht : t ≠ 0) (ha : a' = t * a)
    (hb : b' = t * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ ht]

/-! ### The refined cross-ratio -/

/-- The *refined cross-ratio* `⟨-[a, b] [a, c] [b, c]⟩ [[d, a] [c, b] / ([d, b] [c, a])] ∈ RP(F)` of
four points of the projective line, computed on the representatives `Projectivization.rep`, where
`[u, v] = u₀ v₁ - u₁ v₀`. It does not depend on the representatives
(`TauCeti.refinedCrossRatio_mk`). For four distinct points it is Hutchinson's refined cross-ratio
(`TauCeti.refinedCrossRatio_eq_of_smul_eq`). When `a`, `b` and `c` are not distinct its coefficient
vanishes, and so does its value. -/
noncomputable def refinedCrossRatio (a b c d : ℙ F (Fin 2 → F)) : refinedPreBloch F :=
  unitSquareClass F (-((of ![a.rep, b.rep]).det * (of ![a.rep, c.rep]).det *
      (of ![b.rep, c.rep]).det)) •
    refinedPreBlochSymbol ((of ![d.rep, a.rep]).det * (of ![c.rep, b.rep]).det /
      ((of ![d.rep, b.rep]).det * (of ![c.rep, a.rep]).det))

/-- **The refined cross-ratio on representatives.** For nonzero columns `v₀`, `v₁`, `v₂`, `v₃`, the
refined cross-ratio of the points they represent is
`⟨-[v₀, v₁] [v₀, v₂] [v₁, v₂]⟩ [[v₃, v₀] [v₂, v₁] / ([v₃, v₁] [v₂, v₀])]`: rescaling the
representatives multiplies the coefficient by a square and leaves the argument unchanged. -/
theorem refinedCrossRatio_mk {v₀ v₁ v₂ v₃ : Fin 2 → F} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) :
    refinedCrossRatio (mk F v₀ hv₀) (mk F v₁ hv₁) (mk F v₂ hv₂) (mk F v₃ hv₃) =
      unitSquareClass F (-((of ![v₀, v₁]).det * (of ![v₀, v₂]).det * (of ![v₁, v₂]).det)) •
        refinedPreBlochSymbol ((of ![v₃, v₀]).det * (of ![v₂, v₁]).det /
          ((of ![v₃, v₁]).det * (of ![v₂, v₀]).det)) := by
  obtain ⟨t₀, ht₀⟩ := exists_smul_eq_mk_rep F v₀ hv₀
  obtain ⟨t₁, ht₁⟩ := exists_smul_eq_mk_rep F v₁ hv₁
  obtain ⟨t₂, ht₂⟩ := exists_smul_eq_mk_rep F v₂ hv₂
  obtain ⟨t₃, ht₃⟩ := exists_smul_eq_mk_rep F v₃ hv₃
  rw [refinedCrossRatio, ← ht₀, ← ht₁, ← ht₂, ← ht₃]
  simp only [Units.smul_def, det_of_smul_smul]
  congr 1
  · exact unitSquareClass_eq_of_eq_mul_self_mul (t := (t₀ * t₁ * t₂ : F)) (by simp) (by ring)
  · congr 1
    exact div_eq_div_of_eq_mul (t := (t₀ * t₁ * t₂ * t₃ : F)) (by simp) (by ring) (by ring)

/-- **Normalization of the refined cross-ratio.** In column coordinates the configuration
`(0, ∞, x, y)` has refined cross-ratio `⟨x⟩[y/x]`, where `0 = [1 : 0]`, `∞ = [0 : 1]`,
`x = [1 : x]` and `y = [1 : y]`. -/
theorem refinedCrossRatio_zero_infty (x y : F) :
    refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![0, 1] (by simp)) (mk F ![1, x] (by simp))
      (mk F ![1, y] (by simp)) = unitSquareClass F x • refinedPreBlochSymbol (y / x) := by
  rw [refinedCrossRatio_mk]
  congr 2 <;> simp [det_fin_two]

/-- **Normalization of the refined cross-ratio**: in column coordinates the configuration
`(0, ∞, 1, x)` has refined cross-ratio `[x]`. -/
@[simp]
theorem refinedCrossRatio_zero_infty_one (x : F) :
    refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![0, 1] (by simp)) (mk F ![1, 1] (by simp))
      (mk F ![1, x] (by simp)) = refinedPreBlochSymbol x := by
  rw [refinedCrossRatio_zero_infty, map_one, one_smul, div_one]

/-! ### Equivariance -/

/-- **Equivariance under `GL₂(F)`.** An invertible matrix `g` multiplies the refined cross-ratio by
the square class of `det g`: it multiplies every bracket by `det g`, hence the coefficient by
`(det g)³`, and leaves the argument unchanged. No point needs to be distinct from another. -/
theorem refinedCrossRatio_smul (g : GL (Fin 2) F) (a b c d : ℙ F (Fin 2 → F)) :
    refinedCrossRatio (g • a) (g • b) (g • c) (g • d) =
      unitSquareClass F (g : Matrix (Fin 2) (Fin 2) F).det • refinedCrossRatio a b c d := by
  induction a using ind with | h v₀ hv₀ => ?_
  induction b using ind with | h v₁ hv₁ => ?_
  induction c using ind with | h v₂ hv₂ => ?_
  induction d using ind with | h v₃ hv₃ => ?_
  have hg : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  simp only [smul_mk, refinedCrossRatio_mk, Units.smul_def, smul_eq_mulVec, det_of_mulVec_mulVec,
    smul_smul, ← map_mul]
  congr 1
  · exact unitSquareClass_eq_of_eq_mul_self_mul hg (by ring)
  · congr 1
    exact div_eq_div_of_eq_mul (mul_ne_zero hg hg) (by ring) (by ring)

/-- **Invariance under `SL₂(F)`.** A matrix of determinant one preserves the refined cross-ratio. -/
theorem refinedCrossRatio_smul_of_det_eq_one {g : GL (Fin 2) F}
    (hg : (g : Matrix (Fin 2) (Fin 2) F).det = 1) (a b c d : ℙ F (Fin 2 → F)) :
    refinedCrossRatio (g • a) (g • b) (g • c) (g • d) = refinedCrossRatio a b c d := by
  rw [refinedCrossRatio_smul, hg, map_one, one_smul]

/-- **Computation through `SL₂(F)`.** If a matrix of determinant one carries `a`, `b`, `c` and `d`
to `0`, `∞`, `[1 : r]` and `[1 : s]`, the refined cross-ratio of `(a, b, c, d)` is `⟨r⟩[s/r]`. This
is Hutchinson's definition of the refined cross-ratio. -/
theorem refinedCrossRatio_eq_of_smul_eq {g : GL (Fin 2) F}
    (hg : (g : Matrix (Fin 2) (Fin 2) F).det = 1) {a b c d : ℙ F (Fin 2 → F)} {r s : F}
    (ha : g • a = mk F ![1, 0] (by simp)) (hb : g • b = mk F ![0, 1] (by simp))
    (hc : g • c = mk F ![1, r] (by simp)) (hd : g • d = mk F ![1, s] (by simp)) :
    refinedCrossRatio a b c d = unitSquareClass F r • refinedPreBlochSymbol (s / r) := by
  rw [← refinedCrossRatio_smul_of_det_eq_one hg, ha, hb, hc, hd, refinedCrossRatio_zero_infty]

/-! ### The augmentation -/

/-- **The augmentation of the refined cross-ratio is the cross-ratio.** The forgetful map
`RP(F) → P(F)` sends the refined cross-ratio of any four points `(a, b, c, d)` to the pre-Bloch
symbol of their cross-ratio. When `a`, `b` and `c` are pairwise distinct and `c ≠ d`, the
coefficient is the class of a unit, whose augmentation is `1`. Otherwise both sides vanish: the
cross-ratio is then `0` or `1`, and either the coefficient vanishes or `c = d` and the argument is
`0` or `1`. -/
theorem refinedPreBloch.forget_refinedCrossRatio (a b c d : ℙ F (Fin 2 → F)) :
    refinedPreBloch.forget F (refinedCrossRatio a b c d) = preBlochSymbol (a.crossRatio b c d) := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ c ≠ d
  · obtain ⟨hab, hac, hbc, hcd⟩ := h
    induction a using ind with | h v₀ hv₀ => ?_
    induction b using ind with | h v₁ hv₁ => ?_
    induction c using ind with | h v₂ hv₂ => ?_
    induction d using ind with | h v₃ hv₃ => ?_
    have hunit : IsUnit (-((of ![v₀, v₁]).det * (of ![v₀, v₂]).det * (of ![v₁, v₂]).det)) :=
      isUnit_iff_ne_zero.2 <| neg_ne_zero.2 <| mul_ne_zero
        (mul_ne_zero ((mk_eq_mk_iff_det_eq_zero hv₀ hv₁).not.1 hab)
          ((mk_eq_mk_iff_det_eq_zero hv₀ hv₂).not.1 hac))
        ((mk_eq_mk_iff_det_eq_zero hv₁ hv₂).not.1 hbc)
    rw [refinedCrossRatio_mk, map_smulₛₗ, refinedPreBloch.forget_refinedPreBlochSymbol,
      crossRatio_mk hv₀ hv₁ hv₂ hv₃ hab hcd]
    simp only [RingHom.coe_coe, Bialgebra.counitAlgHom_apply, counit_unitSquareClass hunit,
      one_smul]
  -- Otherwise both sides vanish. The cross-ratio is `0` or `1`.
  have hrhs : preBlochSymbol (a.crossRatio b c d) = 0 := by
    classical
    have h01 : a.crossRatio b c d = 0 ∨ a.crossRatio b c d = 1 := by
      rw [Projectivization.crossRatio_def, inv_eq_zero, inv_eq_one,
        OnePoint.crossRatioSphere_eq_zero_iff, OnePoint.crossRatioSphere_eq_one_iff]
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq] at h ⊢
      tauto
    rcases h01 with h01 | h01
    · rw [h01, preBlochSymbol_zero]
    · rw [h01, preBlochSymbol_one]
  -- Either a bracket in the coefficient vanishes, or `c = d` and the argument is `0` or `1`.
  have hself (p : ℙ F (Fin 2 → F)) : (of ![p.rep, p.rep]).det = 0 := by
    simp [det_fin_two, mul_comm]
  have hdiv (p q r : ℙ F (Fin 2 → F)) : preBlochSymbol ((of ![r.rep, p.rep]).det *
      (of ![r.rep, q.rep]).det / ((of ![r.rep, q.rep]).det * (of ![r.rep, p.rep]).det)) = 0 := by
    rw [mul_comm ((of ![r.rep, q.rep]).det)]
    rcases eq_or_ne ((of ![r.rep, p.rep]).det * (of ![r.rep, q.rep]).det) 0 with h | h
    · rw [h, div_zero, preBlochSymbol_zero]
    · rw [div_self h, preBlochSymbol_one]
  rw [hrhs, refinedCrossRatio, map_smulₛₗ, refinedPreBloch.forget_refinedPreBlochSymbol]
  simp only [not_and_or, not_not] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [hself, hdiv, unitSquareClass_of_not_isUnit]

/-! ### The five-term relation -/

/-- **The faces of `(0, ∞, 1, x, y)`.** For `x` and `y` nonzero, the alternating sum of the refined
cross-ratios of the faces `(∞, 1, x, y)`, `(0, 1, x, y)`, `(0, ∞, x, y)`, `(0, ∞, 1, y)`
and `(0, ∞, 1, x)` is the left side of the refined five-term relation at `(x, y)`
(`TauCeti.refinedPreBlochSymbol_fiveTerm`). The square class `⟨x (1 - x)⟩` of the second face is
`⟨x⁻¹ - 1⟩`. -/
theorem refinedCrossRatio_faces_zero_infty_one {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    refinedCrossRatio (mk F ![0, 1] (by simp)) (mk F ![1, 1] (by simp)) (mk F ![1, x] (by simp))
          (mk F ![1, y] (by simp)) -
        refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![1, 1] (by simp))
          (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp)) +
        refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![0, 1] (by simp))
          (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp)) -
        refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![0, 1] (by simp))
          (mk F ![1, 1] (by simp)) (mk F ![1, y] (by simp)) +
        refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![0, 1] (by simp))
          (mk F ![1, 1] (by simp)) (mk F ![1, x] (by simp)) =
      refinedPreBlochSymbol x - refinedPreBlochSymbol y +
        unitSquareClass F x • refinedPreBlochSymbol (y * x⁻¹ʳ) -
        unitSquareClass F (x⁻¹ʳ - 1) • refinedPreBlochSymbol ((1 - x⁻¹ʳ) * (1 - y⁻¹ʳ)⁻¹ʳ) +
        unitSquareClass F (1 - x) • refinedPreBlochSymbol ((1 - x) * (1 - y)⁻¹ʳ) := by
  have h₀ : refinedCrossRatio (mk F ![0, 1] (by simp)) (mk F ![1, 1] (by simp))
      (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp)) =
        unitSquareClass F (1 - x) • refinedPreBlochSymbol ((1 - x) * (1 - y)⁻¹ʳ) := by
    rw [refinedCrossRatio_mk, Ring.inverse_eq_inv']
    congr 2
    · simp [det_fin_two]
    · simp [det_fin_two, div_eq_mul_inv]
  have h₁ : refinedCrossRatio (mk F ![1, 0] (by simp)) (mk F ![1, 1] (by simp))
      (mk F ![1, x] (by simp)) (mk F ![1, y] (by simp)) =
        unitSquareClass F (x⁻¹ʳ - 1) • refinedPreBlochSymbol ((1 - x⁻¹ʳ) * (1 - y⁻¹ʳ)⁻¹ʳ) := by
    rw [refinedCrossRatio_mk, Ring.inverse_eq_inv']
    congr 1
    · refine unitSquareClass_eq_of_eq_mul_self_mul hx ?_
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
      field_simp
      ring
    · congr 1
      -- At `y = 1` both arguments are quotients by zero.
      rcases eq_or_ne y 1 with rfl | hy1
      · simp [det_fin_two]
      have hy1' : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
      simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
      field_simp
      ring
  rw [h₀, h₁, refinedCrossRatio_zero_infty, refinedCrossRatio_zero_infty_one,
    refinedCrossRatio_zero_infty_one, div_eq_mul_inv, Ring.inverse_eq_inv']
  abel

/-- **The refined five-term relation of configurations.** For five pairwise distinct points
`s₀, …, s₄` of the projective line, the alternating sum over `i` of the refined cross-ratios of the
faces obtained by deleting `sᵢ` vanishes in `RP(F)`. -/
theorem refinedCrossRatio_fiveTerm {s : Fin 5 → ℙ F (Fin 2 → F)} (hs : Injective s) :
    refinedCrossRatio (s 1) (s 2) (s 3) (s 4) - refinedCrossRatio (s 0) (s 2) (s 3) (s 4) +
        refinedCrossRatio (s 0) (s 1) (s 3) (s 4) - refinedCrossRatio (s 0) (s 1) (s 2) (s 4) +
        refinedCrossRatio (s 0) (s 1) (s 2) (s 3) = 0 := by
  -- Move the configuration to `(0, ∞, 1, x, y)`, which multiplies every face by the same square
  -- class, and use the refined relation at `(x, y)`.
  obtain ⟨g, h0, h1, h2⟩ := exists_smul_eq_zero_infty_one_of_injective hs 0 1 2
  have hne {i j : Fin 5} (hij : i ≠ j) : g • s i ≠ g • s j :=
    (MulAction.injective g).ne (hs.ne hij)
  obtain ⟨x, h3⟩ := exists_eq_mk_one_of_ne (by rw [← h1]; exact hne (by decide : (3 : Fin 5) ≠ 1))
  obtain ⟨y, h4⟩ := exists_eq_mk_one_of_ne (by rw [← h1]; exact hne (by decide : (4 : Fin 5) ≠ 1))
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hne (by decide : (3 : Fin 5) ≠ 0) (h3.trans h0.symm)
  have hx1 : x ≠ 1 := by
    rintro rfl
    exact hne (by decide : (3 : Fin 5) ≠ 2) (h3.trans h2.symm)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hne (by decide : (4 : Fin 5) ≠ 0) (h4.trans h0.symm)
  have hy1 : y ≠ 1 := by
    rintro rfl
    exact hne (by decide : (4 : Fin 5) ≠ 2) (h4.trans h2.symm)
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (by decide : (3 : Fin 5) ≠ 4) (h3.trans h4.symm)
  have hg : (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hface (i j k l : Fin 5) : refinedCrossRatio (s i) (s j) (s k) (s l) =
      unitSquareClass F (g : Matrix (Fin 2) (Fin 2) F).det •
        refinedCrossRatio (g • s i) (g • s j) (g • s k) (g • s l) := by
    rw [refinedCrossRatio_smul, smul_smul, ← map_mul,
      unitSquareClass_eq_of_eq_mul_self_mul hg (mul_one _).symm, map_one, one_smul]
  rw [hface 1 2 3 4, hface 0 2 3 4, hface 0 1 3 4, hface 0 1 2 4, hface 0 1 2 3, ← smul_sub,
    ← smul_add, ← smul_sub, ← smul_add, h0, h1, h2, h3, h4,
    refinedCrossRatio_faces_zero_infty_one hx0 hy0,
    refinedPreBlochSymbol_fiveTerm (isFiveTermAdmissible_iff_ne.2 ⟨hx0, hx1, hy0, hy1, hxy⟩),
    smul_zero]

/-! ### Change of field -/

/-- **Change of field.** A homomorphism of fields `f : F →+* K` carries the refined cross-ratio of
four points to the refined cross-ratio of their images: it carries brackets of representatives to
brackets and square classes to square classes. -/
theorem refinedCrossRatio_mapProjective {K : Type*} [Field K] (f : F →+* K)
    (a b c d : ℙ F (Fin 2 → F)) :
    refinedCrossRatio (f.mapProjective a) (f.mapProjective b) (f.mapProjective c)
        (f.mapProjective d) = refinedPreBloch.map f (refinedCrossRatio a b c d) := by
  induction a using ind with | h v₀ hv₀ => ?_
  induction b using ind with | h v₁ hv₁ => ?_
  induction c using ind with | h v₂ hv₂ => ?_
  induction d using ind with | h v₃ hv₃ => ?_
  have hdet (v w : Fin 2 → F) : (of ![f ∘ v, f ∘ w]).det = f (of ![v, w]).det := by
    simp [det_fin_two]
  simp only [RingHom.mapProjective_mk, refinedCrossRatio_mk, hdet, map_smulₛₗ,
    refinedPreBloch.map_refinedPreBlochSymbol_of_isLocalHom, map_unitSquareClass_of_isLocalHom,
    map_neg, map_mul, map_div₀]

end TauCeti
