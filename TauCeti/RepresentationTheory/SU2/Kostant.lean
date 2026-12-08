/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.RepresentationTheory.SU2.CoadjointOrbit
public import TauCeti.RepresentationTheory.SU2.InvariantAxis

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Kostant's convexity theorem for the coadjoint orbits of `SU(2)`

Let `T = {diag(z, z⁻¹)}` be the maximal torus of `SU(2)` (`TauCeti.SU2.torus`), with Weyl group
`N(T) / T` of order two. Its Lie algebra `𝔱` is the line spanned by the generator
`H = -iσ₃/2 = suTwoEquiv e₃` (`TauCeti.coe_lieExp_smul_suTwoEquiv_single_two`), so the
restriction of a covector `ν ∈ 𝔰𝔲(2)*` to `𝔱` is recorded by the number `ν(H)`. In the
dot-product coordinates `ν_p(suTwoEquiv x) = p ⬝ᵥ x` of `TauCeti.suTwoDualEquiv`, this number is
the third coordinate `p₂` of `p`, and the coadjoint orbit through `ν_m` is the sphere of radius
`r = √(m ⬝ᵥ m)` (`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv`). This file computes how
these orbits sit over `𝔱*`, the basic test case of the convexity theorems for compact Lie groups.

* **The torus projection is an interval.** The projection of the coadjoint orbit through `ν_m`
  to `𝔱*` is the interval `[-r, r]`
  (`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_apply_suTwoEquiv_single_two`): the
  image of a sphere under a coordinate function.
* **`𝔱*` inside `𝔰𝔲(2)*`.** The covectors fixed by every element of `T` are exactly the `ν_(c e₃)`,
  `c ∈ ℝ` (`TauCeti.SU2.forall_mem_torus_coadjointRepresentation_suTwoDualEquiv_eq_iff`). This is
  the embedding of `𝔱*` into `𝔰𝔲(2)*` as the `T`-fixed covectors.
* **Kostant's theorem.** The normalizer `N(T)` moves `ν_(c e₃)` to `ν_(± c e₃)`, so the Weyl orbit
  of the restriction `c` is `{c, -c}`
  (`TauCeti.SU2.image_normalizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply`), and
  the projection of the coadjoint orbit through `ν_(c e₃)` is the convex hull of this Weyl orbit,
  the segment `[-c, c]`
  (`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply_eq_convexHull`).
* **The orbit itself is not convex.** Every coadjoint orbit is symmetric under `ν ↦ -ν`
  (`TauCeti.SU2.neg_mem_range_coadjointRepresentation`), so the midpoint of `ν` and `-ν`, the
  origin, would lie on a convex orbit; but `0` lies on the orbit of `0` alone. So a nonzero
  coadjoint orbit is not convex (`TauCeti.SU2.not_convex_range_coadjointRepresentation`): only its
  projection to `𝔱*` is.
* **One point in the chamber.** The closed half-line `{ν_(c e₃) | c ≥ 0}` is a closed Weyl chamber
  of `𝔱*`, since the Weyl group acts on `𝔱*` by `-1`. Each coadjoint orbit meets it in exactly one
  point, `ν_(r e₃)`
  (`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_inter_image_Ici`): the coadjoint
  orbits are classified by their radius `r ≥ 0`.

Kostant's theorem for an arbitrary compact connected Lie group, stated for the native Lie algebra
of left-invariant derivations, is
`TauCeti.Lie.range_domRestrict_coadjointRepresentation_eq_convexHull`; here `SU(2)` is the
matrix group, with the Lie algebra `SU2.lieAlgebra` of trace-free skew-Hermitian matrices, and the
statements are computed directly in the coordinates above.

## Main results

* `TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_apply_suTwoEquiv_single_two`: the
  projection of a coadjoint orbit to `𝔱*` is the interval `[-r, r]`.
* `TauCeti.SU2.forall_mem_torus_coadjointRepresentation_suTwoDualEquiv_eq_iff`: the `T`-fixed
  covectors are the `ν_(c e₃)`.
* `TauCeti.SU2.image_normalizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply`:
  the Weyl orbit of `c ∈ 𝔱*` is `{c, -c}`.
* `TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply_eq_convexHull`:
  **Kostant's convexity theorem for `SU(2)`**.
* `TauCeti.SU2.not_convex_range_coadjointRepresentation`: a nonzero coadjoint orbit is not convex.
* `TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_inter_image_Ici`: a coadjoint orbit
  meets the closed Weyl chamber in one point.

## References

* B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Annales scientifiques
  de l'École Normale Supérieure 6 (1973), 413–455.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1 (convexity of torus moment maps, applied to a coadjoint orbit).
-/

public section

open Matrix Module Set
open scoped Manifold Matrix.Norms.Operator

noncomputable section

-- Select the matrix topology underlying the operator norm used for the general linear Lie group,
-- for which the Lie algebra of `SU(2)` carries the topology of its adjoint representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

namespace TauCeti.SU2

/-! ### The projection to the torus -/

/-- **The projection of a coadjoint orbit of `SU(2)` to `𝔱*` is an interval**: the values at the
torus generator `H = -iσ₃/2` of the covectors on the coadjoint orbit through `ν_m` fill the
interval `[-r, r]`, `r = √(m ⬝ᵥ m)`. In dot-product coordinates the orbit is the sphere of radius
`r` and the value at `H` is the third coordinate. -/
theorem range_coadjointRepresentation_suTwoDualEquiv_apply_suTwoEquiv_single_two
    (m : Fin 3 → ℝ) :
    range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv m) (suTwoEquiv (Pi.single 2 1))) =
      Icc (-√(m ⬝ᵥ m)) √(m ⬝ᵥ m) := by
  have hm := dotProduct_self_nonneg m
  have hrange : range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv m)
      (suTwoEquiv (Pi.single 2 1))) = (fun p : Fin 3 → ℝ ↦ p 2) '' {p | p ⬝ᵥ p = m ⬝ᵥ m} := by
    rw [range_comp' (fun ν : Dual ℝ lieAlgebra ↦ ν (suTwoEquiv (Pi.single 2 1))),
      range_coadjointRepresentation_suTwoDualEquiv, image_image]
    simp
  rw [hrange]
  ext t
  simp only [mem_image, mem_ofPred_eq, mem_Icc]
  constructor
  · -- The third coordinate of a vector of length `r` is at most `r` in absolute value.
    rintro ⟨p, hp, rfl⟩
    refine abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hm, ← hp]
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  · -- The vector `(√(r² - t²), 0, t)` has length `r` and third coordinate `t`.
    rintro ⟨h₁, h₂⟩
    have ht : t ^ 2 ≤ m ⬝ᵥ m := by
      rw [← Real.sq_sqrt hm]
      exact sq_le_sq' h₁ h₂
    refine ⟨![√(m ⬝ᵥ m - t ^ 2), 0, t], ?_, rfl⟩
    simp only [cons_dotProduct_cons, dotProduct_of_isEmpty,
      Real.mul_self_sqrt (sub_nonneg.2 ht)]
    ring

/-! ### The torus-fixed covectors -/

/-- **The torus-fixed covectors of `𝔰𝔲(2)*` are the multiples of `ν_(e₃)`**: `ν_p` is fixed by the
coadjoint action of every element of the maximal torus `T` exactly when `p` lies on the axis
`ℝ e₃`. This identifies `𝔱*` with the `T`-fixed covectors. -/
theorem forall_mem_torus_coadjointRepresentation_suTwoDualEquiv_eq_iff {p : Fin 3 → ℝ} :
    (∀ t ∈ torus, coadjointRepresentation t (suTwoDualEquiv p) = suTwoDualEquiv p) ↔
      ∃ c : ℝ, p = c • Pi.single 2 1 := by
  constructor
  · intro h
    -- The torus element `diag (z, z⁻¹)` with `z² = i` rotates by a quarter turn about `e₃`.
    have hz : ((Circle.exp (Real.pi / 4) : ℂ) ^ 2) = Complex.I := by
      rw [Circle.coe_exp, sq, ← Complex.exp_add]
      convert Complex.exp_pi_div_two_mul_I using 2
      push_cast
      ring
    have hp := h _ (torusHom_mem_torus (Circle.exp (Real.pi / 4)))
    rw [coadjointRepresentation_suTwoDualEquiv, suTwoDualEquiv.injective.eq_iff,
      coe_toSO3_torusHom, hz] at hp
    have h0 := congrFun hp 0
    have h1 := congrFun hp 1
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Complex.I_re, Complex.I_im] at h0 h1
    simp at h0 h1
    refine ⟨p 2, funext fun i ↦ ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨c, rfl⟩ t ht
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [← stabilizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two hc] at ht
      exact ht

/-! ### Kostant's theorem -/

/-- **The Weyl orbit of `c ∈ 𝔱*` is `{c, -c}`**: the elements of the normalizer `N(T)` of the
maximal torus move `ν_(c e₃)` to covectors whose value at the torus generator `H = -iσ₃/2` is `c`
(on `T`) or `-c` (on the other coset `w T`). -/
theorem image_normalizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply (c : ℝ) :
    (fun n ↦ coadjointRepresentation n (suTwoDualEquiv (c • Pi.single 2 1))
        (suTwoEquiv (Pi.single 2 1))) '' (Subgroup.normalizer (torus : Set SU2) : Set SU2) =
      {c, -c} := by
  ext a
  simp only [mem_image, SetLike.mem_coe, mem_insert_iff, mem_singleton_iff,
    coadjointRepresentation_suTwoDualEquiv, suTwoDualEquiv_apply_suTwoEquiv, mulVec_smul,
    dotProduct_single_one, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rcases mem_normalizer_torus_iff_toSO3_mulVec_single_two.1 hn with h | h <;> rw [h] <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, by simp⟩
    · exact ⟨weylElement, weylElement_mem_normalizer, by
        rw [toSO3_weylElement_mulVec_single_two]
        simp⟩

/-- **Kostant's convexity theorem for `SU(2)`**: the projection to `𝔱*` of the coadjoint orbit
through `ν_(c e₃) ∈ 𝔱*` is the convex hull of the Weyl orbit of `c`, the segment `[-c, c]`. Here
covectors are projected to `𝔱*` by their value at the torus generator `H = -iσ₃/2`. -/
theorem range_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply_eq_convexHull
    (c : ℝ) :
    range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv (c • Pi.single 2 1))
        (suTwoEquiv (Pi.single 2 1))) =
      convexHull ℝ ((fun n ↦ coadjointRepresentation n (suTwoDualEquiv (c • Pi.single 2 1))
        (suTwoEquiv (Pi.single 2 1))) '' (Subgroup.normalizer (torus : Set SU2) : Set SU2)) := by
  rw [range_coadjointRepresentation_suTwoDualEquiv_apply_suTwoEquiv_single_two,
    image_normalizer_coadjointRepresentation_suTwoDualEquiv_smul_single_two_apply, convexHull_pair,
    segment_eq_uIcc, dotProduct_smul, smul_dotProduct, dotProduct_single_one]
  simp only [Pi.single_eq_same, mul_one, smul_eq_mul, ← sq, Real.sqrt_sq_eq_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, uIcc_of_ge (by linarith)]
  · rw [abs_of_nonpos hc, neg_neg, uIcc_of_le (by linarith)]

/-! ### The orbit and the chamber -/

/-- **The coadjoint orbits of `SU(2)` are symmetric**: `-ν` lies on the coadjoint orbit through `ν`,
since the antipode of a point of a sphere about the origin lies on the same sphere. -/
theorem neg_mem_range_coadjointRepresentation (ν : Dual ℝ lieAlgebra) :
    -ν ∈ range (fun g ↦ coadjointRepresentation g ν) := by
  obtain ⟨m, rfl⟩ := suTwoDualEquiv.surjective ν
  rw [← map_neg, suTwoDualEquiv_mem_range_coadjointRepresentation_iff, neg_dotProduct,
    dotProduct_neg, neg_neg]

/-- **A nonzero coadjoint orbit of `SU(2)` is not convex**: it contains `ν` and `-ν` but not their
midpoint `0`. By contrast its projection to `𝔱*` is convex
(`TauCeti.SU2.range_coadjointRepresentation_suTwoDualEquiv_apply_suTwoEquiv_single_two`). -/
theorem not_convex_range_coadjointRepresentation {ν : Dual ℝ lieAlgebra} (hν : ν ≠ 0) :
    ¬Convex ℝ (range fun g ↦ coadjointRepresentation g ν) := by
  intro h
  obtain ⟨g, hg⟩ := h (mem_range_self 1) (neg_mem_range_coadjointRepresentation ν)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [map_one, one_apply_eq_self, smul_neg, add_neg_cancel] at hg
  refine hν ?_
  -- The covector `Ad*_g ν` vanishes, and `Ad*_g` is invertible.
  rw [← Representation.inv_self_apply coadjointRepresentation g ν, hg, map_zero]

/-- **A coadjoint orbit of `SU(2)` meets the closed Weyl chamber in one point**: the only covector
`ν_(c e₃)` with `c ≥ 0` on the coadjoint orbit through `ν_m` is `ν_(r e₃)`, `r = √(m ⬝ᵥ m)`. -/
theorem range_coadjointRepresentation_suTwoDualEquiv_inter_image_Ici (m : Fin 3 → ℝ) :
    range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv m)) ∩
        (fun c : ℝ ↦ suTwoDualEquiv (c • Pi.single 2 1)) '' Ici 0 =
      {suTwoDualEquiv (√(m ⬝ᵥ m) • Pi.single 2 1)} := by
  have hm := dotProduct_self_nonneg m
  -- `ν_(c e₃)` lies on the orbit exactly when `c² = m ⬝ᵥ m`.
  have key (c : ℝ) : suTwoDualEquiv (c • Pi.single 2 1) ∈
      range (fun g ↦ coadjointRepresentation g (suTwoDualEquiv m)) ↔ c ^ 2 = m ⬝ᵥ m := by
    rw [suTwoDualEquiv_mem_range_coadjointRepresentation_iff, dotProduct_smul, smul_dotProduct,
      dotProduct_single_one]
    simp [sq]
  ext ν
  simp only [mem_inter_iff, mem_image, mem_Ici, mem_singleton_iff]
  constructor
  · rintro ⟨hν, c, hc, rfl⟩
    rw [key] at hν
    rw [← hν, Real.sqrt_sq hc]
  · rintro rfl
    exact ⟨(key _).2 (Real.sq_sqrt hm), _, Real.sqrt_nonneg _, rfl⟩

end TauCeti.SU2
