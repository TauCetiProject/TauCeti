/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpecialLinear
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Sharp triple transitivity of Möbius transformations

The Möbius transformations of the projective line `OnePoint K` over a field `K` act sharply
triply transitively: for any three pairwise distinct points `x`, `y`, `z` there is exactly one
element of `PGL(2, K)` carrying `0`, `1`, `∞` to `x`, `y`, `z`. Existence follows from the
2-transitivity of `GL(2, K)` (`OnePoint.instIsMultiplyPretransitiveGL`) followed by a dilation,
and uniqueness from the fact that a matrix fixing `0`, `1` and `∞` is scalar
(`TauCeti.mem_center_of_smul_zero_one_infty_eq_self`).

The same holds for `PSL(2, K)` when every unit of `K` is a square, in particular over an
algebraically closed field such as `ℂ`: there the inclusion `PSL(2, K) → PGL(2, K)` is bijective
and compatible with the actions (`Matrix.ProjectiveSpecialLinearGroup.toPGL_smul`). Without
square roots this fails: over `ℝ`, `PSL(2, ℝ)` preserves the cyclic order of the real projective
line.

For the Riemann sphere `OnePoint ℂ`, this identifies `PSL(2, ℂ)` with the ordered triples of
distinct points, which is how the automorphisms of a genus-zero domain are normalized by fixing
`(0, 1, ∞)`.

## Main definitions

* `OnePoint.zeroOneInftyTriple`: the ordered triple `(0, 1, ∞)` of distinct points.

## Main results

* `OnePoint.exists_smul_zero_one_infty_eq`: some element of `GL(2, K)` carries `0`, `1`, `∞` to
  any three pairwise distinct points.
* `OnePoint.existsUnique_pgl_smul_zero_one_infty_eq`: exactly one element of `PGL(2, K)` does.
* `OnePoint.exists_pgl_smul_eq_zero_one_infty`: conversely, some element of `PGL(2, K)` carries
  three pairwise distinct points to `0`, `1`, `∞`.
* `OnePoint.instIsMultiplyPretransitivePGL`: `PGL(2, K)` acts 3-transitively on `OnePoint K`.
* `OnePoint.existsUnique_psl_smul_zero_one_infty_eq_of_roots` and
  `OnePoint.existsUnique_psl_smul_zero_one_infty_eq`: exactly one element of `PSL(2, K)` carries
  `0`, `1`, `∞` to three pairwise distinct points, when every unit of `K` is a square and when `K`
  is algebraically closed.
* `OnePoint.existsUnique_psl_smul_zeroOneInftyTriple_eq` and
  `OnePoint.existsUnique_psl_smul_eq_of_injective`: over an algebraically closed field, exactly
  one element of `PSL(2, K)` carries the ordered triple `(0, 1, ∞)`, or any ordered triple of
  distinct points, to a given ordered triple of distinct points.
* `OnePoint.instIsMultiplyPretransitivePSL` and `OnePoint.instIsPretransitivePSL`: over an
  algebraically closed field, `PSL(2, K)` acts 3-transitively, hence transitively, on
  `OnePoint K`.

## References

* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91,
  Springer, 1983, Theorem 3.2.2.
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §2.
-/

public section

open Function
open scoped MatrixGroups

namespace OnePoint

open Matrix

variable {K : Type*} [Field K]

variable (K) in
/-- The ordered triple `(0, 1, ∞)` of distinct points of the projective line. -/
def zeroOneInftyTriple : {p : Fin 3 → OnePoint K // Injective p} :=
  ⟨![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The points of the ordered triple `(0, 1, ∞)`. -/
@[simp]
theorem coe_zeroOneInftyTriple :
    ((zeroOneInftyTriple K : {p : Fin 3 → OnePoint K // Injective p}) : Fin 3 → OnePoint K) =
      ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞] :=
  (rfl)

variable [DecidableEq K]

/-- **`GL(2, K)` carries `0`, `1`, `∞` to any three pairwise distinct points** of the projective
line. -/
theorem exists_smul_zero_one_infty_eq {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = x ∧ g • ((1 : K) : OnePoint K) = y ∧
      g • (∞ : OnePoint K) = z := by
  -- Move `0` and `∞` to `x` and `z` by 2-transitivity; the preimage of `y` is then a nonzero
  -- affine point `c`, and the dilation `w ↦ c * w`, which fixes `0` and `∞`, moves `1` to it.
  obtain ⟨g, hg0, hginf⟩ := MulAction.is_two_pretransitive_iff.mp instIsMultiplyPretransitiveGL
    (coe_ne_infty (0 : K)) hxz
  -- The preimage `g⁻¹ • y` of `y` is neither `0` nor `∞`.
  obtain ⟨c, hc⟩ : ∃ c : K, ((c : K) : OnePoint K) = g⁻¹ • y := by
    induction h : g⁻¹ • y using OnePoint.rec with
    | infty => exact absurd (by rw [← hginf, ← h, smul_inv_smul]) hyz
    | coe c => exact ⟨c, rfl⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hxy (by rw [← hg0, hc, smul_inv_smul])
  refine ⟨g * GeneralLinearGroup.mkOfDetNeZero !![c, 0; 0, 1] (by simpa using hc0), ?_, ?_, ?_⟩
  · rw [mul_smul, smul_some_eq_ite]
    simpa [GeneralLinearGroup.mkOfDetNeZero] using hg0
  · rw [mul_smul, smul_some_eq_ite]
    simp [GeneralLinearGroup.mkOfDetNeZero, hc]
  · rw [mul_smul, smul_infty_eq_self_iff.mpr (by simp [GeneralLinearGroup.mkOfDetNeZero]), hginf]

/-- **Sharp triple transitivity of `PGL(2, K)`.** Exactly one Möbius transformation carries `0`,
`1`, `∞` to three given pairwise distinct points of the projective line. -/
theorem existsUnique_pgl_smul_zero_one_infty_eq {x y z : OnePoint K} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃! g : PGL(2, K), g • ((0 : K) : OnePoint K) = x ∧ g • ((1 : K) : OnePoint K) = y ∧
      g • (∞ : OnePoint K) = z := by
  obtain ⟨g, hg⟩ := exists_smul_zero_one_infty_eq hxy hxz hyz
  refine ⟨ProjGenLinGroup.mk g, by simpa using hg, ?_⟩
  rintro g' ⟨h0, h1, hinf⟩
  obtain ⟨g', rfl⟩ := ProjGenLinGroup.mk_surjective g'
  simp only [pglMk_smul] at h0 h1 hinf
  -- `g⁻¹ * g'` fixes `0`, `1` and `∞`, so it is central.
  have hfix (w : OnePoint K) (hw : g' • w = g • w) : (g⁻¹ * g') • w = w := by
    rw [mul_smul, hw, inv_smul_smul]
  have hcentre := TauCeti.mem_center_of_smul_zero_one_infty_eq_self (hfix _ (h0.trans hg.1.symm))
    (hfix _ (h1.trans hg.2.1.symm)) (hfix _ (hinf.trans hg.2.2.symm))
  rw [← ProjGenLinGroup.mk_eq_one, map_mul, map_inv, inv_mul_eq_one] at hcentre
  exact hcentre.symm

/-- Three pairwise distinct points of the projective line are carried to `0`, `1`, `∞` by some
element of `PGL(2, K)`: the inverse of the transformation carrying `0`, `1`, `∞` to them. -/
theorem exists_pgl_smul_eq_zero_one_infty {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    ∃ g : PGL(2, K), g • x = (0 : K) ∧ g • y = (1 : K) ∧ g • z = ∞ := by
  obtain ⟨g, h0, h1, hinf⟩ := (existsUnique_pgl_smul_zero_one_infty_eq hxy hxz hyz).exists
  exact ⟨g⁻¹, by rw [← h0, inv_smul_smul], by rw [← h1, inv_smul_smul],
    by rw [← hinf, inv_smul_smul]⟩

/-- Points carried to `0`, `1`, `∞` by a Möbius transformation are pairwise distinct. -/
theorem pairwise_ne_of_smul_eq_zero_one_infty {x y z : OnePoint K} {g : PGL(2, K)}
    (hx : g • x = (0 : K)) (hy : g • y = (1 : K)) (hz : g • z = ∞) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · simp [hx] at hy
  · simp [hx] at hz
  · simp [hy] at hz

/-- **`PGL(2, K)` acts 3-transitively on the projective line**: any ordered triple of distinct
points is carried to any other by some Möbius transformation. -/
instance instIsMultiplyPretransitivePGL :
    MulAction.IsMultiplyPretransitive PGL(2, K) (OnePoint K) 3 where
  exists_smul_eq a b := by
    -- Both triples are images of `(0, 1, ∞)`.
    have key (e : Fin 3 ↪ OnePoint K) : ∃ g : PGL(2, K), g • ((0 : K) : OnePoint K) = e 0 ∧
        g • ((1 : K) : OnePoint K) = e 1 ∧ g • (∞ : OnePoint K) = e 2 :=
      (existsUnique_pgl_smul_zero_one_infty_eq (e.injective.ne (by decide))
        (e.injective.ne (by decide)) (e.injective.ne (by decide))).exists
    obtain ⟨g, ha⟩ := key a
    obtain ⟨h, hb⟩ := key b
    refine ⟨h * g⁻¹, Function.Embedding.ext fun i ↦ ?_⟩
    rw [smul_apply, mul_smul]
    fin_cases i
    · simp [← ha.1, hb.1]
    · simp [← ha.2.1, hb.2.1]
    · simp [← ha.2.2, hb.2.2]

/-- If every invertible matrix is a determinant-one matrix times a scalar matrix, `PSL(2, K)`
acts sharply triply transitively on the projective line. -/
private theorem existsUnique_psl_smul_zero_one_infty_eq_of_factor
    (hK : ∀ g : GL (Fin 2) K, ∃ (s : SL(2, K)) (u : Kˣ),
      SpecialLinearGroup.toGL s * GeneralLinearGroup.scalar (Fin 2) u = g)
    {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃! g : PSL(2, K), g • ((0 : K) : OnePoint K) = x ∧ g • ((1 : K) : OnePoint K) = y ∧
      g • (∞ : OnePoint K) = z := by
  obtain ⟨g, hg⟩ := exists_smul_zero_one_infty_eq hxy hxz hyz
  obtain ⟨s, u, rfl⟩ := hK g
  refine ⟨s, by simpa [mul_smul] using hg, fun g' hg' ↦ ?_⟩
  refine ProjectiveSpecialLinearGroup.toPGL_injective
    ((existsUnique_pgl_smul_zero_one_infty_eq hxy hxz hyz).unique ?_ ?_)
  · simpa only [ProjectiveSpecialLinearGroup.toPGL_smul] using hg'
  · simpa [mul_smul] using hg

/-- **Sharp triple transitivity of `PSL(2, K)` when units are squares.** If every unit of `K` is
a square, exactly one element of `PSL(2, K)` carries `0`, `1`, `∞` to three given pairwise
distinct points of the projective line. -/
theorem existsUnique_psl_smul_zero_one_infty_eq_of_roots
    (hK : ∀ r : Kˣ, ∃ k : Kˣ, k ^ 2 = r) {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    ∃! g : PSL(2, K), g • ((0 : K) : OnePoint K) = x ∧ g • ((1 : K) : OnePoint K) = y ∧
      g • (∞ : OnePoint K) = z :=
  existsUnique_psl_smul_zero_one_infty_eq_of_factor
    (fun g ↦ GeneralLinearGroup.exists_toGL_mul_scalar_eq_of_roots g (by simpa using hK))
    hxy hxz hyz

/-- **Sharp triple transitivity of `PSL(2, K)` over an algebraically closed field.** Exactly one
element of `PSL(2, K)` carries `0`, `1`, `∞` to three given pairwise distinct points of the
projective line. For `K = ℂ` these are the automorphisms of the Riemann sphere normalized at
`(0, 1, ∞)`. -/
theorem existsUnique_psl_smul_zero_one_infty_eq [IsAlgClosed K] {x y z : OnePoint K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃! g : PSL(2, K), g • ((0 : K) : OnePoint K) = x ∧ g • ((1 : K) : OnePoint K) = y ∧
      g • (∞ : OnePoint K) = z :=
  existsUnique_psl_smul_zero_one_infty_eq_of_factor
    GeneralLinearGroup.exists_toGL_mul_scalar_eq hxy hxz hyz

/-- **Sharp triple transitivity of `PSL(2, K)` on ordered triples.** Over an algebraically closed
field, exactly one element of `PSL(2, K)` carries the ordered triple `(0, 1, ∞)` to a given ordered
triple of distinct points of the projective line. -/
theorem existsUnique_psl_smul_zeroOneInftyTriple_eq [IsAlgClosed K] {p : Fin 3 → OnePoint K}
    (hp : Injective p) :
    ∃! g : PSL(2, K), g • (zeroOneInftyTriple K : Fin 3 → OnePoint K) = p := by
  obtain ⟨g, hg, hu⟩ := existsUnique_psl_smul_zero_one_infty_eq
    (hp.ne (by decide : (0 : Fin 3) ≠ 1)) (hp.ne (by decide : (0 : Fin 3) ≠ 2))
    (hp.ne (by decide : (1 : Fin 3) ≠ 2))
  -- An equality of triples is the equality of their three points.
  have key (h : PSL(2, K)) : h • (zeroOneInftyTriple K : Fin 3 → OnePoint K) = p ↔
      h • ((0 : K) : OnePoint K) = p 0 ∧ h • ((1 : K) : OnePoint K) = p 1 ∧
        h • (∞ : OnePoint K) = p 2 := by
    rw [funext_iff]
    refine ⟨fun hh ↦ ⟨by simpa using hh 0, by simpa using hh 1, by simpa using hh 2⟩, ?_⟩
    rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> simpa
  exact ⟨g, (key g).2 hg, fun h hh ↦ hu h ((key h).1 hh)⟩

/-- **`PSL(2, K)` acts simply transitively on ordered triples of distinct points.** Over an
algebraically closed field, exactly one element of `PSL(2, K)` carries a given ordered triple of
distinct points of the projective line to another. -/
theorem existsUnique_psl_smul_eq_of_injective [IsAlgClosed K] {b p : Fin 3 → OnePoint K}
    (hb : Injective b) (hp : Injective p) : ∃! g : PSL(2, K), g • b = p := by
  obtain ⟨k, hk, -⟩ := existsUnique_psl_smul_zeroOneInftyTriple_eq hb
  obtain ⟨l, hl, hu⟩ := existsUnique_psl_smul_zeroOneInftyTriple_eq hp
  refine ExistsUnique.intro (l * k⁻¹) ?_ fun g hg ↦ ?_
  · rw [mul_smul, ← hk, inv_smul_smul, hl]
  · rw [eq_mul_inv_iff_mul_eq]
    exact hu (g * k) (by simp only [mul_smul, hk, hg])

/-- **`PSL(2, K)` acts 3-transitively on the projective line** over an algebraically closed field:
any ordered triple of distinct points is carried to any other by some element of `PSL(2, K)`. -/
instance instIsMultiplyPretransitivePSL [IsAlgClosed K] :
    MulAction.IsMultiplyPretransitive PSL(2, K) (OnePoint K) 3 where
  exists_smul_eq a b := by
    obtain ⟨g, hg, -⟩ := existsUnique_psl_smul_eq_of_injective a.injective b.injective
    exact ⟨g, Function.Embedding.ext fun i ↦ congrFun hg i⟩

/-- **`PSL(2, K)` acts transitively on the projective line** over an algebraically closed field. -/
instance instIsPretransitivePSL [IsAlgClosed K] :
    MulAction.IsPretransitive PSL(2, K) (OnePoint K) :=
  MulAction.is_one_pretransitive_iff.1 <|
    MulAction.isMultiplyPretransitive_of_le' (n := 3) (by norm_num) (by simp)

end OnePoint
