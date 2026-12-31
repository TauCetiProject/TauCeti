/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
-- `NontriviallyNormedField` occurs in `Matrix.GeneralLinearGroup.dense_setOf_add_ne_zero`.
public import Mathlib.Analysis.Normed.Field.Basic
-- `Matrix.ProjGenLinGroup.mulActionOfGL` descends the `GL₂` action to `PGL₂` below, and
-- `PGL(2, K)` occurs in the statements.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
-- `sl2zToPSL2R` occurs in `TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff`.
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
-- `IsAlgClosed` occurs in `Matrix.ProjectiveSpecialLinearGroup.exists_smul_eq_self`.
public import Mathlib.FieldTheory.IsAlgClosed.Basic
-- `Matrix.SpecialLinearGroup.mapGL_neg_one` proves `OnePoint.mapGL_neg_one_smul`.
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL

/-!
# Möbius transformations of the projective line

Mathlib's `OnePoint.smul_some_eq_ite` and `OnePoint.smul_infty_eq_ite` give the *value* of the
`GL (Fin 2) K` action on `OnePoint K`. This file adds the companion *criterion* for the
exceptional case — when an affine point is carried to `∞` — which Mathlib does not state.

It then descends the `GL (Fin 2) K` action to the projective general linear group `PGL(2, K)`,
which is possible because the scalar matrices fix every point
(`TauCeti.scalar_smul_onePoint_eq_self`), and faithful because they are the whole kernel
(`TauCeti.ker_toPermHom_onePoint_eq_center`).

It then equips `OnePoint K` with the action of the projective special linear group
`PSL(2, K)`, transported from Mathlib's action of `PSL(2, K)` on `ℙ K (Fin 2 → K)` along
`OnePoint.equivProjectivization`, which is therefore equivariant
(`OnePoint.equivProjectivization_psl_smul`). The class of a matrix acts as the matrix does
(`OnePoint.pslMk_smul`); the action is faithful and transitive. For `K = ℝ` this is the action of
`PSL(2, ℝ)` on the ideal boundary of the upper half-plane.

When `K` has characteristic other than two (`[NeZero (2 : K)]`), a parabolic element `g` of
`PSL(2, K)` (`Matrix.ProjectiveSpecialLinearGroup.IsParabolic`) has exactly one fixed point,
`parabolicFixedPoint g`, the descent of Mathlib's
`Matrix.GeneralLinearGroup.parabolicFixedPoint`. A parabolic element fixing `∞` is a nonzero
translation, and so a parabolic element is conjugate to a translation by any `σ` carrying `∞` to
its fixed point. This normal form is where the cusps of a Fuchsian group are measured from: the
stabilizer of a cusp, moved to `∞`, consists of translations.

## Main results

* `OnePoint.smul_some_eq_infty_iff`: `g • (k : OnePoint K) = ∞` exactly when the denominator
  `g 1 0 * k + g 1 1` vanishes.
* `OnePoint.smul_zero_eq_self_iff`: a matrix fixes `0` exactly when its upper right entry
  vanishes.
* `Matrix.GeneralLinearGroup.dense_setOf_add_ne_zero`: over a nontrivially normed field, the
  points where that denominator does not vanish are dense.
* `TauCeti.scalar_smul_onePoint_eq_self` and `TauCeti.mem_center_of_smul_zero_one_infty_eq_self`:
  a scalar matrix fixes every point of the projective line, and a matrix fixing `0`, `1` and `∞`
  is scalar, whence `TauCeti.ker_toPermHom_onePoint_eq_center`, the kernel of the permutation
  representation of `GL₂(F)` on the projective line.
* `OnePoint.instMulActionPGL`: the action of `PGL(2, K)` on `OnePoint K`, with `pglMk_smul`,
  `fixedBy_pglMk` and its faithfulness, and `OnePoint.pglMk_smul_zero_eq_infty_iff` and
  `OnePoint.pglMk_smul_zero`: where the class of `!![a, b; c, d]` sends `0`, in terms of its
  entries.
* `OnePoint.inversion`: the Möbius transformation `z ↦ 1 / z` in `PGL(2, K)`, an involution
  exchanging `0` and `∞`, with its action lemmas `OnePoint.inversion_smul_infty`,
  `OnePoint.inversion_smul_zero` and `OnePoint.inversion_smul_coe`.
* `OnePoint.instMulActionPSL`: the action of `PSL(2, K)` on `OnePoint K`, with `pslMk_smul`, and
  `equivProjectivization_pslMk_smul_eq_mk`, its effect on homogeneous coordinates.
* `Matrix.ProjectiveSpecialLinearGroup.toPGL_smul`: the inclusion `PSL(2, K) → PGL(2, K)` is
  compatible with the actions.
* `Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul`: over an algebraically closed field
  every invertible matrix acts on `OnePoint K` as an element of `PSL(2, K)`.
* `OnePoint.instIsMultiplyPretransitiveGL`: `GL(2, K)` acts 2-transitively on `OnePoint K`, and
  `OnePoint.exists_smul_zero_infty_eq`: any two distinct points are the images of `0` and `∞`
  under a matrix of determinant one, and so (`OnePoint.exists_psl_smul_zero_infty_eq`) under an
  element of `PSL(2, K)`; hence (`OnePoint.range_psl_smul_prod`) the orbit of a pair of distinct
  points under `PSL(2, K)` is the set of all pairs of distinct points.
* `Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_infty_iff`,
  `mk_smul_infty_eq_infty_iff`, `mk_smul_zero_eq_coe_iff`, `mk_smul_infty_eq_coe_iff`: where the
  class of `!![a, b; c, d]` sends the points `0` and `∞`, in terms of its entries, and
  `TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff`: the image of `g ∈ SL(2, ℤ)` in `PSL(2, ℝ)` fixes
  `∞` exactly when `g 1 0 = 0`.
* `Matrix.ProjectiveSpecialLinearGroup.exists_smul_eq_self`,
  `Matrix.ProjGenLinGroup.exists_smul_eq_self`: over an algebraically closed field every element
  of `PSL(2, K)`, and of `PGL(2, K)`, has a fixed point; `PGL(2, K)` acts transitively, like
  `PSL(2, K)`.
* `Matrix.ProjectiveSpecialLinearGroup.IsParabolic.smul_eq_self_iff`: a parabolic element fixes
  a point exactly when it is `parabolicFixedPoint g` (in characteristic other than two), and
  `IsParabolic.parabolicFixedPoint_zpow`: its nonzero powers have the same fixed point.
* `Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_eq_upperRightHom`: an element
  fixing `∞` is parabolic exactly when it is a nonzero translation.
* `Matrix.ProjectiveSpecialLinearGroup.exists_conj_upperRightHom_of_smul_infty`: conjugation by
  an element fixing `∞` rescales every translation by the same nonzero square.
* `Matrix.ProjectiveSpecialLinearGroup.IsParabolic.exists_conj_eq_upperRightHom` and
  `Matrix.ProjectiveSpecialLinearGroup.isParabolic_iff_exists_conj_upperRightHom`: the parabolic
  elements are exactly the conjugates of nonzero translations (in characteristic other than two).

## References

* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91,
  Springer, 1983, §4.3.
* Svetlana Katok, *Fuchsian Groups*, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §§2.1 and 4.2.
-/

public section

open scoped LinearAlgebra.Projectivization MatrixGroups

namespace OnePoint

open Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- **When a Möbius image is the point at infinity.** Mathlib's `smul_some_eq_ite` gives the
*value* of `g • (k : OnePoint K)`; this is the companion criterion for the exceptional case.

`[DecidableEq K]` is a hypothesis of the *statement*, not of the proof: Mathlib's `instGLAction`
is itself declared under `[Field K] [DecidableEq K]`
(`Mathlib/Topology/Compactification/OnePoint/ProjectiveLine.lean`), so `g • (k : OnePoint K)` does
not elaborate without it. -/
@[simp]
lemma smul_some_eq_infty_iff {g : GL (Fin 2) K} {k : K} :
    g • (k : OnePoint K) = ∞ ↔ (g : Matrix (Fin 2) (Fin 2) K) 1 0 * k +
      (g : Matrix (Fin 2) (Fin 2) K) 1 1 = 0 := by
  rw [smul_some_eq_ite]
  split_ifs with hz
  · simp [hz]
  · simp [hz]

/-- A matrix fixes the point `0` of the projective line exactly when its upper right entry
vanishes. The companion for the point `∞` is Mathlib's `OnePoint.smul_infty_eq_self_iff`. -/
theorem smul_zero_eq_self_iff {g : GL (Fin 2) K} :
    g • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ↔ g 0 1 = 0 := by
  have hdet := g.det_ne_zero
  rw [det_fin_two] at hdet
  rw [smul_some_eq_ite]
  split_ifs with h <;> simp_all

end OnePoint

namespace Matrix.GeneralLinearGroup

/-- The points of `𝕜` that the Möbius transformation of `g = !![a, b; c, d]` does not send to `∞`
are dense: the only one it does send to `∞` is `-d / c`. -/
theorem dense_setOf_add_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (g : GL (Fin 2) 𝕜) :
    Dense {z : 𝕜 | g 1 0 * z + g 1 1 ≠ 0} := by
  refine (dense_compl_singleton (-(g 1 1 / g 1 0))).mono fun z hz hz' ↦
    Set.mem_compl_singleton_iff.1 hz ?_
  have hc : g 1 0 ≠ 0 := by
    rintro hc
    rw [hc, zero_mul, zero_add] at hz'
    apply g.det_ne_zero
    rw [det_fin_two, hc, hz']
    ring
  field_simp
  linear_combination hz'

end Matrix.GeneralLinearGroup

namespace TauCeti

open Matrix OnePoint

variable {F : Type*} [Field F] [DecidableEq F]

/-- **A scalar matrix fixes every point of the projective line**: it rescales every vector, hence
preserves every line. -/
@[simp]
theorem scalar_smul_onePoint_eq_self (u : Fˣ) (x : OnePoint F) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • x = x := by
  induction x using OnePoint.rec with
  | infty => exact OnePoint.smul_infty_eq_self_iff.mpr (by simp [Matrix.scalar_apply])
  | coe k => rw [OnePoint.smul_some_eq_ite]; simp [Matrix.scalar_apply]

/-- **A matrix fixing `0`, `1` and `∞` is central.** Fixing `∞` kills the lower left entry,
fixing `0` kills the upper right one, and fixing `1` makes the two diagonal entries agree; so
the matrix is scalar, and the scalar matrices are the centre. In particular such a matrix fixes
every point of the projective line (`TauCeti.scalar_smul_onePoint_eq_self`). -/
theorem mem_center_of_smul_zero_one_infty_eq_self {g : GL (Fin 2) F}
    (h0 : g • ((0 : F) : OnePoint F) = (0 : F)) (h1 : g • ((1 : F) : OnePoint F) = (1 : F))
    (hinf : g • (∞ : OnePoint F) = ∞) : g ∈ Subgroup.center (GL (Fin 2) F) := by
  have h10 : g 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp hinf
  have h11 : g 1 1 ≠ 0 := by
    have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two] at hdet
    exact (mul_ne_zero_iff.mp (by simpa [h10] using hdet)).2
  have h01 : g 0 1 = 0 := OnePoint.smul_zero_eq_self_iff.mp h0
  have h00 : g 0 0 = g 1 1 := by
    rw [OnePoint.smul_some_eq_ite] at h1
    simpa [h10, h01, h11, div_eq_one_iff_eq h11] using h1
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
  refine ⟨Units.mk0 (g 1 1) h11, Units.ext ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h01, h00]

/-- **`PGL₂(F)` acts faithfully on the projective line**: the kernel of the permutation
representation of `GL₂(F)` on `OnePoint F` is the centre of `GL₂(F)`. -/
@[simp]
theorem ker_toPermHom_onePoint_eq_center :
    (MulAction.toPermHom (GL (Fin 2) F) (OnePoint F)).ker = Subgroup.center (GL (Fin 2) F) := by
  refine le_antisymm (fun g hg => ?_) (fun g hg => ?_)
  · have hfix (x : OnePoint F) : g • x = x := by
      simpa using congrArg (fun p : Equiv.Perm (OnePoint F) => p x) (MonoidHom.mem_ker.mp hg)
    exact mem_center_of_smul_zero_one_infty_eq_self (hfix _) (hfix _) (hfix _)
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hg
    obtain ⟨u, rfl⟩ := hg
    exact MonoidHom.mem_ker.mpr (Equiv.ext fun x => by simp)

end TauCeti

namespace OnePoint

open Matrix

variable {K : Type*} [Field K] [DecidableEq K]

/-- **`PGL(2, K)` acts on the projective line**: the Möbius action of `GL (Fin 2) K` is trivial on
the scalar matrices (`TauCeti.scalar_smul_onePoint_eq_self`), so it descends to the quotient. -/
instance instMulActionPGL : MulAction PGL(2, K) (OnePoint K) :=
  Matrix.ProjGenLinGroup.mulActionOfGL TauCeti.scalar_smul_onePoint_eq_self

/-- The class in `PGL(2, K)` of an invertible matrix acts on `OnePoint K` as the matrix does. -/
@[simp]
lemma pglMk_smul (g : GL (Fin 2) K) (c : OnePoint K) :
    Matrix.ProjGenLinGroup.mk g • c = g • c :=
  Matrix.ProjGenLinGroup.mk_smul TauCeti.scalar_smul_onePoint_eq_self g c

/-- The class in `PGL(2, K)` of an invertible matrix fixes the same points as the matrix. -/
@[simp]
theorem fixedBy_pglMk (g : GL (Fin 2) K) :
    MulAction.fixedBy (OnePoint K) (Matrix.ProjGenLinGroup.mk g) =
      MulAction.fixedBy (OnePoint K) g :=
  Set.ext fun c ↦ by rw [MulAction.mem_fixedBy, MulAction.mem_fixedBy, pglMk_smul]

/-- The class in `PGL(2, K)` of `!![a, b; c, d]` sends `0` to `∞` exactly when `d = 0`. -/
theorem pglMk_smul_zero_eq_infty_iff (g : GL (Fin 2) K) :
    Matrix.ProjGenLinGroup.mk g • ((0 : K) : OnePoint K) = ∞ ↔ g 1 1 = 0 := by
  simp

/-- The class in `PGL(2, K)` of `!![a, b; c, d]` with `d ≠ 0` sends `0` to the affine point
`b / d`. -/
theorem pglMk_smul_zero {g : GL (Fin 2) K} (hg : g 1 1 ≠ 0) :
    Matrix.ProjGenLinGroup.mk g • ((0 : K) : OnePoint K) = ((g 0 1 / g 1 1 : K) : OnePoint K) := by
  simp [smul_some_eq_ite, hg]

/-- **The action of `PGL(2, K)` on `OnePoint K` is faithful**: a matrix fixing every point of the
projective line is central (`TauCeti.ker_toPermHom_onePoint_eq_center`), so it is trivial in
`PGL(2, K)`. -/
instance : FaithfulSMul PGL(2, K) (OnePoint K) where
  eq_of_smul_eq_smul {x y} h := by
    obtain ⟨g, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
    obtain ⟨g', rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective y
    have hfix : ∀ c : OnePoint K, (g'⁻¹ * g) • c = c := fun c ↦ by
      rw [mul_smul, (by simpa using h c : g • c = g' • c), ← mul_smul, inv_mul_cancel, one_smul]
    have hcentre := TauCeti.mem_center_of_smul_zero_one_infty_eq_self (hfix _) (hfix _) (hfix _)
    have hone : Matrix.ProjGenLinGroup.mk (g'⁻¹ * g) = 1 :=
      Matrix.ProjGenLinGroup.mk_eq_one.mpr hcentre
    rw [map_mul, map_inv, inv_mul_eq_one] at hone
    exact hone.symm

omit [DecidableEq K] in
/-- The Möbius transformation `z ↦ 1 / z`, the class in `PGL(2, K)` of `!![0, 1; 1, 0]`. -/
def inversion : PGL(2, K) :=
  ProjGenLinGroup.mk
    (GeneralLinearGroup.mkOfDetNeZero (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) (by simp))

/-- The inversion `z ↦ 1 / z` sends `∞` to `0`. -/
@[simp]
theorem inversion_smul_infty :
    (inversion (K := K)) • (∞ : OnePoint K) = ((0 : K) : OnePoint K) := by
  simp [inversion, smul_infty_eq_ite]

/-- The inversion `z ↦ 1 / z` sends `0` to `∞`. -/
@[simp]
theorem inversion_smul_zero :
    (inversion (K := K)) • ((0 : K) : OnePoint K) = (∞ : OnePoint K) := by
  simp [inversion]

/-- The inversion `z ↦ 1 / z` sends a nonzero affine point `z` to `z⁻¹`. -/
@[simp]
theorem inversion_smul_coe {z : K} (hz : z ≠ 0) :
    (inversion (K := K)) • (z : OnePoint K) = ((z⁻¹ : K) : OnePoint K) := by
  simp [inversion, smul_some_eq_ite, hz]

omit [DecidableEq K] in
/-- The inversion `z ↦ 1 / z` is an involution. -/
@[simp]
theorem inversion_mul_self : (inversion (K := K)) * inversion = 1 := by
  classical
  refine FaithfulSMul.eq_of_smul_eq_smul (α := OnePoint K) fun y ↦ ?_
  induction y using OnePoint.rec with
  | infty => simp [mul_smul]
  | coe z => by_cases hz : z = 0 <;> simp [mul_smul, hz]

omit [DecidableEq K] in
/-- The inversion `z ↦ 1 / z` is its own inverse. -/
@[simp]
theorem inv_inversion : (inversion (K := K))⁻¹ = inversion :=
  inv_eq_of_mul_eq_one_right inversion_mul_self

/-- The inversion `z ↦ 1 / z` sends exactly `0` to `∞`. -/
theorem inversion_smul_eq_infty_iff (y : OnePoint K) :
    (inversion (K := K)) • y = (∞ : OnePoint K) ↔ y = ((0 : K) : OnePoint K) := by
  induction y using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [hz]

/-- The projective special linear group `PSL(2, K)` acts on `OnePoint K`, via the canonical
identification with `ℙ¹(K)`. -/
noncomputable instance instMulActionPSL : MulAction PSL(2, K) (OnePoint K) :=
  (equivProjectivization K).mulAction PSL(2, K)

/-- The class in `PSL(2, K)` of a matrix of `SL(2, K)` acts on `OnePoint K` as the matrix does. -/
@[simp]
lemma pslMk_smul (g : SL(2, K)) (c : OnePoint K) :
    (g : PSL(2, K)) • c = (g : GL (Fin 2) K) • c :=
  (rfl)

/-- The image of a matrix of `SL(2, K)` under `Matrix.SpecialLinearGroup.mapGL K` acts on
`OnePoint K` as its class in `PSL(2, K)`. -/
lemma mapGL_smul (g : SL(2, K)) (c : OnePoint K) :
    Matrix.SpecialLinearGroup.mapGL K g • c = (g : PSL(2, K)) • c := by
  have h : Matrix.SpecialLinearGroup.mapGL K g = (g : GL (Fin 2) K) := by
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [pslMk_smul, h]

/-- The central element `-I` of `SL(2, S)` fixes every point of `OnePoint K`.
Not `@[simp]`: simp proves it from `mapGL_neg`, `map_one` and `OnePoint.neg_smul` (`simpNF`). -/
lemma mapGL_neg_one_smul {S : Type*} [CommRing S] [Algebra S K] (c : OnePoint K) :
    Matrix.SpecialLinearGroup.mapGL K (-1 : SL(2, S)) • c = c := by
  rw [Matrix.SpecialLinearGroup.mapGL_neg_one, neg_smul, one_smul]

/-- If a matrix `A` of `SL(2, K)` sends homogeneous coordinates `v` of a point `x` to a multiple
of `w`, then its class in `PSL(2, K)` moves `x` to the point with homogeneous coordinates `w`. -/
lemma equivProjectivization_pslMk_smul_eq_mk (A : SL(2, K)) {v w : Fin 2 → K} (hv : v ≠ 0)
    (hw : w ≠ 0) {x : OnePoint K} (hx : equivProjectivization K x = .mk K v hv) {a : K}
    (hA : (A : Matrix (Fin 2) (Fin 2) K) *ᵥ v = a • w) :
    equivProjectivization K ((A : PSL(2, K)) • x) = .mk K w hw := by
  rw [pslMk_smul, equivProjectivization_smul, hx, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff']
  -- The action of `SL(2, K)` on vectors is multiplication by the underlying matrix.
  exact ⟨a, hA.symm⟩

/-- The identification `OnePoint.equivProjectivization` intertwines the actions of `PSL(2, K)` on
`OnePoint K` and on `ℙ K (Fin 2 → K)`. -/
lemma equivProjectivization_psl_smul {g : PSL(2, K)} (x : OnePoint K) :
    equivProjectivization K (g • x) = g • equivProjectivization K x := by
  rw [Equiv.smul_def, Equiv.apply_symm_apply]

/-- The action of `PSL(2, K)` on `OnePoint K` is faithful. -/
instance : FaithfulSMul PSL(2, K) (OnePoint K) where
  eq_of_smul_eq_smul {g₁ g₂} h := eq_of_smul_eq_smul fun p : ℙ K (Fin 2 → K) ↦ by
    simpa [equivProjectivization_psl_smul] using
      congrArg (equivProjectivization K) (h ((equivProjectivization K).symm p))

/-- The action of `PSL(2, K)` on `OnePoint K` is transitive. -/
instance : MulAction.IsPretransitive PSL(2, K) (OnePoint K) :=
  MulAction.IsPretransitive.of_surjective_map (M := PSL(2, K)) (α := ℙ K (Fin 2 → K))
    (f := ⟨(equivProjectivization K).symm, fun g p ↦ (equivProjectivization K).injective <| by
      rw [equivProjectivization_psl_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩)
    (equivProjectivization K).symm.surjective inferInstance

/-- The identification `OnePoint.equivProjectivization` intertwines the action of `SL(2, K)` on
`ℙ K (Fin 2 → K)` with the action of its image in `GL(2, K)` on `OnePoint K`. -/
lemma equivProjectivization_symm_toGL_smul (γ : SL(2, K)) (p : ℙ K (Fin 2 → K)) :
    (γ : GL (Fin 2) K) • (equivProjectivization K).symm p =
      (equivProjectivization K).symm (γ • p) := by
  rw [Equiv.smul_def (equivProjectivization K), Equiv.apply_symm_apply]
  -- The `SL(2, K)` and `GL(2, K)` actions on `ℙ K (Fin 2 → K)` are both multiplication of
  -- representatives by the underlying matrix.
  rfl

/-- The inverse of `OnePoint.equivProjectivization` intertwines the actions of `GL(2, K)` on
`ℙ K (Fin 2 → K)` and on `OnePoint K`. -/
lemma equivProjectivization_symm_smul (g : GL (Fin 2) K) (p : ℙ K (Fin 2 → K)) :
    (equivProjectivization K).symm (g • p) = g • (equivProjectivization K).symm p := by
  rw [Equiv.smul_def (equivProjectivization K), Equiv.apply_symm_apply]

/-- **`GL(2, K)` acts 2-transitively on the projective line**: any two distinct points of
`OnePoint K` are carried to any two distinct points by some Möbius transformation. This is
Mathlib's 2-transitivity of `SL(2, K)` on `ℙ K (Fin 2 → K)`, transported along
`OnePoint.equivProjectivization`. -/
instance instIsMultiplyPretransitiveGL :
    MulAction.IsMultiplyPretransitive (GL (Fin 2) K) (OnePoint K) 2 :=
  MulAction.IsPretransitive.of_embedding
    (f := (⟨(equivProjectivization K).symm, fun γ p ↦
      (equivProjectivization_symm_toGL_smul γ p).symm⟩ :
        ℙ K (Fin 2 → K) →ₑ[(Matrix.SpecialLinearGroup.toGL : SL(2, K) →* GL (Fin 2) K)]
          OnePoint K))
    (equivProjectivization K).symm.surjective

/-- **Any two distinct points of the projective line are the images of `0` and `∞` under a matrix
of determinant one.** This is Mathlib's 2-transitivity of `SL(2, K)` on `ℙ K (Fin 2 → K)`,
transported along `OnePoint.equivProjectivization`. -/
theorem exists_smul_zero_infty_eq {a b : OnePoint K} (h : a ≠ b) :
    ∃ g : GL (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K).det = 1 ∧
      g • ((0 : K) : OnePoint K) = a ∧ g • (∞ : OnePoint K) = b := by
  let e := equivProjectivization K
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq SL(2, K)
    (Function.Embedding.embFinTwo (e.injective.ne (coe_ne_infty (0 : K))))
    (Function.Embedding.embFinTwo (e.injective.ne h))
  have h₀ := DFunLike.congr_fun hγ 0
  have h₁ := DFunLike.congr_fun hγ 1
  rw [smul_apply, Function.Embedding.embFinTwo_apply_zero,
    Function.Embedding.embFinTwo_apply_zero] at h₀
  rw [smul_apply, Function.Embedding.embFinTwo_apply_one,
    Function.Embedding.embFinTwo_apply_one] at h₁
  refine ⟨γ, by simp, ?_, ?_⟩
  · rw [← e.symm_apply_apply ((0 : K) : OnePoint K), equivProjectivization_symm_toGL_smul, h₀,
      e.symm_apply_apply]
  · rw [← e.symm_apply_apply ∞, equivProjectivization_symm_toGL_smul, h₁, e.symm_apply_apply]

/-- Some element of `PSL(2, K)` carries `0` to `a` and `∞` to `b`, for distinct `a` and `b`: the
class of a matrix of determinant one doing so (`OnePoint.exists_smul_zero_infty_eq`). -/
theorem exists_psl_smul_zero_infty_eq {a b : OnePoint K} (h : a ≠ b) :
    ∃ g : PSL(2, K), g • ((0 : K) : OnePoint K) = a ∧ g • (∞ : OnePoint K) = b := by
  obtain ⟨g, hdet, h0, hinf⟩ := exists_smul_zero_infty_eq h
  let A : SL(2, K) := ⟨g, hdet⟩
  have hA : (A : GL (Fin 2) K) = g := Units.ext (SpecialLinearGroup.coe_GL_coe_matrix A)
  exact ⟨A, by rw [pslMk_smul, hA, h0], by rw [pslMk_smul, hA, hinf]⟩

/-- **The image of the two-point orbit map.** For distinct `x` and `y`, the pairs
`(g • x, g • y)` for `g ∈ PSL(2, K)` are exactly the pairs of distinct points of the projective
line. -/
theorem range_psl_smul_prod {x y : OnePoint K} (hxy : x ≠ y) :
    Set.range (fun g : PSL(2, K) ↦ g • (x, y)) = {p : OnePoint K × OnePoint K | p.1 ≠ p.2} := by
  ext ⟨p, q⟩
  refine ⟨?_, fun hpq ↦ ?_⟩
  · rintro ⟨g, hg⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    simpa [← hg.1, ← hg.2] using hxy
  · obtain ⟨h, h0, hinf⟩ := exists_psl_smul_zero_infty_eq hxy
    obtain ⟨k, k0, kinf⟩ := exists_psl_smul_zero_infty_eq (show p ≠ q from hpq)
    exact ⟨k * h⁻¹, by simp [Prod.smul_mk, mul_smul, ← h0, ← hinf, k0, kinf]⟩

end OnePoint

namespace Matrix.ProjectiveSpecialLinearGroup

open OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-- The inclusion `PSL(2, K) → PGL(2, K)` is compatible with the actions on the projective line:
both act through the underlying matrix. -/
@[simp]
theorem toPGL_smul (g : PSL(2, K)) (c : OnePoint K) : toPGL g • c = g • c := by
  induction g using QuotientGroup.induction_on with
  | H g => simp

/-- **Over an algebraically closed field every Möbius transformation is in `PSL(2, K)`**: an
invertible matrix acts on the projective line as some element of `PSL(2, K)`, since `PSL(2, K)`
maps onto `PGL(2, K)`. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul [IsAlgClosed K]
    (g : GL (Fin 2) K) :
    ∃ h : PSL(2, K), ∀ c : OnePoint K, h • c = g • c := by
  -- `PSL(2, K) → PGL(2, K)` is onto, being inverse to `isoPSLOfAlgClosedOfNonempty`.
  obtain ⟨h, hs⟩ := (isoPSLOfAlgClosedOfNonempty (n := Fin 2) (F := K)).symm.surjective
    (Matrix.ProjGenLinGroup.mk g)
  have hh' : toPGL h = Matrix.ProjGenLinGroup.mk g := hs
  exact ⟨h, fun c ↦ by rw [← toPGL_smul, hh', pglMk_smul]⟩

/-- The translation `upperRightHom x` fixes `∞`. -/
@[simp]
theorem upperRightHom_smul_infty (x : K) : upperRightHom x • (∞ : OnePoint K) = ∞ := by
  simp [upperRightHom_apply, smul_infty_eq_self_iff, SpecialLinearGroup.transvection_coe]

/-- The translation `upperRightHom x` acts on `K ⊆ OnePoint K` by `k ↦ k + x`. -/
@[simp]
theorem upperRightHom_smul_coe (x k : K) :
    upperRightHom x • (k : OnePoint K) = ((k + x : K) : OnePoint K) := by
  simp [upperRightHom_apply, smul_some_eq_ite, SpecialLinearGroup.transvection_coe]

/-- The lower transvection `lowerLeftHom c` fixes `0`. -/
theorem lowerLeftHom_smul_zero (c : K) :
    lowerLeftHom c • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
  simp [lowerLeftHom_apply, smul_some_eq_ite, SpecialLinearGroup.transvection_coe]

/-- For `c ≠ 0`, the lower transvection `lowerLeftHom c` sends `∞` to `c⁻¹`. -/
@[simp]
theorem lowerLeftHom_smul_infty {c : K} (hc : c ≠ 0) :
    lowerLeftHom c • (∞ : OnePoint K) = ((c⁻¹ : K) : OnePoint K) := by
  simp [lowerLeftHom_apply, smul_infty_eq_ite, SpecialLinearGroup.transvection_coe, hc]

/-- Away from its pole, the lower transvection `lowerLeftHom c` acts on `K ⊆ OnePoint K` by
`z ↦ z / (c z + 1)`. -/
@[simp]
theorem lowerLeftHom_smul_coe {c z : K} (h : c * z + 1 ≠ 0) :
    lowerLeftHom c • (z : OnePoint K) = ((z / (c * z + 1) : K) : OnePoint K) := by
  simp [lowerLeftHom_apply, smul_some_eq_ite, SpecialLinearGroup.transvection_coe, h]

/-- The lower transvection `lowerLeftHom c` sends its pole, the `z` with `c z + 1 = 0`, to `∞`. -/
@[simp]
theorem lowerLeftHom_smul_coe_eq_infty {c z : K} (h : c * z + 1 = 0) :
    lowerLeftHom c • (z : OnePoint K) = ∞ := by
  simp [lowerLeftHom_apply, smul_some_eq_ite, SpecialLinearGroup.transvection_coe, h]

/-- The class of `!![a, b; c, d]` sends `0` to `∞` exactly when `d = 0`. -/
theorem mk_smul_zero_eq_infty_iff (A : SL(2, K)) :
    (A : PSL(2, K)) • ((0 : K) : OnePoint K) = ∞ ↔ A 1 1 = 0 := by
  simp

/-- The class of `!![a, b; c, d]` fixes `∞` exactly when `c = 0`. -/
theorem mk_smul_infty_eq_infty_iff (A : SL(2, K)) :
    (A : PSL(2, K)) • (∞ : OnePoint K) = ∞ ↔ A 1 0 = 0 := by
  simp [smul_infty_eq_self_iff]

/-- The class of `!![a, b; c, d]` sends `0` to the affine point `e` exactly when `d ≠ 0` and
`b = e d`. -/
theorem mk_smul_zero_eq_coe_iff {A : SL(2, K)} {e : K} :
    (A : PSL(2, K)) • ((0 : K) : OnePoint K) = e ↔ A 1 1 ≠ 0 ∧ A 0 1 = e * A 1 1 := by
  rw [pslMk_smul, smul_some_eq_ite]
  simp only [SpecialLinearGroup.coe_GL_coe_matrix, mul_zero, zero_add]
  by_cases h : A 1 1 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, OnePoint.coe_eq_coe, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun h' ↦ by rw [← h']; field_simp, fun h' ↦ by rw [h']; field_simp⟩

/-- The class of `!![a, b; c, d]` sends `∞` to the affine point `e` exactly when `c ≠ 0` and
`a = e c`. -/
theorem mk_smul_infty_eq_coe_iff {A : SL(2, K)} {e : K} :
    (A : PSL(2, K)) • (∞ : OnePoint K) = e ↔ A 1 0 ≠ 0 ∧ A 0 0 = e * A 1 0 := by
  rw [pslMk_smul, smul_infty_eq_ite]
  simp only [SpecialLinearGroup.coe_GL_coe_matrix]
  by_cases h : A 1 0 = 0
  · simp [h]
  · simp only [h, ↓reduceIte, OnePoint.coe_eq_coe, ne_eq, not_false_eq_true, true_and]
    exact ⟨fun h' ↦ by rw [← h']; field_simp, fun h' ↦ by rw [h']; field_simp⟩

/-- **Möbius transformations over an algebraically closed field have fixed points.** Every element
of `PSL(2, K)` fixes a point of the projective line: `∞`, or a root of its fixed-point polynomial.
-/
theorem exists_smul_eq_self [IsAlgClosed K] (g : PSL(2, K)) : ∃ p : OnePoint K, g • p = p := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  by_cases h : A 1 0 = 0
  · exact ⟨∞, (mk_smul_infty_eq_infty_iff A).2 h⟩
  · have hdeg : (A : GL (Fin 2) K).fixpointPolynomial.degree ≠ 0 := by
      rw [GeneralLinearGroup.fixpointPolynomial, sub_eq_add_neg, ← Polynomial.C_neg,
        Polynomial.degree_quadratic (by simpa using h)]
      decide
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨c, ?_⟩
    rw [pslMk_smul, ← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff,
      Polynomial.coe_aeval_eq_eval]
    exact hc.eq_zero

/-- The fixed point of a parabolic element of `PSL(2, K)`, well defined because the formula
`Matrix.GeneralLinearGroup.parabolicFixedPoint` is unchanged by negating the representative. For a
parabolic `g` in characteristic other than two, it is the unique fixed point of `g`
(`IsParabolic.smul_eq_self_iff`); otherwise it carries no meaning. -/
noncomputable def parabolicFixedPoint (g : PSL(2, K)) : OnePoint K :=
  Quotient.liftOn' g (fun a : SL(2, K) ↦ (a : GL (Fin 2) K).parabolicFixedPoint) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply,
      SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hab
    rcases hab with hab | hab
    · rw [inv_mul_eq_one.mp hab]
    · rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at hab
      subst hab
      simp only [GeneralLinearGroup.parabolicFixedPoint]
      split_ifs <;> simp_all [neg_add_eq_sub, div_neg, ← neg_div]

@[simp]
theorem parabolicFixedPoint_mk (a : SL(2, K)) :
    parabolicFixedPoint (a : PSL(2, K)) = (a : GL (Fin 2) K).parabolicFixedPoint :=
  (rfl)

/-- The fixed point of a translation is `∞`. -/
@[simp]
theorem parabolicFixedPoint_upperRightHom (x : K) :
    parabolicFixedPoint (upperRightHom x) = ∞ := by
  simp [upperRightHom_apply, GeneralLinearGroup.parabolicFixedPoint,
    SpecialLinearGroup.transvection_coe]

/-- A parabolic element of `PSL(2, K)` fixes exactly one point of `OnePoint K`, namely
`parabolicFixedPoint g`. -/
theorem IsParabolic.smul_eq_self_iff [NeZero (2 : K)] {g : PSL(2, K)} (hg : IsParabolic g)
    {c : OnePoint K} : g • c = c ↔ c = parabolicFixedPoint g := by
  induction g using QuotientGroup.induction_on with | H a => ?_
  rw [isParabolic_mk_iff] at hg
  rw [pslMk_smul, parabolicFixedPoint_mk, hg.smul_eq_self_iff]

theorem IsParabolic.smul_parabolicFixedPoint [NeZero (2 : K)] {g : PSL(2, K)}
    (hg : IsParabolic g) : g • parabolicFixedPoint g = parabolicFixedPoint g :=
  hg.smul_eq_self_iff.mpr rfl

/-- The fixed point of a conjugate `σ g σ⁻¹` of a parabolic element is the image under `σ` of the
fixed point of `g`. -/
theorem IsParabolic.parabolicFixedPoint_conj [NeZero (2 : K)] {g : PSL(2, K)}
    (hg : IsParabolic g) (σ : PSL(2, K)) :
    parabolicFixedPoint (σ * g * σ⁻¹) = σ • parabolicFixedPoint g := by
  refine (((isParabolic_conj_iff σ g).mpr hg).smul_eq_self_iff.mp ?_).symm
  rw [mul_smul, mul_smul, inv_smul_smul, hg.smul_parabolicFixedPoint]

/-- A nonzero integer power of a parabolic element has the same fixed point. -/
theorem IsParabolic.parabolicFixedPoint_zpow [CharZero K] {g : PSL(2, K)} (hg : IsParabolic g)
    {n : ℤ} (hn : n ≠ 0) : parabolicFixedPoint (g ^ n) = parabolicFixedPoint g :=
  ((hg.zpow hn).smul_eq_self_iff.mp (MulAction.mem_stabilizer_iff.mp
    (zpow_mem (MulAction.mem_stabilizer_iff.mpr hg.smul_parabolicFixedPoint) n))).symm

/-- An element of `PSL(2, K)` fixing `∞` is parabolic exactly when it is a nonzero translation. -/
theorem isParabolic_iff_exists_eq_upperRightHom {g : PSL(2, K)}
    (hg : g • (∞ : OnePoint K) = ∞) : IsParabolic g ↔ ∃ x ≠ 0, g = upperRightHom x := by
  refine ⟨fun hpar ↦ ?_, fun ⟨x, hx, hgx⟩ ↦ hgx ▸ isParabolic_upperRightHom_iff.mpr hx⟩
  induction g using QuotientGroup.induction_on with | H a => ?_
  rw [pslMk_smul, smul_infty_eq_self_iff] at hg
  rw [isParabolic_mk_iff, GeneralLinearGroup.isParabolic_iff_of_upperTriangular hg] at hpar
  obtain ⟨hd, hb⟩ := hpar
  simp only [SpecialLinearGroup.coe_GL_coe_matrix] at hg hd hb
  refine ⟨a 0 0 * a 0 1, ?_, mk_eq_upperRightHom a hg hd⟩
  have hdet : a 0 0 * a 1 1 = 1 := by
    simpa [hg] using a.fin_two_mul_sub_mul_eq_one
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one hdet) hb

/-- **Conjugating translations by an element fixing `∞`.** Conjugation by an element `g` of
`PSL(2, K)` fixing `∞` rescales every translation by the same nonzero square. -/
theorem exists_conj_upperRightHom_of_smul_infty {g : PSL(2, K)}
    (hg : g • (∞ : OnePoint K) = ∞) :
    ∃ t : K, t ≠ 0 ∧ ∀ x, g * upperRightHom x * g⁻¹ = upperRightHom (t ^ 2 * x) := by
  induction g using QuotientGroup.induction_on with | H a => ?_
  rw [pslMk_smul, smul_infty_eq_self_iff, SpecialLinearGroup.coe_GL_coe_matrix] at hg
  refine ⟨a 0 0, fun h ↦ ?_, mk_mul_upperRightHom_mul_inv a hg⟩
  have := a.det_coe
  rw [det_fin_two, hg, h] at this
  simp at this

/-- **Normal form of a parabolic element.** If `σ` carries `∞` to the fixed point of a parabolic
`g`, then `σ⁻¹ g σ` is a nonzero translation. -/
theorem IsParabolic.exists_conj_eq_upperRightHom [NeZero (2 : K)] {g : PSL(2, K)}
    (hg : IsParabolic g) {σ : PSL(2, K)} (hσ : σ • (∞ : OnePoint K) = parabolicFixedPoint g) :
    ∃ x ≠ 0, σ⁻¹ * g * σ = upperRightHom x := by
  refine (isParabolic_iff_exists_eq_upperRightHom ?_).mp ?_
  · rw [mul_smul, mul_smul, hσ, hg.smul_parabolicFixedPoint, ← hσ, inv_smul_smul]
  · exact (isParabolic_conj_iff' σ g).mpr hg

omit [DecidableEq K] in
/-- The parabolic elements of `PSL(2, K)` are exactly the conjugates of nonzero translations. -/
theorem isParabolic_iff_exists_conj_upperRightHom [NeZero (2 : K)] {g : PSL(2, K)} :
    IsParabolic g ↔ ∃ σ : PSL(2, K), ∃ x ≠ 0, g = σ * upperRightHom x * σ⁻¹ := by
  classical
  refine ⟨fun hg ↦ ?_, fun ⟨σ, x, hx, hg⟩ ↦
    hg ▸ (isParabolic_conj_iff _ _).mpr (isParabolic_upperRightHom_iff.mpr hx)⟩
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, K) (∞ : OnePoint K) (parabolicFixedPoint g)
  obtain ⟨x, hx, hgx⟩ := hg.exists_conj_eq_upperRightHom hσ
  exact ⟨σ, x, hx, by rw [← hgx]; group⟩

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

open OnePoint

variable {K : Type*} [Field K] [DecidableEq K]

/-- The action of `PGL(2, K)` on `OnePoint K` is transitive, since already that of `PSL(2, K)`
is. -/
instance : MulAction.IsPretransitive PGL(2, K) (OnePoint K) where
  exists_smul_eq x y :=
    let ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, K) x y
    ⟨ProjectiveSpecialLinearGroup.toPGL g, by rw [ProjectiveSpecialLinearGroup.toPGL_smul, hg]⟩

/-- **Möbius transformations over an algebraically closed field have fixed points.** Every element
of `PGL(2, K)` fixes a point of the projective line, since it acts as an element of `PSL(2, K)`
(`Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul`). -/
theorem exists_smul_eq_self [IsAlgClosed K] (g : PGL(2, K)) : ∃ p : OnePoint K, g • p = p := by
  induction g using induction_on with
  | mk A =>
  obtain ⟨σ, hσ⟩ := GeneralLinearGroup.exists_psl_forall_smul_eq_smul A
  obtain ⟨p, hp⟩ := ProjectiveSpecialLinearGroup.exists_smul_eq_self σ
  exact ⟨p, by rw [pglMk_smul, ← hσ, hp]⟩

end Matrix.ProjGenLinGroup

namespace TauCeti

open Matrix.ProjectiveSpecialLinearGroup OnePoint

/-- The image of an element of `SL(2, ℤ)` in `PSL(2, ℝ)` acts on `OnePoint ℝ` as the matrix does
through `Matrix.SpecialLinearGroup.mapGL`. -/
theorem sl2zToPSL2R_smul_eq_mapGL_smul (g : SL(2, ℤ)) (c : OnePoint ℝ) :
    sl2zToPSL2R g • c = Matrix.SpecialLinearGroup.mapGL ℝ g • c := by
  rw [sl2zToPSL2R_apply, ← mapGL_smul, ← algebraMap_int_eq,
    Matrix.SpecialLinearGroup.mapGL_map_algebraMap]

/-- The class in `PSL(2, ℤ)` of an element of `SL(2, ℤ)` acts on `OnePoint ℝ`, through
`psl2zToPSL2R`, as the matrix does through `Matrix.SpecialLinearGroup.mapGL`. -/
theorem psl2zToPSL2R_coe_smul_eq_mapGL_smul (g : SL(2, ℤ)) (c : OnePoint ℝ) :
    psl2zToPSL2R (g : PSL(2, ℤ)) • c = Matrix.SpecialLinearGroup.mapGL ℝ g • c := by
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_smul_eq_mapGL_smul]

/-- An element of `SL(2, ℤ)` fixes `∞ ∈ OnePoint ℝ` exactly when its lower-left entry vanishes. -/
theorem sl2zToPSL2R_smul_infty_eq_infty_iff (g : SL(2, ℤ)) :
    sl2zToPSL2R g • (∞ : OnePoint ℝ) = ∞ ↔ g 1 0 = 0 := by
  rw [sl2zToPSL2R_apply, mk_smul_infty_eq_infty_iff]
  simp

end TauCeti
