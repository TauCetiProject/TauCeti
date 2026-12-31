/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity

/-!
# Stabilizers of one, two and three points of the projective line

Let `K` be a field. The Möbius transformations of the projective line `OnePoint K` act sharply
triply transitively (`OnePoint.existsUnique_pgl_smul_zero_one_infty_eq`). This file identifies the
subgroups of `PGL(2, K)` fixing one, two and three points.

* The stabilizer of `∞` is the **affine group** `K ≃ᵃ[K] K` of the line, the maps `z ↦ a * z + b`
  with `a ≠ 0` (`OnePoint.pglStabilizerInftyEquiv`). An element fixing `∞` preserves the affine
  part `K` of the projective line, and the equivalence sends it to its restriction there. Through
  `AffineEquiv.linearHom` and `AffineEquiv.constVAddHom` the affine group is the semidirect product
  `K ⋊ Kˣ` of the translations by the dilations; the translations alone are only its unipotent
  radical.
* The subgroup fixing both `0` and `∞` is the group `Kˣ` of dilations `z ↦ a * z`
  (`OnePoint.pglFixingZeroInftyEquiv`).
* The subgroup fixing three distinct points is trivial (`OnePoint.fixingSubgroup_pgl_eq_bot`).

Since the action is transitive, the stabilizer of any other point is conjugate to that of `∞`
(`MulAction.stabilizerEquivStabilizer`), and similarly for pairs of distinct points.

The same holds for `PSL(2, K)` when every unit of `K` is a square, in particular for the
automorphisms `PSL(2, ℂ)` of the Riemann sphere: there the inclusion `PSL(2, K) → PGL(2, K)` is
bijective and compatible with the actions, so it identifies the corresponding stabilizers
(`OnePoint.comap_toPGL_stabilizer`, `OnePoint.comap_toPGL_fixingSubgroup`). The subgroup of
`PSL(2, K)` fixing three distinct points is trivial over every field
(`OnePoint.fixingSubgroup_psl_eq_bot`). Without square roots the inclusion carries the one- and
two-point stabilizers of `PSL(2, K)` onto proper subgroups of those of `PGL(2, K)`: the class of
`!![a, 0; 0, a⁻¹]` acts by `z ↦ a ^ 2 * z`, so over `ℝ` no element of `PSL(2, ℝ)` fixing `0` and
`∞` acts by `z ↦ -z`.

For the Riemann sphere these are the reparametrization groups of a genus-zero domain with one,
two and three marked points: `ℂ ⋊ ℂˣ`, `ℂˣ` and the trivial group.

## Main declarations

* `OnePoint.pglStabilizerInftyEquiv`, `OnePoint.pslStabilizerInftyEquiv`: the stabilizer of `∞`
  is the affine group of the line. `OnePoint.pglStabilizerInftyEquiv_apply_of_mk_eq` and
  `OnePoint.linear_pglStabilizerInftyEquiv_of_mk_eq` give the affine map, and its linear part, in
  terms of the entries of a matrix.
* `OnePoint.pglFixingZeroInftyEquiv`, `OnePoint.pslFixingZeroInftyEquiv`: the subgroup fixing `0`
  and `∞` is the multiplicative group of dilations.
* `OnePoint.smul_zero_eq_self_iff`: a matrix fixes `0` exactly when its upper right entry
  vanishes.
* `OnePoint.commute_of_smul_eq_of_smul_eq`: two matrices in `GL(2, K)` fixing the same two distinct
  points commute.
* `OnePoint.fixingSubgroup_pgl_eq_bot`, `OnePoint.fixingSubgroup_psl_eq_bot`: the subgroup fixing
  three distinct points is trivial.
* `OnePoint.comap_mk_stabilizer`: the projection from `GL(2, K)` to `PGL(2, K)` pulls point
  stabilizers back to point stabilizers.

## References

* Alan Beardon, *The Geometry of Discrete Groups*, Graduate Texts in Mathematics 91,
  Springer, 1983, §§3.2 and 4.3.
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §2.
-/

public section

open Function Matrix MulAction
open scoped MatrixGroups

namespace OnePoint

variable {K : Type*} [Field K]

/-! ### Affine maps of the line as Möbius transformations -/

variable [DecidableEq K]

/-- The Möbius transformation of an affine map of the line. -/
private noncomputable def affineToPGL : (K ≃ᵃ[K] K) →* PGL(2, K) :=
  ProjGenLinGroup.mk.comp AffineEquiv.toGL

/-- The Möbius transformation of an affine map acts on the affine part as the map does. -/
private theorem affineToPGL_smul_coe (φ : K ≃ᵃ[K] K) (z : K) :
    affineToPGL φ • (z : OnePoint K) = (φ z : OnePoint K) := by
  rw [affineToPGL, MonoidHom.comp_apply, pglMk_smul, smul_some_eq_ite]
  simp [AffineEquiv.apply_eq_linear_one_mul_add φ z]

/-- The Möbius transformation of an affine map fixes `∞`. -/
private theorem affineToPGL_smul_infty (φ : K ≃ᵃ[K] K) :
    affineToPGL φ • (∞ : OnePoint K) = ∞ := by
  rw [affineToPGL, MonoidHom.comp_apply, pglMk_smul, smul_infty_eq_self_iff]
  simp

omit [DecidableEq K] in
private theorem affineToPGL_injective : Injective (affineToPGL (K := K)) := by
  classical
  intro φ ψ h
  refine AffineEquiv.ext fun z ↦ coe_injective ?_
  rw [← affineToPGL_smul_coe, ← affineToPGL_smul_coe, h]

/-- A Möbius transformation fixing `∞` is the transformation of an affine map. -/
private theorem exists_affineToPGL_eq {g : PGL(2, K)} (hg : g • (∞ : OnePoint K) = ∞) :
    ∃ φ : K ≃ᵃ[K] K, affineToPGL φ = g := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g =>
  rw [pglMk_smul, smul_infty_eq_self_iff] at hg
  have hdet : g 0 0 * g 1 1 ≠ 0 := by
    simpa [det_fin_two, hg] using g.det_ne_zero
  have ha : g 0 0 / g 1 1 ≠ 0 := div_ne_zero (left_ne_zero_of_mul hdet) (right_ne_zero_of_mul hdet)
  let φ : K ≃ᵃ[K] K :=
    AffineEquiv.constVAdd K K (g 0 1 / g 1 1) * AffineEquiv.homothetyUnitsMulHom 0 (Units.mk0 _ ha)
  have hφ (z : K) : φ z = g 0 0 / g 1 1 * z + g 0 1 / g 1 1 := by
    simp [φ, AffineEquiv.coe_mul, AffineMap.homothety_apply, add_comm]
  refine ⟨φ, eq_of_smul_eq_smul (α := OnePoint K) fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [affineToPGL_smul_infty, pglMk_smul, smul_infty_eq_self_iff.mpr hg]
  | coe z =>
    rw [affineToPGL_smul_coe, hφ, pglMk_smul, smul_some_eq_ite, hg, zero_mul, zero_add]
    simp only [right_ne_zero_of_mul hdet, ↓reduceIte, coe_eq_coe]
    field_simp

private theorem range_affineToPGL :
    (affineToPGL (K := K)).range = stabilizer PGL(2, K) (∞ : OnePoint K) := by
  ext g
  refine ⟨?_, fun hg ↦ exists_affineToPGL_eq hg⟩
  rintro ⟨φ, rfl⟩
  exact affineToPGL_smul_infty φ

/-! ### The stabilizer of `∞` in `PGL(2, K)` -/

/-- **The stabilizer of `∞` in `PGL(2, K)` is the affine group of the line.** An element fixing `∞`
preserves the affine part `K` of the projective line, and is sent to the affine map
`z ↦ a * z + b` by which it acts there (`OnePoint.coe_pglStabilizerInftyEquiv_apply`). -/
noncomputable def pglStabilizerInftyEquiv :
    stabilizer PGL(2, K) (∞ : OnePoint K) ≃* (K ≃ᵃ[K] K) :=
  ((MonoidHom.ofInjective affineToPGL_injective).trans
    (MulEquiv.subgroupCongr range_affineToPGL)).symm

/-- The element of the stabilizer of `∞` attached to an affine map acts on the affine part of the
projective line as the map does. -/
@[simp]
theorem pglStabilizerInftyEquiv_symm_smul_coe (φ : K ≃ᵃ[K] K) (z : K) :
    (pglStabilizerInftyEquiv.symm φ : PGL(2, K)) • (z : OnePoint K) = (φ z : OnePoint K) :=
  affineToPGL_smul_coe φ z

/-- The affine map attached to an element of the stabilizer of `∞` is its action on the affine
part of the projective line. -/
@[simp]
theorem coe_pglStabilizerInftyEquiv_apply (g : stabilizer PGL(2, K) (∞ : OnePoint K)) (z : K) :
    (pglStabilizerInftyEquiv g z : OnePoint K) = (g : PGL(2, K)) • (z : OnePoint K) := by
  conv_rhs => rw [← pglStabilizerInftyEquiv.symm_apply_apply g]
  rw [pglStabilizerInftyEquiv_symm_smul_coe]

/-- The affine map attached to the class of an upper triangular matrix `!![a, b; 0, d]` is
`z ↦ a / d * z + b / d`. -/
theorem pglStabilizerInftyEquiv_apply_of_mk_eq {g : stabilizer PGL(2, K) (∞ : OnePoint K)}
    {A : GL (Fin 2) K} (hA : ProjGenLinGroup.mk A = g) (z : K) :
    pglStabilizerInftyEquiv g z = A 0 0 / A 1 1 * z + A 0 1 / A 1 1 := by
  have h10 : A 1 0 = 0 := by
    rw [← smul_infty_eq_self_iff, ← pglMk_smul, hA]
    exact g.property
  have h11 : A 1 1 ≠ 0 := fun h ↦ A.det_ne_zero (by simp [det_fin_two, h10, h])
  refine coe_injective ?_
  rw [coe_pglStabilizerInftyEquiv_apply, ← hA, pglMk_smul]
  simp [smul_some_eq_ite, h10, h11]
  field_simp

/-- The affine map attached to the class of an upper triangular matrix `!![a, b; 0, d]` has linear
part `a / d`. -/
theorem linear_pglStabilizerInftyEquiv_of_mk_eq {g : stabilizer PGL(2, K) (∞ : OnePoint K)}
    {A : GL (Fin 2) K} (hA : ProjGenLinGroup.mk A = g) :
    (pglStabilizerInftyEquiv g).linear 1 = A 0 0 / A 1 1 := by
  have h := AffineEquiv.apply_eq_linear_one_mul_add (pglStabilizerInftyEquiv g) 1
  rw [pglStabilizerInftyEquiv_apply_of_mk_eq hA, pglStabilizerInftyEquiv_apply_of_mk_eq hA] at h
  linear_combination -h

/-! ### The subgroup of `PGL(2, K)` fixing `0` and `∞` -/

/-- The Möbius transformation of the dilation `z ↦ a * z`. -/
private noncomputable def unitsToPGL : Kˣ →* PGL(2, K) :=
  affineToPGL.comp (AffineEquiv.homothetyUnitsMulHom 0)

private theorem unitsToPGL_smul_coe (a : Kˣ) (z : K) :
    unitsToPGL a • (z : OnePoint K) = ((a * z : K) : OnePoint K) := by
  simp [unitsToPGL, affineToPGL_smul_coe, AffineMap.homothety_apply]

omit [DecidableEq K] in
private theorem unitsToPGL_injective : Injective (unitsToPGL (K := K)) := by
  classical
  intro a b h
  have h1 := congrArg (· • ((1 : K) : OnePoint K)) h
  simpa [unitsToPGL_smul_coe, Units.ext_iff] using h1

private theorem range_unitsToPGL :
    (unitsToPGL (K := K)).range = fixingSubgroup PGL(2, K) {((0 : K) : OnePoint K), ∞} := by
  ext g
  simp only [MonoidHom.mem_range, mem_fixingSubgroup_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨by simp [unitsToPGL_smul_coe], ?_⟩
    exact affineToPGL_smul_infty _
  · rintro ⟨h0, hinf⟩
    obtain ⟨φ, rfl⟩ := exists_affineToPGL_eq hinf
    have hφ0 : φ 0 = 0 := coe_injective (by rw [← affineToPGL_smul_coe, h0])
    refine ⟨Units.mk0 _ φ.linear_one_ne_zero, congrArg affineToPGL ?_⟩
    refine AffineEquiv.ext fun z ↦ ?_
    simp [AffineMap.homothety_apply, AffineEquiv.apply_eq_linear_one_mul_add φ z, hφ0, mul_comm]

/-- **The subgroup of `PGL(2, K)` fixing `0` and `∞` is the group of dilations.** An element
fixing `0` and `∞` acts on the affine part of the projective line as `z ↦ a * z` for a unique
unit `a` (`OnePoint.coe_pglFixingZeroInftyEquiv_mul`). -/
noncomputable def pglFixingZeroInftyEquiv :
    fixingSubgroup PGL(2, K) {((0 : K) : OnePoint K), ∞} ≃* Kˣ :=
  ((MonoidHom.ofInjective unitsToPGL_injective).trans
    (MulEquiv.subgroupCongr range_unitsToPGL)).symm

/-- The element fixing `0` and `∞` attached to a unit `a` acts as the dilation `z ↦ a * z`. -/
@[simp]
theorem pglFixingZeroInftyEquiv_symm_smul_coe (a : Kˣ) (z : K) :
    (pglFixingZeroInftyEquiv.symm a : PGL(2, K)) • (z : OnePoint K) =
      ((a * z : K) : OnePoint K) :=
  unitsToPGL_smul_coe a z

/-- The element fixing `0` and `∞` attached to a unit fixes `∞`. -/
@[simp]
theorem pglFixingZeroInftyEquiv_symm_smul_infty (a : Kˣ) :
    (pglFixingZeroInftyEquiv.symm a : PGL(2, K)) • (∞ : OnePoint K) = ∞ :=
  affineToPGL_smul_infty _

/-- An element fixing `0` and `∞` acts as the dilation by the attached unit. -/
@[simp]
theorem coe_pglFixingZeroInftyEquiv_mul
    (g : fixingSubgroup PGL(2, K) {((0 : K) : OnePoint K), ∞}) (z : K) :
    (((pglFixingZeroInftyEquiv g : K) * z : K) : OnePoint K) =
      (g : PGL(2, K)) • (z : OnePoint K) := by
  conv_rhs => rw [← pglFixingZeroInftyEquiv.symm_apply_apply g]
  rw [pglFixingZeroInftyEquiv_symm_smul_coe]

/-! ### Three points -/

/-- **The subgroup of `PGL(2, K)` fixing three distinct points of the projective line is
trivial.** -/
theorem fixingSubgroup_pgl_eq_bot {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : fixingSubgroup PGL(2, K) {x, y, z} = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  simp only [mem_fixingSubgroup_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq] at hg
  obtain ⟨h, hh, huniq⟩ := existsUnique_pgl_smul_zero_one_infty_eq hxy hxz hyz
  have hgh : g * h = h := huniq _ <| by simp only [mul_smul, hh.1, hh.2.1, hh.2.2, hg, and_self]
  simpa using hgh

/-! ### Two points -/

/-- A matrix fixes the point `0` of the projective line exactly when its upper right entry
vanishes. The companion for the point `∞` is Mathlib's `OnePoint.smul_infty_eq_self_iff`. -/
theorem smul_zero_eq_self_iff {g : GL (Fin 2) K} :
    g • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ↔ g 0 1 = 0 := by
  have hdet := g.det_ne_zero
  rw [det_fin_two] at hdet
  rw [smul_some_eq_ite]
  split_ifs with h <;> simp_all

/-- **Two matrices fixing the same two points commute.** If two distinct points of the projective
line are fixed by both `A` and `B` in `GL(2, K)`, then `A` and `B` commute: they are diagonal in a
common basis. -/
theorem commute_of_smul_eq_of_smul_eq {x y : OnePoint K} (hxy : x ≠ y) {A B : GL (Fin 2) K}
    (hAx : A • x = x) (hAy : A • y = y) (hBx : B • x = x) (hBy : B • y = y) : Commute A B := by
  obtain ⟨τ, -, rfl, rfl⟩ := exists_smul_zero_infty_eq hxy
  -- Conjugation by `τ⁻¹` moves the two points to `0` and `∞`, and makes both matrices diagonal.
  have key {C : GL (Fin 2) K} (h0 : C • τ • ((0 : K) : OnePoint K) = τ • ((0 : K) : OnePoint K))
      (hi : C • τ • (∞ : OnePoint K) = τ • ∞) :
      (τ⁻¹ * C * τ) 0 1 = 0 ∧ (τ⁻¹ * C * τ) 1 0 = 0 := by
    rw [← smul_zero_eq_self_iff, ← smul_infty_eq_self_iff]
    simp only [mul_smul, h0, hi, inv_smul_smul, and_self]
  have hA := key hAx hAy
  have hB := key hBx hBy
  rw [← Commute.conj_iff τ⁻¹, inv_inv]
  generalize τ⁻¹ * A * τ = A' at *
  generalize τ⁻¹ * B * τ = B' at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB, mul_comm]

section Pair

open scoped Pointwise

variable (x : OnePoint K) {y : OnePoint K}

/-- The projective split Cartan is isomorphic to the multiplicative group of the field. -/
theorem nonempty_fixingSubgroup_pgl_pair_mulEquiv_units (hxy : x ≠ y) :
    Nonempty (fixingSubgroup PGL(2, K) {x, y} ≃* Kˣ) := by
  obtain ⟨g, -, hx, hy⟩ := exists_smul_zero_infty_eq hxy
  have h : ProjGenLinGroup.mk g • ({((0 : K) : OnePoint K), ∞} : Set (OnePoint K)) =
      {x, y} := by rw [Set.smul_set_insert, Set.smul_set_singleton, pglMk_smul, pglMk_smul, hx, hy]
  exact ⟨(SubMulAction.fixingSubgroupEquivFixingSubgroup h).symm.trans pglFixingZeroInftyEquiv⟩

/-- The order of the projective split Cartan, with both sides zero for infinite fields. -/
theorem natCard_fixingSubgroup_pgl_pair (hxy : x ≠ y) :
    Nat.card (fixingSubgroup PGL(2, K) {x, y}) = Nat.card K - 1 := by
  obtain ⟨e⟩ := x.nonempty_fixingSubgroup_pgl_pair_mulEquiv_units hxy
  rw [Nat.card_congr e.toEquiv, Nat.card_units]

/-- The projective split Cartan over a finite field is cyclic. -/
theorem isCyclic_fixingSubgroup_pgl_pair [Finite K] (hxy : x ≠ y) :
    IsCyclic (fixingSubgroup PGL(2, K) {x, y}) := by
  obtain ⟨e⟩ := x.nonempty_fixingSubgroup_pgl_pair_mulEquiv_units hxy
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- The projective split Cartan is trivial exactly over the two-element field. -/
theorem fixingSubgroup_pgl_pair_eq_bot_iff (hxy : x ≠ y) :
    fixingSubgroup PGL(2, K) {x, y} = ⊥ ↔ Nat.card K = 2 := by
  rw [Subgroup.eq_bot_iff_card, x.natCard_fixingSubgroup_pgl_pair hxy]
  omega

/-- Away from the two-element field the projective split Cartan recovers its pair of points. -/
theorem fixedPoints_fixingSubgroup_pgl_pair (hxy : x ≠ y) (hK : Nat.card K ≠ 2) :
    fixedPoints (fixingSubgroup PGL(2, K) {x, y}) (OnePoint K) = {x, y} := by
  ext z
  rw [mem_fixedPoints_iff_le_stabilizer]
  constructor
  · intro hz
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    apply hK
    apply (x.fixingSubgroup_pgl_pair_eq_bot_iff hxy).mp
    apply le_bot_iff.mp
    rw [← fixingSubgroup_pgl_eq_bot hxy (Ne.symm h.1) (Ne.symm h.2)]
    intro g hg
    have gz := mem_stabilizer_iff.mp (hz hg)
    simp only [mem_fixingSubgroup_iff, Set.forall_mem_insert, Set.forall_mem_singleton] at hg ⊢
    exact ⟨hg.1, hg.2, gz⟩
  · exact fun hz _ hg ↦ mem_stabilizer_iff.mpr ((mem_fixingSubgroup_iff _).mp hg z hz)

end Pair

/-! ### Transfer along the projective group maps -/

/-- The projection `GL(2, K) → PGL(2, K)` pulls the stabilizer of a point back to its stabilizer
in `GL(2, K)`. -/
@[simp]
theorem comap_mk_stabilizer (x : OnePoint K) :
    (stabilizer PGL(2, K) x).comap ProjGenLinGroup.mk = stabilizer (GL (Fin 2) K) x := by
  ext g
  simp [pglMk_smul]

/-- The preimage of a projective pointwise stabilizer fixes the same lines. -/
@[simp]
theorem _root_.Set.comap_mk_fixingSubgroup (s : Set (OnePoint K)) :
    (fixingSubgroup PGL(2, K) s).comap ProjGenLinGroup.mk =
      fixingSubgroup (GL (Fin 2) K) s := by
  ext g
  simp [mem_fixingSubgroup_iff, pglMk_smul]

/-- Projectivization takes a pointwise stabilizer onto the projective pointwise stabilizer. -/
@[simp]
theorem _root_.Set.map_mk_fixingSubgroup (s : Set (OnePoint K)) :
    (fixingSubgroup (GL (Fin 2) K) s).map ProjGenLinGroup.mk =
      fixingSubgroup PGL(2, K) s := by
  rw [← Set.comap_mk_fixingSubgroup, Subgroup.map_comap_eq_self_of_surjective
    ProjGenLinGroup.mk_surjective]

/-- In particular, the image of a split Cartan normalizer is the normalizer of its image. -/
@[simp]
theorem _root_.Set.map_mk_normalizer_fixingSubgroup (s : Set (OnePoint K)) :
    (Subgroup.normalizer (fixingSubgroup (GL (Fin 2) K) s)).map ProjGenLinGroup.mk =
      Subgroup.normalizer (fixingSubgroup PGL(2, K) s : Set PGL(2, K)) := by
  rw [← Set.comap_mk_fixingSubgroup, ← Subgroup.comap_normalizer_eq_of_surjective _
    ProjGenLinGroup.mk_surjective, Subgroup.map_comap_eq_self_of_surjective
    ProjGenLinGroup.mk_surjective]

/-- The inclusion `PSL(2, K) → PGL(2, K)` pulls the stabilizer of a point back to its stabilizer
in `PSL(2, K)`. -/
@[simp]
theorem comap_toPGL_stabilizer (x : OnePoint K) :
    (stabilizer PGL(2, K) x).comap ProjectiveSpecialLinearGroup.toPGL = stabilizer PSL(2, K) x := by
  ext g
  simp [ProjectiveSpecialLinearGroup.toPGL_smul]

/-- The inclusion `PSL(2, K) → PGL(2, K)` pulls the subgroup fixing a set back to the subgroup of
`PSL(2, K)` fixing it. -/
@[simp]
theorem comap_toPGL_fixingSubgroup (s : Set (OnePoint K)) :
    (fixingSubgroup PGL(2, K) s).comap ProjectiveSpecialLinearGroup.toPGL =
      fixingSubgroup PSL(2, K) s := by
  ext g
  simp [mem_fixingSubgroup_iff, ProjectiveSpecialLinearGroup.toPGL_smul]

/-- **The subgroup of `PSL(2, K)` fixing three distinct points of the projective line is
trivial**, over every field. -/
theorem fixingSubgroup_psl_eq_bot {x y z : OnePoint K} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : fixingSubgroup PSL(2, K) {x, y, z} = ⊥ := by
  rw [← comap_toPGL_fixingSubgroup, fixingSubgroup_pgl_eq_bot hxy hxz hyz,
    MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff _).2
      ProjectiveSpecialLinearGroup.toPGL_injective]

section Roots

variable (hK : ∀ r : Kˣ, ∃ k : Kˣ, k ^ 2 = r)
include hK

/-- **The stabilizer of `∞` in `PSL(2, K)` is the affine group of the line** when every unit of
`K` is a square, as for the automorphisms `PSL(2, ℂ)` of the Riemann sphere. An element fixing `∞`
is sent to the affine map by which it acts on the affine part `K`
(`OnePoint.coe_pslStabilizerInftyEquiv_apply`). -/
noncomputable def pslStabilizerInftyEquiv :
    stabilizer PSL(2, K) (∞ : OnePoint K) ≃* (K ≃ᵃ[K] K) :=
  (MulEquiv.subgroupCongr (comap_toPGL_stabilizer ∞).symm).trans
    ((MulEquiv.ofBijective _ (ProjectiveSpecialLinearGroup.bijective_toPGL_subgroupComap_of_roots
        (by simpa using hK) _)).trans
      pglStabilizerInftyEquiv)

/-- The affine map attached to an element of the stabilizer of `∞` in `PSL(2, K)` is its action on
the affine part of the projective line. -/
@[simp]
theorem coe_pslStabilizerInftyEquiv_apply (g : stabilizer PSL(2, K) (∞ : OnePoint K)) (z : K) :
    (pslStabilizerInftyEquiv hK g z : OnePoint K) = (g : PSL(2, K)) • (z : OnePoint K) := by
  simp only [pslStabilizerInftyEquiv, MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
    coe_pglStabilizerInftyEquiv_apply]
  exact ProjectiveSpecialLinearGroup.toPGL_smul (g : PSL(2, K)) (z : OnePoint K)

/-- The element of the stabilizer of `∞` in `PSL(2, K)` attached to an affine map acts on the
affine part of the projective line as the map does. -/
@[simp]
theorem pslStabilizerInftyEquiv_symm_smul_coe (φ : K ≃ᵃ[K] K) (z : K) :
    ((pslStabilizerInftyEquiv hK).symm φ : PSL(2, K)) • (z : OnePoint K) = (φ z : OnePoint K) := by
  rw [← coe_pslStabilizerInftyEquiv_apply hK, MulEquiv.apply_symm_apply]

/-- **The subgroup of `PSL(2, K)` fixing `0` and `∞` is the group of dilations** when every unit
of `K` is a square. An element fixing `0` and `∞` acts on the affine part of the projective line
as `z ↦ a * z` for a unique unit `a` (`OnePoint.coe_pslFixingZeroInftyEquiv_mul`). -/
noncomputable def pslFixingZeroInftyEquiv :
    fixingSubgroup PSL(2, K) {((0 : K) : OnePoint K), ∞} ≃* Kˣ :=
  (MulEquiv.subgroupCongr (comap_toPGL_fixingSubgroup _).symm).trans
    ((MulEquiv.ofBijective _ (ProjectiveSpecialLinearGroup.bijective_toPGL_subgroupComap_of_roots
        (by simpa using hK) _)).trans
      pglFixingZeroInftyEquiv)

/-- An element of `PSL(2, K)` fixing `0` and `∞` acts as the dilation by the attached unit. -/
@[simp]
theorem coe_pslFixingZeroInftyEquiv_mul
    (g : fixingSubgroup PSL(2, K) {((0 : K) : OnePoint K), ∞}) (z : K) :
    (((pslFixingZeroInftyEquiv hK g : K) * z : K) : OnePoint K) =
      (g : PSL(2, K)) • (z : OnePoint K) := by
  simp only [pslFixingZeroInftyEquiv, MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
    coe_pglFixingZeroInftyEquiv_mul]
  exact ProjectiveSpecialLinearGroup.toPGL_smul (g : PSL(2, K)) (z : OnePoint K)

/-- The element of `PSL(2, K)` fixing `0` and `∞` attached to a unit `a` acts as the dilation
`z ↦ a * z`. -/
@[simp]
theorem pslFixingZeroInftyEquiv_symm_smul_coe (a : Kˣ) (z : K) :
    ((pslFixingZeroInftyEquiv hK).symm a : PSL(2, K)) • (z : OnePoint K) =
      ((a * z : K) : OnePoint K) := by
  rw [← coe_pslFixingZeroInftyEquiv_mul hK, MulEquiv.apply_symm_apply]

end Roots

end OnePoint
