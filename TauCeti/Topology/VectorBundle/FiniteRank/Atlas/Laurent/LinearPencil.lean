/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.IsIso
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.SpectralProjector.Splitting
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.LinearLoop
import TauCeti.LinearAlgebra.Eigenspace.Aeval
import TauCeti.LinearAlgebra.Eigenspace.GeneralLinearGroup
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart

/-!
# Invertible linear pencils over a circle and their spectral splitting

Let `E` and `F` be complex vector bundles over `X` and `a, b : E ⟶ F` bundle maps. The linear
pencil `z a + b` (`TauCeti.FiniteRankAtlas.linearPencilHom`) is a bundle map between the pullbacks
of `E` and `F` to `X × S¹`, where `z` is the coordinate of the circle. If it is invertible, it
splits `E` into an inner and an outer spectral subbundle. When `a` is invertible, these belong to
the eigenvalues of `-a⁻¹ b` inside and outside the unit circle.

## The splitting without a normalization

The coefficient `a` of an invertible pencil need not be invertible, but the value `a + b` at `z = 1`
is. So the pencil is `a + b` after `1 + (z - 1) S`, for the endomorphism `S = (a + b)⁻¹ a` of `E`
(`TauCeti.FiniteRankAtlas.pencilOperator`). On an eigenvector of `S` for `ν`, the second factor
vanishes exactly for `ν = (1 - z)⁻¹`. The map `z ↦ (1 - z)⁻¹` sends the unit circle without `1` to
the line `re w = 1 / 2` and the open unit disc to the half-plane `re w > 1 / 2`. Hence `S` has no
eigenvalue on that line, and the half-plane and its complement split `E`.

The pencils, the operator `S` and the spectral projectors are treated over an arbitrary base `X`.
The spectral subbundles, and the results on them, need a base over which idempotent endomorphisms of
bundles split, such as a compact Hausdorff space (`TauCeti.FiniteRankAtlas.isIdempotentComplete`).

## Comparison with the disc

The usual reduction replaces `z a + b` by `z (a + t b) + (t a + b)`, with `t < 1` close to `1`. Its
leading coefficient is invertible on a compact base for `t` close to `1`, and it differs from
`z a + b` by a Möbius transformation of the circle and a nonvanishing factor. One then takes the
Riesz projector of `-(a + t b)⁻¹ (t a + b)` for the unit disc. We prove that this projector is that
of `S` for the half-plane, for every real `t` with `|t| < 1` and `a + t b` invertible. In particular
it is the same for all such `t`.

## Main definitions

* `TauCeti.FiniteRankAtlas.linearPencilHom`: the pencil `z a + b`.
* `TauCeti.FiniteRankAtlas.pencilOperator`: the endomorphism `(a + b)⁻¹ a` of `E`.
* `TauCeti.FiniteRankAtlas.linearPencilInner`, `TauCeti.FiniteRankAtlas.linearPencilOuter`: the two
  spectral subbundles of `E`.

## Main results

* `TauCeti.FiniteRankAtlas.isIso_linearPencilHom_iff_spectrumAvoids_pencilOperator`: if `a + b` is
  an isomorphism, the pencil is invertible exactly when its operator has no eigenvalue with real
  part `1 / 2`.
* `TauCeti.FiniteRankAtlas.smul_add_moebius`: the circle Möbius identity
  `z (a + t b) + (t a + b) = (1 + t z) (m a + b)` with `m = (z + t) / (1 + t z)`.
* `TauCeti.FiniteRankAtlas.isIso_linearPencilHom_moebius`: the pencil `z (a + t b) + (t a + b)` is
  invertible if `z a + b` is, for real `t` with `|t| ≠ 1`.
* `TauCeti.FiniteRankAtlas.eventually_isIso_add_smul`: over a compact base, `a + t b` is invertible
  for `t` close to `1` if `a + b` is invertible.
* `TauCeti.FiniteRankAtlas.spectralProjector_pencilOperator_eq_ball`,
  `TauCeti.FiniteRankAtlas.spectralProjector_neg_comp_inv_moebius_ball`: the comparison with the
  Riesz projectors for the unit disc.
* `TauCeti.FiniteRankAtlas.linearPencilHom_spectralRestrict_comp`,
  `TauCeti.FiniteRankAtlas.linearPencilHom_comp_pullbackMap_spectralRetract_r`: the splitting of `E`
  carries `z a + b` to the pencils `z S + (1 - S)` of the restrictions of its operator.
* `TauCeti.FiniteRankAtlas.linearPencilInnerIsoOfIso`,
  `TauCeti.FiniteRankAtlas.linearPencilInnerPullbackIso`,
  `TauCeti.FiniteRankAtlas.linearPencilInnerBiprodIso`: the inner spectral subbundle is compatible
  with isomorphisms, pullbacks and direct sums.
* `TauCeti.FiniteRankAtlas.nonempty_linearPencilInner_iso_biprod_of_splitting`: additivity of the
  inner spectral subbundle for a pencil of maps of split short complexes.
* `TauCeti.FiniteRankAtlas.linearPencilInnerZeroRightIso`,
  `TauCeti.FiniteRankAtlas.isZero_linearPencilInner_zero_left`: the inner spectral subbundle of the
  pencil `z a` is the whole bundle, and that of a constant pencil is zero.

## Implementation notes

The fibre over `(x, z)` of the pullback of `E` to `X × S¹` is that of `E` over `x`, and the fibre
over `y` of the pullback along `h : Y → X` is that over `h y`, in both cases literally, but only
after unfolding `pullback`. Statements and proofs below use this where they compare fibre maps of
pencils with those of their coefficients; there, lemmas are applied by unification, as terms, rather
than by `rw`.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta Math. 112
  (1964), 229–247, §4.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Metric Module.End Topology

namespace TauCeti.FiniteRankAtlas

universe u w

variable {X : Type u} [TopologicalSpace X] {E F E' F' : FiniteRankAtlas ℂ X}

/-! ### Linear pencils -/

/-- The linear pencil `z a + b` with coefficients the bundle maps `a, b : E ⟶ F`, as a bundle map
between the pullbacks of `E` and `F` to `X × S¹`, where `z` is the coordinate of the circle. -/
noncomputable def linearPencilHom (a b : E ⟶ F) :
    E.pullback (ContinuousMap.fst : C(X × Circle, X)) ⟶ F.pullback ContinuousMap.fst :=
  circlePow X 1 • pullbackMap .fst a + pullbackMap .fst b

theorem linearPencilHom_def (a b : E ⟶ F) :
    linearPencilHom a b = circlePow X 1 • pullbackMap .fst a + pullbackMap .fst b := (rfl)

/-- A linear pencil is a Laurent polynomial with coefficients in degrees `0` and `1`. -/
theorem linearPencilHom_eq_laurentHom (a b : E ⟶ F) :
    linearPencilHom a b = laurentHom (.single 1 a + .single 0 b) := by
  simp [linearPencilHom_def]

/-- The fibre map of the pencil `z a + b` over `(x, z)` is its value at `z`. -/
@[simp] theorem fiberMap_linearPencilHom (a b : E ⟶ F) (x : X) (z : Circle) :
    (linearPencilHom a b).fiberMap (x, z) = (z : ℂ) • a.fiberMap x + b.fiberMap x := by
  have h : ((.single 1 a + .single 0 b : ℤ →₀ (E ⟶ F)).sum fun k f ↦ (z : ℂ) ^ k • f.fiberMap x) =
      (z : ℂ) • a.fiberMap x + b.fiberMap x := by
    rw [Finsupp.sum_add_index' (by simp) (by simp)]
    simp
  rw [linearPencilHom_eq_laurentHom]
  -- The fibre over `(x, z)` is that over `x` only by unfolding `pullback`, so the lemma is applied
  -- by unification.
  exact (fiberMap_laurentHom _ x z).trans h

/-- The value of the pencil `z a + b` at a point `z` of the circle. -/
@[simp] theorem sliceHom_linearPencilHom (z : Circle) (a b : E ⟶ F) :
    sliceHom z (linearPencilHom a b) = algebraMap ℂ C(X, ℂ) z • a + b := by
  rw [linearPencilHom_eq_laurentHom, sliceHom_laurentHom,
    Finsupp.sum_add_index' (by simp) (by simp)]
  simp

/-- A pencil is invertible exactly when all its values are bijective. -/
theorem isIso_linearPencilHom_iff {a b : E ⟶ F} :
    IsIso (linearPencilHom a b) ↔
      ∀ x (z : Circle), Function.Bijective ((z : ℂ) • a.fiberMap x + b.fiberMap x) := by
  simp only [isIso_iff_bijective, Prod.forall, fiberMap_linearPencilHom]
  -- The two sides differ in the fibres over `(x, z)` and over `x`, which agree by unfolding
  -- `pullback`.
  exact Iff.rfl

/-- A pencil is invertible exactly when all its values are isomorphisms. -/
theorem isIso_linearPencilHom_iff_forall_isIso {a b : E ⟶ F} :
    IsIso (linearPencilHom a b) ↔ ∀ z : Circle, IsIso (algebraMap ℂ C(X, ℂ) z • a + b) := by
  rw [isIso_linearPencilHom_iff, forall_comm]
  simp only [isIso_iff_bijective, fiberMap_add, fiberMap_smul, algebraMap_apply,
    Algebra.algebraMap_self_apply]

/-- The value `a + b` at `z = 1` of an invertible pencil `z a + b` is an isomorphism. -/
instance isIso_add_of_isIso_linearPencilHom (a b : E ⟶ F) [IsIso (linearPencilHom a b)] :
    IsIso (a + b) := by
  simpa using isIso_linearPencilHom_iff_forall_isIso.1 ‹_› 1

/-- Composing a pencil with a bundle map from `X` composes its coefficients. -/
@[reassoc (attr := simp)]
theorem linearPencilHom_comp_pullbackMap (a b : E ⟶ F) (g : F ⟶ F') :
    linearPencilHom a b ≫ pullbackMap .fst g = linearPencilHom (a ≫ g) (b ≫ g) := by
  simp [linearPencilHom_eq_laurentHom, Finsupp.mapRange_add, -map_add]

/-- Precomposing a pencil with a bundle map from `X` precomposes its coefficients. -/
@[reassoc (attr := simp)]
theorem pullbackMap_comp_linearPencilHom (g : E' ⟶ E) (a b : E ⟶ F) :
    pullbackMap .fst g ≫ linearPencilHom a b = linearPencilHom (g ≫ a) (g ≫ b) := by
  simp [linearPencilHom_eq_laurentHom, Finsupp.mapRange_add, -map_add]

/-- Bundle maps over `X` that intertwine the coefficients of two pencils intertwine the pencils. -/
@[reassoc]
theorem linearPencilHom_comp_pullbackMap_of_comp_eq {a b : E ⟶ F} {a' b' : E' ⟶ F'} {g : E ⟶ E'}
    {g' : F ⟶ F'} (ha : a ≫ g' = g ≫ a') (hb : b ≫ g' = g ≫ b') :
    linearPencilHom a b ≫ pullbackMap .fst g' = pullbackMap .fst g ≫ linearPencilHom a' b' := by
  rw [linearPencilHom_comp_pullbackMap, pullbackMap_comp_linearPencilHom, ha, hb]

/-- A linear pencil determines its coefficients. -/
@[simp]
theorem linearPencilHom_inj {a b a' b' : E ⟶ F} :
    linearPencilHom a b = linearPencilHom a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [linearPencilHom_eq_laurentHom, linearPencilHom_eq_laurentHom,
    laurentHom_injective.eq_iff] at h
  exact ⟨by simpa using DFunLike.congr_fun h 1, by simpa using DFunLike.congr_fun h 0⟩

/-- Bundle maps over `X` intertwine two pencils exactly when they intertwine their coefficients. -/
theorem linearPencilHom_comp_pullbackMap_eq_iff {a b : E ⟶ F} {a' b' : E' ⟶ F'} {g : E ⟶ E'}
    {g' : F ⟶ F'} :
    linearPencilHom a b ≫ pullbackMap .fst g' = pullbackMap .fst g ≫ linearPencilHom a' b' ↔
      a ≫ g' = g ≫ a' ∧ b ≫ g' = g ≫ b' := by
  rw [linearPencilHom_comp_pullbackMap, pullbackMap_comp_linearPencilHom, linearPencilHom_inj]

/-- Pulling a pencil back along `h : Y → X` pulls back its coefficients. -/
@[simp] theorem pullbackMap_linearPencilHom {Y : Type w} [TopologicalSpace Y] (h : C(Y, X))
    (a b : E ⟶ F) :
    pullbackMap (h.prodMap (.id Circle)) (linearPencilHom a b) =
      linearPencilHom (pullbackMap h a) (pullbackMap h b) := by
  rw [linearPencilHom_eq_laurentHom, linearPencilHom_eq_laurentHom]
  -- Both sides are maps between the pullbacks of `E` and `F` along `(y, z) ↦ h y`, which agree
  -- literally by `pullback_comp`, so the lemma is applied by unification.
  refine (pullbackMap_laurentHom h _).trans (congrArg laurentHom ?_)
  rw [Finsupp.mapRange_add (pullbackMap_add h), Finsupp.mapRange_single, Finsupp.mapRange_single]

/-- The pullback of an invertible pencil is invertible. -/
instance isIso_linearPencilHom_pullbackMap {Y : Type w} [TopologicalSpace Y] (h : C(Y, X))
    (a b : E ⟶ F) [IsIso (linearPencilHom a b)] :
    IsIso (linearPencilHom (pullbackMap h a) (pullbackMap h b)) := by
  refine isIso_linearPencilHom_iff.2 fun y z ↦ ?_
  rw [fiberMap_pullbackMap, fiberMap_pullbackMap]
  -- The fibres over `y` are those of `E` and `F` over `h y` by unfolding `pullback`.
  exact isIso_linearPencilHom_iff.1 ‹_› (h y) z

/-- The direct sum of two invertible pencils is invertible. -/
instance isIso_linearPencilHom_biprodMap (a b : E ⟶ F) (a' b' : E' ⟶ F')
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] :
    IsIso (linearPencilHom (biprod.map a a') (biprod.map b b')) := by
  refine isIso_linearPencilHom_iff_forall_isIso.2 fun z ↦ ?_
  have := isIso_linearPencilHom_iff_forall_isIso.1 ‹IsIso (linearPencilHom a b)› z
  have := isIso_linearPencilHom_iff_forall_isIso.1 ‹IsIso (linearPencilHom a' b')› z
  have h : algebraMap ℂ C(X, ℂ) z • biprod.map a a' =
      biprod.map (algebraMap ℂ C(X, ℂ) z • a) (algebraMap ℂ C(X, ℂ) z • a') := by
    apply biprod.hom_ext <;> simp
  rw [h]
  infer_instance

/-! ### The operator of a pencil -/

/-- The endomorphism `(a + b)⁻¹ a` of `E` attached to a pencil `z a + b` from `E` to `F` whose value
`a + b` at `z = 1` is an isomorphism, for instance to an invertible pencil. The pencil is `a + b`
after `1 + (z - 1) S`, where `S` is this endomorphism. -/
noncomputable def pencilOperator (a b : E ⟶ F) [IsIso (a + b)] : E ⟶ E :=
  a ≫ inv (a + b)

theorem pencilOperator_def (a b : E ⟶ F) [IsIso (a + b)] :
    pencilOperator a b = a ≫ inv (a + b) := (rfl)

-- This lemma and the next are not simp lemmas: `Preadditive.comp_add` rewrites their left sides.
/-- The operator `S = (a + b)⁻¹ a` of a pencil satisfies `(a + b) S = a`. -/
@[reassoc]
theorem pencilOperator_comp_add (a b : E ⟶ F) [IsIso (a + b)] :
    pencilOperator a b ≫ (a + b) = a := by
  rw [pencilOperator_def, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The operator `S = (a + b)⁻¹ a` of a pencil satisfies `(a + b) (1 - S) = b`. -/
@[reassoc]
theorem id_sub_pencilOperator_comp_add (a b : E ⟶ F) [IsIso (a + b)] :
    (𝟙 E - pencilOperator a b) ≫ (a + b) = b := by
  rw [Preadditive.sub_comp, pencilOperator_comp_add, Category.id_comp, add_sub_cancel_left]

/-- An endomorphism `S` with `a = (a + b) S` is the operator of the pencil `z a + b`. -/
theorem eq_pencilOperator_iff {a b : E ⟶ F} [IsIso (a + b)] {S : E ⟶ E} :
    S = pencilOperator a b ↔ S ≫ (a + b) = a := by
  rw [← cancel_mono (a + b), pencilOperator_comp_add]

/-- The operator of a pencil is natural for bundle maps that intertwine the coefficients. -/
@[reassoc]
theorem pencilOperator_comp_of_comp_eq {a b : E ⟶ F} {a' b' : E' ⟶ F'}
    [IsIso (a + b)] [IsIso (a' + b')] {g : E ⟶ E'} {g' : F ⟶ F'}
    (ha : a ≫ g' = g ≫ a') (hb : b ≫ g' = g ≫ b') :
    pencilOperator a b ≫ g = g ≫ pencilOperator a' b' := by
  have h : (a + b) ≫ g' = g ≫ (a' + b') := by
    rw [Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  rw [← cancel_mono (a' + b'), Category.assoc, Category.assoc, pencilOperator_comp_add, ← h,
    pencilOperator_comp_add_assoc, ha]

-- The left side needs that `pullbackMap h a + pullbackMap h b` is an isomorphism, which is the
-- instance `isIso_pullbackMap_add_pullbackMap`.
/-- The operator of the pulled-back pencil is the pullback of the operator. -/
@[simp] theorem pencilOperator_pullbackMap {Y : Type w} [TopologicalSpace Y] (h : C(Y, X))
    (a b : E ⟶ F) [IsIso (a + b)] :
    pencilOperator (pullbackMap h a) (pullbackMap h b) = pullbackMap h (pencilOperator a b) :=
  (eq_pencilOperator_iff.2 (by
    rw [← pullbackMap_add, ← pullbackMap_comp, pencilOperator_comp_add])).symm

-- The left side needs that `biprod.map a a' + biprod.map b b'` is an isomorphism, which is the
-- instance `Preadditive.isIso_biprod_map_add_biprod_map`.
/-- The operator of a direct sum of pencils is the direct sum of the operators. -/
@[simp] theorem pencilOperator_biprodMap (a b : E ⟶ F) (a' b' : E' ⟶ F')
    [IsIso (a + b)] [IsIso (a' + b')] :
    pencilOperator (biprod.map a a') (biprod.map b b') =
      biprod.map (pencilOperator a b) (pencilOperator a' b') :=
  biprod.hom_ext _ _
    ((pencilOperator_comp_of_comp_eq (biprod.map_fst ..) (biprod.map_fst ..)).trans
      (biprod.map_fst ..).symm)
    ((pencilOperator_comp_of_comp_eq (biprod.map_snd ..) (biprod.map_snd ..)).trans
      (biprod.map_snd ..).symm)

/-- A pencil is the pencil `z S + (1 - S)` of its operator `S`, followed by `a + b`. -/
theorem linearPencilHom_pencilOperator_comp (a b : E ⟶ F) [IsIso (a + b)] :
    linearPencilHom (pencilOperator a b) (𝟙 E - pencilOperator a b) ≫ pullbackMap .fst (a + b) =
      linearPencilHom a b := by
  rw [linearPencilHom_comp_pullbackMap, pencilOperator_comp_add, id_sub_pencilOperator_comp_add]

/-- The pencil `z S + (1 - S)` of an endomorphism `S` is invertible exactly when `S` has no
eigenvalue with real part `1 / 2` on a fibre. -/
theorem isIso_linearPencilHom_id_sub_iff {S : E ⟶ E} :
    IsIso (linearPencilHom S (𝟙 E - S)) ↔ SpectrumAvoids S {w | w.re = 1 / 2} := by
  have h (z : ℂ) : algebraMap ℂ C(X, ℂ) z • S + (𝟙 E - S) =
      algebraMap ℂ C(X, ℂ) (z - 1) • S + (1 : C(X, ℂ)) • 𝟙 E := by
    rw [map_sub, map_one, sub_smul, one_smul, one_smul]
    abel
  simp only [isIso_linearPencilHom_iff_forall_isIso, h, isIso_smul_add_smul_id_iff,
    spectrumAvoids_iff_not_hasEigenvalue, algebraMap_apply, Algebra.algebraMap_self_apply,
    one_apply]
  exact ⟨fun H x ν hν hS ↦ forall_one_add_sub_one_mul_ne_zero_iff.1
      (fun z hz h0 ↦ H ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ x ν hS ((add_comm _ _).trans h0)) hν,
    fun H z x ν hS h0 ↦ forall_one_add_sub_one_mul_ne_zero_iff.2 (fun hν ↦ H x ν hν hS)
      z z.norm_coe ((add_comm _ _).trans h0)⟩

/-- If `a + b` is an isomorphism, the pencil `z a + b` is invertible exactly when its operator
`(a + b)⁻¹ a` has no eigenvalue with real part `1 / 2` on a fibre. -/
theorem isIso_linearPencilHom_iff_spectrumAvoids_pencilOperator (a b : E ⟶ F) [IsIso (a + b)] :
    IsIso (linearPencilHom a b) ↔ SpectrumAvoids (pencilOperator a b) {w | w.re = 1 / 2} := by
  rw [← isIso_linearPencilHom_id_sub_iff, ← linearPencilHom_pencilOperator_comp a b,
    isIso_comp_right_iff]

/-- The operator of an invertible pencil has no eigenvalue on the boundary line of the half-plane
`re w > 1 / 2`. -/
theorem spectrumAvoids_pencilOperator (a b : E ⟶ F) [IsIso (linearPencilHom a b)] :
    SpectrumAvoids (pencilOperator a b) (frontier {w | 1 / 2 < w.re}) := by
  rw [Complex.frontier_setOfPred_lt_re]
  exact (isIso_linearPencilHom_iff_spectrumAvoids_pencilOperator a b).1 ‹_›

/-! ### The disc and Möbius normalizations -/

section Normalization

variable (a b : E ⟶ F)

/-- If `a` is an isomorphism, the pencil `z a + b` is invertible exactly when `-a⁻¹ b` has no
eigenvalue on the unit circle. -/
theorem isIso_linearPencilHom_iff_spectrumAvoids_sphere [IsIso a] :
    IsIso (linearPencilHom a b) ↔ SpectrumAvoids (-(b ≫ inv a)) (sphere 0 1) := by
  have h (z : ℂ) : algebraMap ℂ C(X, ℂ) z • a + b =
      ((-1 : C(X, ℂ)) • (-(b ≫ inv a)) + algebraMap ℂ C(X, ℂ) z • 𝟙 E) ≫ a := by
    simp [add_comm]
  simp only [isIso_linearPencilHom_iff_forall_isIso, h, isIso_comp_right_iff,
    isIso_smul_add_smul_id_iff, spectrumAvoids_iff_not_hasEigenvalue, algebraMap_apply,
    Algebra.algebraMap_self_apply]
  refine ⟨fun H x ν hν hS ↦ H ⟨ν, hν⟩ x ν hS (by simp), fun H z x ν hS h0 ↦ H x ν ?_ hS⟩
  have : ν = z := by simpa [neg_add_eq_zero] using h0
  exact this ▸ z.property

/-- If `z a + b` is invertible and `a` is an isomorphism, `-a⁻¹ b` has no eigenvalue on the boundary
of the unit disc. -/
theorem spectrumAvoids_neg_comp_inv_frontier_ball [IsIso (linearPencilHom a b)] [IsIso a] :
    SpectrumAvoids (-(b ≫ inv a)) (frontier (ball 0 1)) :=
  ((isIso_linearPencilHom_iff_spectrumAvoids_sphere a b).1 ‹_›).mono frontier_ball_subset_sphere

/-- If `a` is an isomorphism, the spectral projector of the operator `(a + b)⁻¹ a` of the pencil
`z a + b` for the half-plane `re w > 1 / 2` is the spectral projector of `-a⁻¹ b` for the open unit
disc. The eigenvalues of `-a⁻¹ b` are the points at which `z a + b` is not invertible. -/
theorem spectralProjector_pencilOperator_eq_ball [IsIso (linearPencilHom a b)] [IsIso a] :
    spectralProjector (pencilOperator a b) {w | 1 / 2 < w.re} (spectrumAvoids_pencilOperator a b) =
      spectralProjector (-(b ≫ inv a)) (ball 0 1)
        (spectrumAvoids_neg_comp_inv_frontier_ball a b) := by
  -- The operator `S` has inverse `1 - T`, where `T = -a⁻¹ b`.
  have hT : 𝟙 E - -(b ≫ inv a) = (a + b) ≫ inv a := by simp
  have h₁ : pencilOperator a b ≫ (𝟙 E - -(b ≫ inv a)) = 𝟙 E := by
    rw [hT, pencilOperator_comp_add_assoc, IsIso.hom_inv_id]
  have h₂ : (𝟙 E - -(b ≫ inv a)) ≫ pencilOperator a b = 𝟙 E := by
    rw [hT, pencilOperator_def]
    simp [-Preadditive.add_comp]
  refine spectralProjector_eq_of_maxGenEigenspace_le _ _ fun x ν _ ↦ ?_
  let g : LinearMap.GeneralLinearGroup ℂ (E.Fiber x) :=
    ⟨(pencilOperator a b).fiberMap x, (𝟙 E - -(b ≫ inv a)).fiberMap x,
      by rw [Module.End.mul_eq_comp, ← fiberMap_comp, h₂, fiberMap_id, Module.End.one_eq_id],
      by rw [Module.End.mul_eq_comp, ← fiberMap_comp, h₁, fiberMap_id, Module.End.one_eq_id]⟩
  refine ⟨1 - ν⁻¹, ?_, ?_⟩
  · rw [mem_ball_zero_iff, ← Complex.one_half_lt_re_inv_one_sub_iff, sub_sub_cancel, inv_inv,
      Set.mem_ofPred_eq]
  · have hT : (-(b ≫ inv a)).fiberMap x = 1 - (g⁻¹).val := by
      ext v
      simp [g]
    rw [hT, maxGenEigenspace, maxGenEigenspace, genEigenspace_one_sub, sub_sub_cancel,
      g.genEigenspace_inv]

/-- **The circle Möbius identity**: `z (a + t b) + (t a + b) = (1 + t z) (m a + b)` with
`m = (z + t) / (1 + t z)`. If `z` lies on the circle and `t` is real with `|t| ≠ 1`, then `m` lies
on the circle, by `TauCeti.pseudoHyperbolicExpr_eq_one_of_norm_eq_one_of_ne`. -/
theorem smul_add_moebius {t z : ℂ} (h : 1 + t * z ≠ 0) :
    algebraMap ℂ C(X, ℂ) z • (a + algebraMap ℂ C(X, ℂ) t • b) + (algebraMap ℂ C(X, ℂ) t • a + b) =
      algebraMap ℂ C(X, ℂ) (1 + t * z) •
        (algebraMap ℂ C(X, ℂ) ((z + t) / (1 + t * z)) • a + b) := by
  have h1 := congrArg (algebraMap ℂ C(X, ℂ)) (mul_div_cancel₀ (z + t) h)
  simp only [map_mul, map_add, map_one] at h1 ⊢
  linear_combination (norm := module) -h1 • a

/-- For real `t` with `|t| ≠ 1`, the pencil `z (a + t b) + (t a + b)` is invertible if `z a + b`
is. It is the reparametrization of `z a + b` by a Möbius transformation of the circle, up to a
nonvanishing factor. For `t ≠ 0` its leading coefficient can be invertible although `a` is not. -/
theorem isIso_linearPencilHom_moebius [IsIso (linearPencilHom a b)] {t : ℝ} (ht : |t| ≠ 1) :
    IsIso (linearPencilHom (a + algebraMap ℂ C(X, ℂ) t • b) (algebraMap ℂ C(X, ℂ) t • a + b)) := by
  refine isIso_linearPencilHom_iff_forall_isIso.2 fun z ↦ ?_
  have hz : (z : ℂ) ≠ -t := fun h ↦ ht (by simpa using (congrArg norm h).symm)
  have hc : 1 + (t : ℂ) * z ≠ 0 := fun h ↦
    ht (by simpa using (congrArg norm (eq_neg_of_add_eq_zero_right h)))
  have hm : ‖((z : ℂ) + t) / (1 + t * z)‖ = 1 := by
    simpa [pseudoHyperbolicExpr_def] using
      pseudoHyperbolicExpr_eq_one_of_norm_eq_one_of_ne z.norm_coe hz
  have := isIso_linearPencilHom_iff_forall_isIso.1 ‹IsIso (linearPencilHom a b)›
    ⟨_, mem_sphere_zero_iff_norm.2 hm⟩
  rw [smul_add_moebius a b hc, isIso_iff_bijective]
  intro x
  rw [fiberMap_smul, algebraMap_apply, Algebra.algebraMap_self_apply, LinearMap.coe_smul]
  exact (MulAction.bijective₀ hc).comp ((isIso_iff_bijective _).1 this x)

/-- The operator `S` of `z a + b` and the operator `Sₜ` of `z (a + t b) + (t a + b)` satisfy
`(1 + t) Sₜ = (1 - t) S + t`. -/
theorem smul_pencilOperator_moebius [IsIso (a + b)] {t : ℂ}
    [IsIso (a + algebraMap ℂ C(X, ℂ) t • b + (algebraMap ℂ C(X, ℂ) t • a + b))] :
    algebraMap ℂ C(X, ℂ) (1 + t) •
        pencilOperator (a + algebraMap ℂ C(X, ℂ) t • b) (algebraMap ℂ C(X, ℂ) t • a + b) =
      algebraMap ℂ C(X, ℂ) (1 - t) • pencilOperator a b + algebraMap ℂ C(X, ℂ) t • 𝟙 E := by
  have h := pencilOperator_comp_add (a + algebraMap ℂ C(X, ℂ) t • b)
    (algebraMap ℂ C(X, ℂ) t • a + b)
  have h' : a + algebraMap ℂ C(X, ℂ) t • b + (algebraMap ℂ C(X, ℂ) t • a + b) =
      algebraMap ℂ C(X, ℂ) (1 + t) • (a + b) := by
    simp only [map_add, map_one]
    module
  rw [← cancel_mono (a + b), Linear.smul_comp, ← Linear.comp_smul, ← h', h]
  simp only [Preadditive.add_comp, Linear.smul_comp, pencilOperator_comp_add, Category.id_comp,
    map_sub, map_one]
  module

/-- The Möbius reparametrizations `z (a + t b) + (t a + b)` of an invertible pencil `z a + b`, for
real `t` with `|t| < 1`, all have the same spectral projector for the half-plane `re w > 1 / 2`. -/
theorem spectralProjector_pencilOperator_moebius [IsIso (linearPencilHom a b)] {t : ℝ}
    (ht : |t| < 1) :
    haveI := isIso_linearPencilHom_moebius a b ht.ne
    spectralProjector
        (pencilOperator (a + algebraMap ℂ C(X, ℂ) t • b) (algebraMap ℂ C(X, ℂ) t • a + b))
        {w | 1 / 2 < w.re} (spectrumAvoids_pencilOperator _ _) =
      spectralProjector (pencilOperator a b) {w | 1 / 2 < w.re}
        (spectrumAvoids_pencilOperator a b) := by
  have := isIso_linearPencilHom_moebius a b ht.ne
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hc : (1 + t : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + t ≠ 0)
  refine (spectralProjector_eq_of_maxGenEigenspace_le _ _ fun x ν _ ↦
    ⟨(1 + t : ℂ)⁻¹ * ((1 - t) * ν + t), ?_, ?_⟩).symm
  · have : ((1 + t : ℂ)⁻¹ * ((1 - t) * ν + t)).re = (1 + t)⁻¹ * ((1 - t) * ν.re + t) := by
      have h : (1 + t : ℂ)⁻¹ * ((1 - t) * ν + t) =
          ((1 + t)⁻¹ : ℝ) * (((1 - t : ℝ) : ℂ) * ν + t) := by simp
      simp [h, -Complex.ofReal_inv, -Complex.ofReal_sub]
    simp only [Set.mem_ofPred_eq, this]
    rw [lt_inv_mul_iff₀ (by linarith)]
    constructor <;> intro h <;> nlinarith
  · have hS := congrArg (fun f ↦ f.fiberMap x) (smul_pencilOperator_moebius a b (t := (t : ℂ)))
    simp only [fiberMap_add, fiberMap_smul, algebraMap_apply, Algebra.algebraMap_self_apply,
      fiberMap_id] at hS
    rw [← eq_inv_smul_iff₀ hc, smul_add, smul_smul, smul_smul] at hS
    rw [hS, mul_add, ← mul_assoc]
    exact genEigenspace_le_genEigenspace_smul_add_smul_one _ _ _ _ _

/-- Over a compact base, the leading coefficient `a + t b` of `z (a + t b) + (t a + b)` is an
isomorphism for all real `t` close enough to `1`, uniformly on the base. -/
theorem eventually_isIso_add_smul [CompactSpace X] [IsIso (a + b)] :
    ∀ᶠ t : ℝ in 𝓝 1, IsIso (a + algebraMap ℂ C(X, ℂ) t • b) :=
  Complex.continuous_ofReal.continuousAt.eventually <|
    (isOpen_setOf_isIso_add_smul a b).mem_nhds (by simpa)

/-- For real `t` with `|t| < 1` and `a + t b` invertible, the spectral projector for the half-plane
`re w > 1 / 2` of the operator of an invertible pencil `z a + b` is the Riesz projector of
`-(a + t b)⁻¹ (t a + b)` for the open unit disc. In particular the latter is the same for all such
`t`. -/
theorem spectralProjector_neg_comp_inv_moebius_ball [IsIso (linearPencilHom a b)] {t : ℝ}
    (ht : |t| < 1) [IsIso (a + algebraMap ℂ C(X, ℂ) t • b)] :
    spectralProjector (-((algebraMap ℂ C(X, ℂ) t • a + b) ≫ inv (a + algebraMap ℂ C(X, ℂ) t • b)))
        (ball 0 1)
        (haveI := isIso_linearPencilHom_moebius a b ht.ne;
          spectrumAvoids_neg_comp_inv_frontier_ball _ _) =
      spectralProjector (pencilOperator a b) {w | 1 / 2 < w.re}
        (spectrumAvoids_pencilOperator a b) := by
  have := isIso_linearPencilHom_moebius a b ht.ne
  rw [← spectralProjector_pencilOperator_eq_ball, spectralProjector_pencilOperator_moebius a b ht]

end Normalization

/-! ### The spectral splitting -/

variable [IsIdempotentComplete (FiniteRankAtlas ℂ X)]

/-- The inner spectral subbundle of an invertible pencil `z a + b` from `E` to `F`: the spectral
subbundle of `E` for the operator `(a + b)⁻¹ a` and the half-plane `re w > 1 / 2`. If `a` is an
isomorphism, it belongs to the eigenvalues of `-a⁻¹ b` inside the unit circle
(`TauCeti.FiniteRankAtlas.linearPencilInnerIsoBall`). -/
noncomputable abbrev linearPencilInner (a b : E ⟶ F) [IsIso (linearPencilHom a b)] :
    FiniteRankAtlas ℂ X :=
  spectralSubbundle (pencilOperator a b) {w | 1 / 2 < w.re} (spectrumAvoids_pencilOperator a b)

/-- The outer spectral subbundle of an invertible pencil `z a + b` from `E` to `F`: the spectral
subbundle of `E` for the operator `(a + b)⁻¹ a` and the half-plane `re w ≤ 1 / 2`. It is a
complement of the inner one, by `TauCeti.FiniteRankAtlas.spectralSplitting`. -/
noncomputable abbrev linearPencilOuter (a b : E ⟶ F) [IsIso (linearPencilHom a b)] :
    FiniteRankAtlas ℂ X :=
  spectralSubbundle (pencilOperator a b) {w | 1 / 2 < w.re}ᶜ
    (spectrumAvoids_pencilOperator a b).frontier_compl

/-- The inclusion of a spectral subbundle for the operator `(a + b)⁻¹ a`, with restriction `S`,
intertwines the pencils `z S + (1 - S)` and `z a + b`. -/
@[reassoc]
theorem linearPencilHom_spectralRestrict_comp (a b : E ⟶ F) [IsIso (a + b)]
    {U : Set ℂ} (hU : SpectrumAvoids (pencilOperator a b) (frontier U)) :
    linearPencilHom (spectralRestrict hU) (𝟙 _ - spectralRestrict hU) ≫
        pullbackMap .fst ((spectralRetract hU).i ≫ (a + b)) =
      pullbackMap .fst (spectralRetract hU).i ≫ linearPencilHom a b :=
  linearPencilHom_comp_pullbackMap_of_comp_eq
    (by rw [spectralRestrict_i_assoc, pencilOperator_comp_add])
    (by rw [Preadditive.sub_comp, Category.id_comp, spectralRestrict_i_assoc,
      pencilOperator_comp_add, ← Preadditive.comp_sub, add_sub_cancel_left])

/-- The projection to a spectral subbundle for the operator `(a + b)⁻¹ a`, with restriction `S`,
intertwines the pencils `z a + b` and `z S + (1 - S)`. -/
@[reassoc]
theorem linearPencilHom_comp_pullbackMap_spectralRetract_r (a b : E ⟶ F) [IsIso (a + b)]
    {U : Set ℂ}
    (hU : SpectrumAvoids (pencilOperator a b) (frontier U)) :
    linearPencilHom a b ≫ pullbackMap .fst (inv (a + b) ≫ (spectralRetract hU).r) =
      pullbackMap .fst (spectralRetract hU).r ≫
        linearPencilHom (spectralRestrict hU) (𝟙 _ - spectralRestrict hU) := by
  have ha : a ≫ inv (a + b) ≫ (spectralRetract hU).r =
      (spectralRetract hU).r ≫ spectralRestrict hU := by
    rw [spectralRetract_r_spectralRestrict, ← Category.assoc]
    exact congrArg (· ≫ (spectralRetract hU).r) (pencilOperator_def a b).symm
  refine linearPencilHom_comp_pullbackMap_of_comp_eq ha ?_
  rw [Preadditive.comp_sub, Category.comp_id, ← ha, eq_sub_iff_add_eq', ← Preadditive.add_comp,
    IsIso.hom_inv_id_assoc]

/-- On the outer spectral subbundle, all eigenvalues of the operator `(a + b)⁻¹ a` have real part
less than `1 / 2`. On the inner one they have real part greater than `1 / 2`, by
`TauCeti.FiniteRankAtlas.spectrumAvoids_spectralRestrict_compl_right`. -/
theorem spectrumAvoids_spectralRestrict_pencilOperator_outer (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] :
    SpectrumAvoids (spectralRestrict (spectrumAvoids_pencilOperator a b).frontier_compl)
      {w | 1 / 2 ≤ w.re} := by
  simpa only [Complex.closure_setOfPred_lt_re] using
    spectrumAvoids_spectralRestrict_closure_compl_left (spectrumAvoids_pencilOperator a b)

/-- If `a` is an isomorphism, the inner spectral subbundle of `z a + b` is the spectral subbundle
of `-a⁻¹ b` for the open unit disc. -/
noncomputable def linearPencilInnerIsoBall (a b : E ⟶ F) [IsIso (linearPencilHom a b)] [IsIso a] :
    linearPencilInner a b ≅ spectralSubbundle (-(b ≫ inv a)) (ball 0 1)
      (spectrumAvoids_neg_comp_inv_frontier_ball a b) :=
  spectralSubbundleIsoOfEq _ _ (spectralProjector_pencilOperator_eq_ball a b)

/-- The comparison with the spectral subbundle for the disc is compatible with the inclusions into
`E`. -/
@[reassoc (attr := simp)]
theorem linearPencilInnerIsoBall_hom_i (a b : E ⟶ F) [IsIso (linearPencilHom a b)] [IsIso a] :
    (linearPencilInnerIsoBall a b).hom ≫ (spectralRetract _).i = (spectralRetract _).i :=
  spectralSubbundleIsoOfEq_hom_i _ _ _

/-- The comparison with the spectral subbundle for the disc is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_linearPencilInnerIsoBall_hom (a b : E ⟶ F) [IsIso (linearPencilHom a b)]
    [IsIso a] :
    (spectralRetract _).r ≫ (linearPencilInnerIsoBall a b).hom = (spectralRetract _).r :=
  spectralRetract_r_spectralSubbundleIsoOfEq_hom _ _ _

/-- The spectral subbundle for the open unit disc extracted from the Möbius reparametrization
`z (a + t b) + (t a + b)` of an invertible pencil is isomorphic to the inner spectral subbundle of
`z a + b`, for every real `t` with `|t| < 1` and `a + t b` invertible. So its isomorphism class does
not depend on the choice of `t`. -/
noncomputable def linearPencilInnerIsoMoebius (a b : E ⟶ F) [IsIso (linearPencilHom a b)] {t : ℝ}
    (ht : |t| < 1) [IsIso (a + algebraMap ℂ C(X, ℂ) t • b)] :
    linearPencilInner a b ≅ spectralSubbundle
      (-((algebraMap ℂ C(X, ℂ) t • a + b) ≫ inv (a + algebraMap ℂ C(X, ℂ) t • b))) (ball 0 1)
      (haveI := isIso_linearPencilHom_moebius a b ht.ne;
        spectrumAvoids_neg_comp_inv_frontier_ball _ _) :=
  spectralSubbundleIsoOfEq _ _ (spectralProjector_neg_comp_inv_moebius_ball a b ht).symm

/-- The comparison with the Möbius reparametrization is compatible with the inclusions into `E`. -/
@[reassoc (attr := simp)]
theorem linearPencilInnerIsoMoebius_hom_i (a b : E ⟶ F) [IsIso (linearPencilHom a b)] {t : ℝ}
    (ht : |t| < 1) [IsIso (a + algebraMap ℂ C(X, ℂ) t • b)] :
    (linearPencilInnerIsoMoebius a b ht).hom ≫ (spectralRetract _).i = (spectralRetract _).i :=
  spectralSubbundleIsoOfEq_hom_i _ _ _

/-- The comparison with the Möbius reparametrization is compatible with the projections. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_linearPencilInnerIsoMoebius_hom (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] {t : ℝ} (ht : |t| < 1)
    [IsIso (a + algebraMap ℂ C(X, ℂ) t • b)] :
    (spectralRetract _).r ≫ (linearPencilInnerIsoMoebius a b ht).hom = (spectralRetract _).r :=
  spectralRetract_r_spectralSubbundleIsoOfEq_hom _ _ _

/-- Isomorphisms that intertwine the coefficients of two invertible pencils identify their inner
spectral subbundles. -/
noncomputable def linearPencilInnerIsoOfIso {a b : E ⟶ F} {a' b' : E' ⟶ F'}
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] (e : E ≅ E') (e' : F ≅ F')
    (ha : a ≫ e'.hom = e.hom ≫ a') (hb : b ≫ e'.hom = e.hom ≫ b') :
    linearPencilInner a b ≅ linearPencilInner a' b' :=
  spectralSubbundleIsoOfIso _ e (pencilOperator_comp_of_comp_eq ha hb)

/-- The isomorphism of inner spectral subbundles is the restriction of the isomorphism of the source
bundles. -/
@[reassoc (attr := simp)]
theorem linearPencilInnerIsoOfIso_hom_i {a b : E ⟶ F} {a' b' : E' ⟶ F'}
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] (e : E ≅ E') (e' : F ≅ F')
    (ha : a ≫ e'.hom = e.hom ≫ a') (hb : b ≫ e'.hom = e.hom ≫ b') :
    (linearPencilInnerIsoOfIso e e' ha hb).hom ≫ (spectralRetract _).i =
      (spectralRetract _).i ≫ e.hom :=
  spectralSubbundleIsoOfIso_hom_i _ _ _

/-- The isomorphism of inner spectral subbundles is compatible with the projections onto them. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_linearPencilInnerIsoOfIso_hom {a b : E ⟶ F} {a' b' : E' ⟶ F'}
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] (e : E ≅ E') (e' : F ≅ F')
    (ha : a ≫ e'.hom = e.hom ≫ a') (hb : b ≫ e'.hom = e.hom ≫ b') :
    (spectralRetract _).r ≫ (linearPencilInnerIsoOfIso e e' ha hb).hom =
      e.hom ≫ (spectralRetract _).r :=
  spectralRetract_r_spectralSubbundleIsoOfIso_hom _ _ _

/-- The inner spectral subbundle of a pulled-back pencil is the pullback of the inner spectral
subbundle. -/
noncomputable def linearPencilInnerPullbackIso {Y : Type w} [TopologicalSpace Y]
    [IsIdempotentComplete (FiniteRankAtlas ℂ Y)] (h : C(Y, X)) (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] :
    linearPencilInner (pullbackMap h a) (pullbackMap h b) ≅ (linearPencilInner a b).pullback h :=
  spectralSubbundleIsoOfIso _ (.refl _) (by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp, pencilOperator_pullbackMap]) ≪≫
    spectralSubbundlePullbackIso (spectrumAvoids_pencilOperator a b) h

/-- The comparison with the pullback is compatible with the inclusions into the pullback of `E`. -/
@[reassoc (attr := simp)]
theorem linearPencilInnerPullbackIso_hom_pullbackMap_i {Y : Type w} [TopologicalSpace Y]
    [IsIdempotentComplete (FiniteRankAtlas ℂ Y)] (h : C(Y, X)) (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] :
    (linearPencilInnerPullbackIso h a b).hom ≫
        pullbackMap h (spectralRetract (spectrumAvoids_pencilOperator a b)).i =
      (spectralRetract _).i := by
  rw [linearPencilInnerPullbackIso, Iso.trans_hom, Category.assoc,
    spectralSubbundlePullbackIso_hom_pullbackMap_i, spectralSubbundleIsoOfIso_hom_i, Iso.refl_hom,
    Category.comp_id]

/-- The comparison with the pullback is compatible with the projections from the pullback of
`E`. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_linearPencilInnerPullbackIso_hom {Y : Type w} [TopologicalSpace Y]
    [IsIdempotentComplete (FiniteRankAtlas ℂ Y)] (h : C(Y, X)) (a b : E ⟶ F)
    [IsIso (linearPencilHom a b)] :
    (spectralRetract _).r ≫ (linearPencilInnerPullbackIso h a b).hom =
      pullbackMap h (spectralRetract (spectrumAvoids_pencilOperator a b)).r := by
  rw [linearPencilInnerPullbackIso, Iso.trans_hom,
    spectralRetract_r_spectralSubbundleIsoOfIso_hom_assoc, Iso.refl_hom, Category.id_comp,
    spectralRetract_r_spectralSubbundlePullbackIso_hom]

/-- The inner spectral subbundle of a direct sum of pencils is the direct sum of the inner spectral
subbundles. -/
noncomputable def linearPencilInnerBiprodIso (a b : E ⟶ F) (a' b' : E' ⟶ F')
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] :
    linearPencilInner (biprod.map a a') (biprod.map b b') ≅
      linearPencilInner a b ⊞ linearPencilInner a' b' :=
  spectralSubbundleIsoOfIso _ (.refl _) (by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp, pencilOperator_biprodMap]) ≪≫
    spectralSubbundleBiprodIso (spectrumAvoids_pencilOperator a b)
      (spectrumAvoids_pencilOperator a' b')

/-- The comparison with the direct sum is compatible with the inclusions into `E ⊞ E'`. -/
@[reassoc (attr := simp)]
theorem linearPencilInnerBiprodIso_hom_biprodMap_i (a b : E ⟶ F) (a' b' : E' ⟶ F')
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] :
    (linearPencilInnerBiprodIso a b a' b').hom ≫
        biprod.map (spectralRetract (spectrumAvoids_pencilOperator a b)).i
          (spectralRetract (spectrumAvoids_pencilOperator a' b')).i =
      (spectralRetract _).i := by
  rw [linearPencilInnerBiprodIso, Iso.trans_hom, Category.assoc,
    spectralSubbundleBiprodIso_hom_biprodMap_i, spectralSubbundleIsoOfIso_hom_i, Iso.refl_hom,
    Category.comp_id]

/-- The comparison with the direct sum is compatible with the projections from `E ⊞ E'`. -/
@[reassoc (attr := simp)]
theorem spectralRetract_r_linearPencilInnerBiprodIso_hom (a b : E ⟶ F) (a' b' : E' ⟶ F')
    [IsIso (linearPencilHom a b)] [IsIso (linearPencilHom a' b')] :
    (spectralRetract _).r ≫ (linearPencilInnerBiprodIso a b a' b').hom =
      biprod.map (spectralRetract (spectrumAvoids_pencilOperator a b)).r
        (spectralRetract (spectrumAvoids_pencilOperator a' b')).r := by
  rw [linearPencilInnerBiprodIso, Iso.trans_hom,
    spectralRetract_r_spectralSubbundleIsoOfIso_hom_assoc, Iso.refl_hom, Category.id_comp,
    spectralRetract_r_spectralSubbundleBiprodIso_hom]

/-- **Additivity of inner spectral subbundles.** Let `S` be a split short complex of bundles, and
let `f` and `g` be composable bundle maps. If `S.f`, `f` and `S.g`, `g` intertwine the coefficients
of three invertible pencils out of the terms of `S`, then the inner spectral subbundle of the middle
pencil is the direct sum of those of the outer ones. -/
theorem nonempty_linearPencilInner_iso_biprod_of_splitting {S : ShortComplex (FiniteRankAtlas ℂ X)}
    (s : S.Splitting) {F₁ F₂ F₃ : FiniteRankAtlas ℂ X} {a₁ b₁ : S.X₁ ⟶ F₁} {a₂ b₂ : S.X₂ ⟶ F₂}
    {a₃ b₃ : S.X₃ ⟶ F₃} [IsIso (linearPencilHom a₁ b₁)] [IsIso (linearPencilHom a₂ b₂)]
    [IsIso (linearPencilHom a₃ b₃)] {f : F₁ ⟶ F₂} {g : F₂ ⟶ F₃}
    (haf : a₁ ≫ f = S.f ≫ a₂) (hbf : b₁ ≫ f = S.f ≫ b₂)
    (hag : a₂ ≫ g = S.g ≫ a₃) (hbg : b₂ ≫ g = S.g ≫ b₃) :
    Nonempty (linearPencilInner a₂ b₂ ≅ linearPencilInner a₁ b₁ ⊞ linearPencilInner a₃ b₃) :=
  nonempty_spectralSubbundle_iso_biprod_of_splitting s _ _ _
    (pencilOperator_comp_of_comp_eq haf hbf) (pencilOperator_comp_of_comp_eq hag hbg)

/-- The inner spectral subbundle of an invertible pencil `z a` is the whole bundle. -/
noncomputable def linearPencilInnerZeroRightIso (a : E ⟶ F) [IsIso (linearPencilHom a 0)] :
    linearPencilInner a 0 ≅ E where
  hom := (spectralRetract _).i
  inv := (spectralRetract _).r
  hom_inv_id := Retract.retract _
  inv_hom_id := by
    have h : 𝟙 E = pencilOperator a 0 := eq_pencilOperator_iff.2 (by simp)
    rw [spectralRetract_r_i, spectralProjector_eq_id_iff, ← h]
    intro x
    rw [fiberCLM_id, ← ContinuousLinearMap.one_def]
    rcases subsingleton_or_nontrivial (E.Fiber x) with _ | _
    · simp [spectrum.of_subsingleton]
    · norm_num [spectrum.one_eq]

/-- The identification of the inner spectral subbundle of `z a` with the whole bundle is the
inclusion. -/
@[simp]
theorem linearPencilInnerZeroRightIso_hom (a : E ⟶ F) [IsIso (linearPencilHom a 0)] :
    (linearPencilInnerZeroRightIso a).hom = (spectralRetract _).i := (rfl)

/-- The inverse of the identification of the inner spectral subbundle of `z a` with the whole bundle
is the projection. -/
@[simp]
theorem linearPencilInnerZeroRightIso_inv (a : E ⟶ F) [IsIso (linearPencilHom a 0)] :
    (linearPencilInnerZeroRightIso a).inv = (spectralRetract _).r := (rfl)

/-- The inner spectral subbundle of an invertible constant pencil is zero. -/
theorem isZero_linearPencilInner_zero_left (b : E ⟶ F) [IsIso (linearPencilHom 0 b)] :
    IsZero (linearPencilInner 0 b) := by
  have h : 0 = pencilOperator 0 b := eq_pencilOperator_iff.2 (by simp)
  have hP : spectralProjector (pencilOperator 0 b) _ (spectrumAvoids_pencilOperator 0 b) = 0 := by
    rw [spectralProjector_eq_zero_iff, ← h, spectrumAvoids_iff]
    intro x
    rcases subsingleton_or_nontrivial (E.Fiber x) with _ | _
    · simp [spectrum.of_subsingleton]
    · simp [spectrum.zero_eq]
  rw [IsZero.iff_id_eq_zero, ← (spectralRetract (spectrumAvoids_pencilOperator 0 b)).retract,
    ← spectralRetract_i_spectralProjector, hP, comp_zero, zero_comp]

end TauCeti.FiniteRankAtlas
