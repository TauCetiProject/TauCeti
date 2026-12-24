/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Maps
public import TauCeti.Analysis.RCLike.ContinuousMap
public import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Extreme
import TauCeti.Topology.ContinuousMap.Ideals

/-!
# The Banach–Stone theorem

Let `K` and `L` be compact Hausdorff spaces and let `𝕜` be `ℝ` or `ℂ`. Every surjective linear
isometry `T : C(K, 𝕜) → C(L, 𝕜)` is a weighted composition operator: there are a homeomorphism
`φ : L ≃ₜ K` and a continuous function `h : C(L, 𝕜)` of pointwise modulus one with
`T f y = h y * f (φ y)`. Both are determined by `T`, with `h = T 1`. Conversely every such pair
`(φ, h)` defines a surjective linear isometry. In particular `C(K, 𝕜)` and `C(L, 𝕜)` are
isometrically isomorphic exactly when `K` and `L` are homeomorphic.

The isometry condition cannot be dropped: `(a, b) ↦ ((a + b) / 2, (a - b) / 2)` is a
linear bijection of `C({1, 2}, 𝕜) = 𝕜²` which is not a weighted composition.

## The argument

The transpose of `T` is a linear isometry equivalence of the duals, so it permutes the extreme
points of their closed unit balls. By the Arens–Kelley theorem
(`StrongDual.extremePoints_closedBall_continuousMap`) these are, for a nonempty compact space, the
unimodular multiples of the point evaluations. Fix `y : L`. Then `C(L, 𝕜)` is nonzero, hence so is
`C(K, 𝕜)` because `T` is bijective, and `K` is nonempty. So there are `φ y : K` and a scalar `c` of
modulus one with `T f y = c * f (φ y)` for every `f`, and `f = 1` gives `c = T 1 y`. Hence
`f (φ y) = T f y / T 1 y` is continuous in `y` for every `f`, which makes `φ` continuous because `K`
carries the topology induced by its continuous functions. The same construction for `T⁻¹` gives the
inverse of `φ`. If `L` is empty there is no `y` to consider, and `T⁻¹` shows that `K` is empty too.

## Main declarations

* `Homeomorph.weightedCompLinearIsometryEquiv`: the surjective linear isometry
  `f ↦ h * (f ∘ φ)` of `C(K, A)` onto `C(L, A)` attached to `φ : L ≃ₜ K` and a unitary `h`, for any
  C⋆-ring `A`. The unitary elements of `C(L, 𝕜)` are the functions of pointwise modulus one
  (`ContinuousMap.mem_unitary_iff_forall_norm_apply_eq_one`).
* `LinearIsometryEquiv.banachStoneHomeomorph`: the homeomorphism `L ≃ₜ K` underlying a surjective
  linear isometry `T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)`, characterized by
  `LinearIsometryEquiv.apply_eq_mul_apply_banachStoneHomeomorph` and
  `LinearIsometryEquiv.coe_banachStoneHomeomorph_eq`.
* `LinearIsometryEquiv.banach_stone`: the Banach–Stone theorem, with uniqueness.
* `ContinuousMap.nonempty_linearIsometryEquiv_iff_nonempty_homeomorph`: `C(K, 𝕜)` and `C(L, 𝕜)`
  are isometrically isomorphic if and only if `K` and `L` are homeomorphic.

## References

* M. I. Garrido and J. A. Jaramillo, *Variations on the Banach–Stone theorem*, Extracta Math. 17
  (2002), 351–383, §2, <https://matematicas.unex.es/~extracta/Vol-17-3/17J3Mari.pdf>.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), §VI.2.
-/

public section

noncomputable section

open Metric Set WeakDual

variable {𝕜 K L : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]

namespace Homeomorph

section WeightedComp

variable (R : Type*) {A : Type*} [Ring R] [NormedRing A] [StarRing A] [CStarRing A] [Module R A]
  [ContinuousConstSMul R A] [SMulCommClass R A A]

/-- The weighted composition operator `f ↦ h * (f ∘ φ)` attached to a homeomorphism `φ : L ≃ₜ K` of
compact spaces and a unitary `h` of `C(L, A)`, for a C⋆-ring `A`, as an `R`-linear isometry
equivalence `C(K, A) ≃ₗᵢ[R] C(L, A)`. For `A = ℝ` or `ℂ` the unitaries are the continuous functions
of pointwise modulus one, see `ContinuousMap.mem_unitary_iff_forall_norm_apply_eq_one`. -/
def weightedCompLinearIsometryEquiv (φ : L ≃ₜ K) (h : unitary C(L, A)) :
    C(K, A) ≃ₗᵢ[R] C(L, A) :=
  (φ.compLinearIsometryEquiv R A).trans (Unitary.mulLeft R C(L, A) h)

/-- The weighted composition operator of `φ` and `h` sends `f` to `h * (f ∘ φ)`. -/
@[simp]
theorem weightedCompLinearIsometryEquiv_apply (φ : L ≃ₜ K) (h : unitary C(L, A)) (f : C(K, A)) :
    φ.weightedCompLinearIsometryEquiv R h f = (h : C(L, A)) * f.comp φ.toContinuousMap := by
  simp [weightedCompLinearIsometryEquiv]

/-- The inverse of the weighted composition operator of `φ` and `h` sends `g` to
`(star h * g) ∘ φ⁻¹`. -/
@[simp]
theorem weightedCompLinearIsometryEquiv_symm_apply (φ : L ≃ₜ K) (h : unitary C(L, A))
    (g : C(L, A)) :
    (φ.weightedCompLinearIsometryEquiv R h).symm g =
      (star (h : C(L, A)) * g).comp φ.symm.toContinuousMap := by
  simp [weightedCompLinearIsometryEquiv]

end WeightedComp

end Homeomorph

namespace LinearIsometryEquiv

variable [T2Space K] [T2Space L]

/-- At each point `y`, a surjective linear isometry `C(K, 𝕜) → C(L, 𝕜)` is a unimodular multiple of
the evaluation at some point of `K`. -/
private theorem exists_forall_apply_eq_mul (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (y : L) :
    ∃ x : K, ∃ c : 𝕜, ‖c‖ = 1 ∧ ∀ f, T f y = c * f x := by
  have : Nonempty K := by
    by_contra! hK
    simpa using congr($(T.map_eq_zero_iff.2 (Subsingleton.elim (T.symm 1) 0)) y)
  -- The transpose of `T` maps the extreme point `δ_y` to an extreme point.
  have hy := mem_image_of_mem ((T.precomp 𝕜).toLinearEquiv.restrictScalars ℝ)
    (StrongDual.smul_evalCLM_mem_extremePoints_closedBall (𝕜 := 𝕜) norm_one y)
  rw [image_extremePoints] at hy
  simp only [LinearEquiv.restrictScalars_apply, coe_toLinearEquiv, image_closedBall,
    _root_.map_zero] at hy
  obtain ⟨x, c, hc, hx⟩ := StrongDual.exists_smul_evalCLM_eq_of_mem_extremePoints_closedBall hy
  exact ⟨x, c, hc, fun f ↦ by simpa using congr($hx.symm f)⟩

/-- The value at `y` of the image of the constant function `1` under a surjective linear isometry
`C(K, 𝕜) → C(L, 𝕜)` has modulus one. -/
@[simp]
theorem norm_apply_one_apply (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (y : L) : ‖T 1 y‖ = 1 := by
  obtain ⟨x, c, hc, h⟩ := T.exists_forall_apply_eq_mul y
  simpa [h] using hc

/-- The point of `K` at which `T f y` evaluates `f`, up to the scalar `T 1 y`. -/
private def banachStoneFun (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (y : L) : K :=
  (T.exists_forall_apply_eq_mul y).choose

private theorem apply_eq_mul_apply_banachStoneFun (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (f : C(K, 𝕜))
    (y : L) : T f y = T 1 y * f (T.banachStoneFun y) := by
  obtain ⟨c, -, h⟩ := (T.exists_forall_apply_eq_mul y).choose_spec
  rw [h f, h 1, one_apply, mul_one, banachStoneFun]

private theorem continuous_banachStoneFun (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) :
    Continuous T.banachStoneFun := by
  -- Point evaluation identifies `K` with the character space of `C(K, 𝕜)`.
  rw [← (CharacterSpace.homeoEval K 𝕜).comp_continuous_iff, continuous_induced_rng]
  refine continuous_of_continuous_eval fun f ↦ ?_
  have h (y : L) : T 1 y ≠ 0 := norm_ne_zero_iff.1 (by simp)
  refine ((T f).continuous.div (T 1).continuous h).congr fun y ↦ ?_
  rw [Pi.div_apply, apply_eq_mul_apply_banachStoneFun, mul_div_cancel_left₀ _ (h y)]
  simp

private theorem banachStoneFun_symm_apply (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (x : K) :
    T.banachStoneFun (T.symm.banachStoneFun x) = x := by
  refine (CharacterSpace.continuousMapEval_bijective K 𝕜).injective
    (CharacterSpace.ext fun f ↦ ?_)
  -- Both `f` and `1` are recovered at `x` with the same scalar.
  have h (g : C(K, 𝕜)) : g x = T.symm 1 x * (T 1 (T.symm.banachStoneFun x) *
      g (T.banachStoneFun (T.symm.banachStoneFun x))) := by
    rw [← apply_eq_mul_apply_banachStoneFun, ← apply_eq_mul_apply_banachStoneFun, symm_apply_apply]
  have h1 := h 1
  rw [one_apply, one_apply, mul_one] at h1
  simpa [← mul_assoc, ← h1] using (h f).symm

/-- The homeomorphism `φ : L ≃ₜ K` underlying a surjective linear isometry
`T : C(K, 𝕜) → C(L, 𝕜)`, for which `T f y = T 1 y * f (φ y)`. -/
def banachStoneHomeomorph (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) : L ≃ₜ K where
  toFun := T.banachStoneFun
  invFun := T.symm.banachStoneFun
  left_inv := T.symm.banachStoneFun_symm_apply
  right_inv := T.banachStoneFun_symm_apply
  continuous_toFun := T.continuous_banachStoneFun
  continuous_invFun := T.symm.continuous_banachStoneFun

/-- A surjective linear isometry `T : C(K, 𝕜) → C(L, 𝕜)` is the composition with its underlying
homeomorphism followed by multiplication by `T 1`. -/
theorem apply_eq_mul_apply_banachStoneHomeomorph (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (f : C(K, 𝕜))
    (y : L) : T f y = T 1 y * f (T.banachStoneHomeomorph y) :=
  T.apply_eq_mul_apply_banachStoneFun f y

/-- The underlying homeomorphism of `T` is the only map `φ : L → K`, continuous or not, for which
`T f y` is a multiple of `f (φ y)` by a scalar independent of `f`. -/
theorem coe_banachStoneHomeomorph_eq (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) {φ : L → K} {h : L → 𝕜}
    (H : ∀ f y, T f y = h y * f (φ y)) : ⇑T.banachStoneHomeomorph = φ := by
  funext y
  refine (CharacterSpace.continuousMapEval_bijective K 𝕜).injective
    (CharacterSpace.ext fun f ↦ ?_)
  have h1 : T 1 y = h y := by simpa using H 1 y
  have h0 : h y ≠ 0 := norm_ne_zero_iff.1 (by simp [← h1])
  simpa [H, h0] using (T.apply_eq_mul_apply_banachStoneHomeomorph f y).symm

/-- A surjective linear isometry `T : C(K, 𝕜) → C(L, 𝕜)` is the weighted composition operator of its
underlying homeomorphism and `T 1`. -/
@[simp]
theorem weightedCompLinearIsometryEquiv_banachStoneHomeomorph (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) :
    T.banachStoneHomeomorph.weightedCompLinearIsometryEquiv 𝕜
      ⟨T 1, ContinuousMap.mem_unitary_iff_forall_norm_apply_eq_one.2 T.norm_apply_one_apply⟩ =
      T := by
  ext f y
  simp [T.apply_eq_mul_apply_banachStoneHomeomorph f y]

/-- The homeomorphism underlying the inverse of `T` is the inverse of the one underlying `T`. -/
@[simp]
theorem banachStoneHomeomorph_symm (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) :
    T.symm.banachStoneHomeomorph = T.banachStoneHomeomorph.symm :=
  Homeomorph.ext fun _ ↦ (rfl)

/-- The homeomorphism underlying the identity is the identity. -/
@[simp]
theorem banachStoneHomeomorph_refl :
    (LinearIsometryEquiv.refl 𝕜 C(K, 𝕜)).banachStoneHomeomorph = Homeomorph.refl K :=
  DFunLike.coe_injective <| coe_banachStoneHomeomorph_eq _ (h := 1) fun f y ↦ by simp

/-- The homeomorphism underlying a composition is the composition of the underlying homeomorphisms
in the opposite order. -/
@[simp]
theorem banachStoneHomeomorph_trans {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) (S : C(L, 𝕜) ≃ₗᵢ[𝕜] C(M, 𝕜)) :
    (T.trans S).banachStoneHomeomorph =
      S.banachStoneHomeomorph.trans T.banachStoneHomeomorph :=
  DFunLike.coe_injective <| coe_banachStoneHomeomorph_eq _
    (h := fun z ↦ S 1 z * T 1 (S.banachStoneHomeomorph z)) fun f z ↦ by
      rw [trans_apply, S.apply_eq_mul_apply_banachStoneHomeomorph,
        T.apply_eq_mul_apply_banachStoneHomeomorph, mul_assoc, Homeomorph.trans_apply]

/-- **The Banach–Stone theorem.** For compact Hausdorff spaces `K` and `L`, every surjective linear
isometry `T : C(K, 𝕜) → C(L, 𝕜)` has the form `T f y = h y * f (φ y)` for a unique homeomorphism
`φ : L ≃ₜ K` and a unique continuous function `h` of pointwise modulus one. For the converse see
`Homeomorph.weightedCompLinearIsometryEquiv`. -/
theorem banach_stone (T : C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) :
    ∃! p : (L ≃ₜ K) × C(L, 𝕜), (∀ y, ‖p.2 y‖ = 1) ∧ ∀ f y, T f y = p.2 y * f (p.1 y) := by
  refine ⟨(T.banachStoneHomeomorph, T 1),
    ⟨T.norm_apply_one_apply, T.apply_eq_mul_apply_banachStoneHomeomorph⟩, ?_⟩
  rintro ⟨φ, h⟩ ⟨-, H⟩
  refine Prod.ext (DFunLike.coe_injective (T.coe_banachStoneHomeomorph_eq H).symm) ?_
  ext y
  simpa using (H 1 y).symm

end LinearIsometryEquiv

namespace Homeomorph

variable [T2Space K] [T2Space L]

/-- The homeomorphism underlying the weighted composition operator of `φ` and `h` is `φ`. -/
@[simp]
theorem banachStoneHomeomorph_weightedCompLinearIsometryEquiv (φ : L ≃ₜ K) (h : unitary C(L, 𝕜)) :
    (φ.weightedCompLinearIsometryEquiv 𝕜 h).banachStoneHomeomorph = φ :=
  DFunLike.coe_injective <| LinearIsometryEquiv.coe_banachStoneHomeomorph_eq _
    (h := (h : C(L, 𝕜))) fun f y ↦ by simp

variable (𝕜) in
/-- The homeomorphism underlying precomposition with `φ` is `φ`. -/
@[simp]
theorem banachStoneHomeomorph_compLinearIsometryEquiv (φ : L ≃ₜ K) :
    (φ.compLinearIsometryEquiv 𝕜 𝕜).banachStoneHomeomorph = φ :=
  DFunLike.coe_injective <| LinearIsometryEquiv.coe_banachStoneHomeomorph_eq _
    (h := 1) fun f y ↦ by simp

end Homeomorph

/-- For compact Hausdorff spaces `K` and `L`, the spaces `C(K, 𝕜)` and `C(L, 𝕜)` are isometrically
isomorphic if and only if `K` and `L` are homeomorphic. -/
theorem ContinuousMap.nonempty_linearIsometryEquiv_iff_nonempty_homeomorph [T2Space K]
    [T2Space L] : Nonempty (C(K, 𝕜) ≃ₗᵢ[𝕜] C(L, 𝕜)) ↔ Nonempty (K ≃ₜ L) :=
  ⟨fun ⟨T⟩ ↦ ⟨T.banachStoneHomeomorph.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm.compLinearIsometryEquiv 𝕜 𝕜⟩⟩
