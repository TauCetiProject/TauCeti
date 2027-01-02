/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.ScalarExtension
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.BaseChange

/-!
# Base change of the affine group in an L-group

Let a group `W` act on an affine group `G = Spec H` over `k`, and let `K` be a `k`-algebra. Then `W`
acts on the base change `G_K`, and the points of `G` and of `G_K` with values in a `K`-algebra `R`
are the same. So the L-group `G(R) ⋊ W` does not change if `G` is replaced by `G_K`. For example,
the L-group of a dual group over `ℤ` with coefficients in a field `E` is the L-group of an affine
group over `E`.

## Main definitions

* `TauCeti.Langlands.LGroup.baseChangeMulEquiv`: the isomorphism of `G(R) ⋊ W` with
  `G_K(R) ⋊ W`.
* `TauCeti.Langlands.LGroup.baseChange`: the homomorphism from `G(k) ⋊ W` to `G_K(K) ⋊ W`.
* `TauCeti.Langlands.LGroup.baseChangeMulEquivOfBijective`: along an isomorphism `k → K`, the
  homomorphism `baseChange` as an isomorphism over `W`. The isomorphism `k → K` need not be
  continuous, for example for an isomorphism of fields from `ℂ` to an algebraic closure of `ℚ_ℓ`.

## Main results

* `TauCeti.Langlands.LGroup.baseChangeMulEquiv_map`, `TauCeti.Langlands.LGroup.baseChange_map` and
  `TauCeti.Langlands.LGroup.baseChangeMulEquiv_mapValue`: naturality in the affine group, in `W` and
  in the coefficients.
* `TauCeti.Langlands.LGroup.exists_conj_inl_baseChange_iff`: base change along an isomorphism
  `k → K` preserves and detects conjugacy under the points of the affine group.

Let `k` and `K` be fields and `G` of finite type.

* `TauCeti.Langlands.LGroup.isSemisimple_baseChangeMulEquiv_iff`: semisimplicity of an element with
  coefficients in a perfect extension field of `K` does not depend on whether it is considered in
  the L-group of `G` or of `G_K`.
* `TauCeti.Langlands.LGroup.IsSemisimple.baseChange` and
  `TauCeti.Langlands.LGroup.isSemisimple_baseChange_iff`: base change preserves and detects
  semisimple elements, if `k` and `K` are perfect.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra

namespace TauCeti.Langlands.LGroup

universe u

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  (σ : W →* Aut H) (K : Type u) [CommRing K] [Algebra k K]

section Coefficients

variable (R : Type*) [CommRing R] [Algebra k R] [Algebra K R] [IsScalarTower k K R]

/-- **The L-group does not change under base change**: the isomorphism of `G(R) ⋊ W` with the
L-group `G_K(R) ⋊ W` of the base change of `G` to `K`, for every `K`-algebra `R`. -/
def baseChangeMulEquiv : LGroup σ R ≃* LGroup (baseChangeAction K σ) R :=
  SemidirectProduct.congr (AlgHom.baseChangePointsMulEquiv (K := K)) (MulEquiv.refl W)
    fun w ↦ MulEquiv.ext fun g ↦ algHomBaseChangePointsMulEquiv_pointsAction (K := K) σ w g

@[simp]
theorem baseChangeMulEquiv_left (x : LGroup σ R) :
    (baseChangeMulEquiv σ K R x).left = AlgHom.baseChangePointsMulEquiv (K := K) x.left :=
  (rfl)

@[simp]
theorem baseChangeMulEquiv_right (x : LGroup σ R) :
    (baseChangeMulEquiv σ K R x).right = x.right :=
  (rfl)

@[simp]
theorem baseChangeMulEquiv_inl (g : WithConv (H →ₐ[k] R)) :
    baseChangeMulEquiv σ K R (inl g) = inl (AlgHom.baseChangePointsMulEquiv (K := K) g) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem baseChangeMulEquiv_inr (w : W) : baseChangeMulEquiv σ K R (inr w) = inr w :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem baseChangeMulEquiv_symm_left (y : LGroup (baseChangeAction K σ) R) :
    ((baseChangeMulEquiv σ K R).symm y).left =
      (AlgHom.baseChangePointsMulEquiv (K := K)).symm y.left := by
  rw [MulEquiv.eq_symm_apply, ← baseChangeMulEquiv_left, MulEquiv.apply_symm_apply]

@[simp]
theorem baseChangeMulEquiv_symm_right (y : LGroup (baseChangeAction K σ) R) :
    ((baseChangeMulEquiv σ K R).symm y).right = y.right := by
  rw [← baseChangeMulEquiv_right σ K R, MulEquiv.apply_symm_apply]

-- `simp` indexes `inl` and `inr` into the L-group of a base change differently in a lemma and in a
-- goal, so the lemmas that evaluate an inverse on them use `no_index`. Without it they never fire.
@[simp]
theorem baseChangeMulEquiv_symm_inl
    (g : WithConv (CommHopfAlgCat.baseChange (K := K) H →ₐ[K] R)) :
    (baseChangeMulEquiv σ K R).symm (no_index (inl g)) =
      inl ((AlgHom.baseChangePointsMulEquiv (K := K)).symm g) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem baseChangeMulEquiv_symm_inr (w : W) :
    (baseChangeMulEquiv σ K R).symm (no_index (inr w)) = inr w :=
  SemidirectProduct.ext (by simp) (by simp)

/-- The isomorphism of L-groups is natural in the affine group and in `W`. -/
theorem baseChangeMulEquiv_map {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : W' →* Aut H'} (φ : H' ⟶ H) (f : W →* W')
    (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom) (x : LGroup σ R) :
    baseChangeMulEquiv σ' K R (map φ f h R x) =
      map (baseChangeMap (K := K) φ) f (fun w ↦ baseChangeAction_comp_baseChangeMap (h w)) R
        (baseChangeMulEquiv σ K R x) := by
  refine SemidirectProduct.ext ?_ (by simp)
  rw [baseChangeMulEquiv_left, map_left, map_left, baseChangeMulEquiv_left, hom_baseChangeMap,
    BialgHom.baseChangePointsMulEquiv_mapDomain]

/-- The isomorphism of L-groups is natural in the `K`-algebra of coefficients. -/
theorem baseChangeMulEquiv_mapValue {S : Type*} [CommRing S] [Algebra k S] [Algebra K S]
    [IsScalarTower k K S] (f : R →ₐ[K] S) (x : LGroup σ R) :
    baseChangeMulEquiv σ K S (mapValue σ (f.restrictScalars k) x) =
      mapValue (baseChangeAction K σ) f (baseChangeMulEquiv σ K R x) := by
  refine SemidirectProduct.ext ?_ (by simp)
  rw [baseChangeMulEquiv_left, mapValue_left, mapValue_left, baseChangeMulEquiv_left,
    AlgHom.mapValue_baseChangePointsMulEquiv]

section Topology

variable [TopologicalSpace W] [TopologicalSpace R] [IsTopologicalSemiring R]

@[fun_prop]
theorem continuous_baseChangeMulEquiv : Continuous (baseChangeMulEquiv σ K R) :=
  (((PointTopology.baseChangePointsContinuousMulEquiv (k := k) (K := K) (A := H)
    (R := R)).continuous.comp continuous_left).semidirectProduct_mk continuous_right).congr fun _ ↦
      SemidirectProduct.ext (by simp [PointTopology.coe_baseChangeConvHomeomorph_symm]) (by simp)

@[fun_prop]
theorem continuous_baseChangeMulEquiv_symm : Continuous (baseChangeMulEquiv σ K R).symm :=
  (((PointTopology.baseChangePointsContinuousMulEquiv (k := k) (K := K) (A := H)
    (R := R)).symm.continuous.comp continuous_left).semidirectProduct_mk continuous_right).congr
      fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

end Topology

end Coefficients

/-- **Base change of the L-group**: the homomorphism from `G(k) ⋊ W` to `G_K(K) ⋊ W`. -/
def baseChange : LGroup σ k →* LGroup (baseChangeAction K σ) K :=
  (baseChangeMulEquiv σ K K).toMonoidHom.comp (mapValue (A := k) σ (Algebra.ofId k K))

theorem baseChange_apply (x : LGroup σ k) :
    baseChange σ K x = baseChangeMulEquiv σ K K (mapValue σ (Algebra.ofId k K) x) :=
  (rfl)

@[simp]
theorem baseChange_left (x : LGroup σ k) :
    (baseChange σ K x).left = AlgHom.pointsBaseChange K x.left := by
  rw [baseChange_apply, baseChangeMulEquiv_left, mapValue_left, AlgHom.pointsBaseChange_def,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

@[simp]
theorem baseChange_right (x : LGroup σ k) : (baseChange σ K x).right = x.right := by
  rw [baseChange_apply, baseChangeMulEquiv_right, mapValue_right]

@[simp]
theorem baseChange_inl (g : WithConv (H →ₐ[k] k)) :
    baseChange σ K (inl g) = inl (AlgHom.pointsBaseChange K g) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem baseChange_inr (w : W) : baseChange σ K (inr w) = inr w :=
  SemidirectProduct.ext (by simp) (by simp)

/-- Base change of the L-group along an injective map `k → K` is injective. -/
theorem baseChange_injective [FaithfulSMul k K] : Function.Injective (baseChange σ K) := fun x y h ↦
  SemidirectProduct.ext
    (AlgHom.pointsBaseChange_injective K <| by simpa using congrArg SemidirectProduct.left h)
    (by simpa using congrArg SemidirectProduct.right h)

/-- **Base change of the L-group along an isomorphism `k → K`**, as an isomorphism from `G(k) ⋊ W`
to `G_K(K) ⋊ W`. It lies over `W` by `baseChangeMulEquivOfBijective_right`. No continuity is
assumed. -/
def baseChangeMulEquivOfBijective (hK : Function.Bijective (algebraMap k K)) :
    LGroup σ k ≃* LGroup (baseChangeAction K σ) K :=
  (mapValueMulEquiv σ (AlgEquiv.ofBijective (Algebra.ofId k K) hK)).trans (baseChangeMulEquiv σ K K)

/-- The isomorphism is given by `baseChange`. -/
-- Not `@[simp]`, and neither is the formula for the inverse: they would keep `simp` from cancelling
-- the isomorphism with its inverse.
theorem baseChangeMulEquivOfBijective_apply (hK : Function.Bijective (algebraMap k K))
    (x : LGroup σ k) : baseChangeMulEquivOfBijective σ K hK x = baseChange σ K x := by
  rw [baseChangeMulEquivOfBijective, MulEquiv.trans_apply, mapValueMulEquiv_apply, baseChange_apply]
  exact congrArg (fun f ↦ baseChangeMulEquiv σ K K (mapValue σ f x)) (Subsingleton.elim _ _)

/-- The inverse of the isomorphism is the change of coefficients along `K → k`. -/
theorem baseChangeMulEquivOfBijective_symm_apply (hK : Function.Bijective (algebraMap k K))
    (y : LGroup (baseChangeAction K σ) K) :
    (baseChangeMulEquivOfBijective σ K hK).symm y =
      mapValue σ ((AlgEquiv.ofBijective (Algebra.ofId k K) hK).symm : K →ₐ[k] k)
        ((baseChangeMulEquiv σ K K).symm y) := by
  rw [baseChangeMulEquivOfBijective, MulEquiv.symm_trans_apply, mapValueMulEquiv_symm_apply]

section OfBijective

variable (hK : Function.Bijective (algebraMap k K))

@[simp]
theorem baseChangeMulEquivOfBijective_left (x : LGroup σ k) :
    (baseChangeMulEquivOfBijective σ K hK x).left = AlgHom.pointsBaseChange K x.left := by
  rw [baseChangeMulEquivOfBijective_apply, baseChange_left]

@[simp]
theorem baseChangeMulEquivOfBijective_right (x : LGroup σ k) :
    (baseChangeMulEquivOfBijective σ K hK x).right = x.right := by
  rw [baseChangeMulEquivOfBijective_apply, baseChange_right]

@[simp]
theorem baseChangeMulEquivOfBijective_inl (g : WithConv (H →ₐ[k] k)) :
    baseChangeMulEquivOfBijective σ K hK (inl g) = inl (AlgHom.pointsBaseChange K g) := by
  rw [baseChangeMulEquivOfBijective_apply, baseChange_inl]

@[simp]
theorem baseChangeMulEquivOfBijective_inr (w : W) :
    baseChangeMulEquivOfBijective σ K hK (inr w) = inr w := by
  rw [baseChangeMulEquivOfBijective_apply, baseChange_inr]

@[simp]
theorem baseChangeMulEquivOfBijective_symm_left (y : LGroup (baseChangeAction K σ) K) :
    ((baseChangeMulEquivOfBijective σ K hK).symm y).left =
      AlgHom.mapValue ((AlgEquiv.ofBijective (Algebra.ofId k K) hK).symm : K →ₐ[k] k)
        ((AlgHom.baseChangePointsMulEquiv (K := K)).symm y.left) := by
  rw [baseChangeMulEquivOfBijective_symm_apply, mapValue_left, baseChangeMulEquiv_symm_left]

@[simp]
theorem baseChangeMulEquivOfBijective_symm_right (y : LGroup (baseChangeAction K σ) K) :
    ((baseChangeMulEquivOfBijective σ K hK).symm y).right = y.right := by
  rw [baseChangeMulEquivOfBijective_symm_apply, mapValue_right, baseChangeMulEquiv_symm_right]

-- Not `@[simp]`, for the same reason as `baseChangeMulEquivOfBijective_symm_apply`: `simp` would
-- no longer cancel the isomorphism with its inverse on `inl g`. The components of the left-hand
-- side are evaluated by the two lemmas above.
theorem baseChangeMulEquivOfBijective_symm_inl
    (g : WithConv (CommHopfAlgCat.baseChange (K := K) H →ₐ[K] K)) :
    (baseChangeMulEquivOfBijective σ K hK).symm (inl g) =
      inl (AlgHom.mapValue ((AlgEquiv.ofBijective (Algebra.ofId k K) hK).symm : K →ₐ[k] k)
        ((AlgHom.baseChangePointsMulEquiv (K := K)).symm g)) := by
  rw [baseChangeMulEquivOfBijective_symm_apply, baseChangeMulEquiv_symm_inl, mapValue_inl]

/-- The inverse of the isomorphism undoes the base change of a point. With this, `simp` can still
cancel the isomorphism with its inverse after `baseChangeMulEquivOfBijective_inl`. -/
@[simp]
theorem baseChangeMulEquivOfBijective_symm_inl_pointsBaseChange (g : WithConv (H →ₐ[k] k)) :
    (baseChangeMulEquivOfBijective σ K hK).symm (no_index (inl (AlgHom.pointsBaseChange K g))) =
      inl g := by
  rw [MulEquiv.symm_apply_eq, baseChangeMulEquivOfBijective_inl]

@[simp]
theorem baseChangeMulEquivOfBijective_symm_inr (w : W) :
    (baseChangeMulEquivOfBijective σ K hK).symm (no_index (inr w)) = inr w := by
  rw [baseChangeMulEquivOfBijective_symm_apply, baseChangeMulEquiv_symm_inr, mapValue_inr]

end OfBijective

/-- Base change of the L-group along an isomorphism `k → K` is bijective. The isomorphism is
`baseChangeMulEquivOfBijective`. -/
theorem baseChange_bijective (hK : Function.Bijective (algebraMap k K)) :
    Function.Bijective (baseChange σ K) := by
  rw [← funext (baseChangeMulEquivOfBijective_apply σ K hK)]
  exact (baseChangeMulEquivOfBijective σ K hK).bijective

/-- **Conjugacy under `G(k)` can be tested after base change along an isomorphism `k → K`.** By
`baseChange_bijective` and `baseChange_right`, the classes of elements over `w` under conjugation by
`G(k)` therefore correspond to the classes over `w` under conjugation by `G_K(K)`. -/
theorem exists_conj_inl_baseChange_iff (hK : Function.Bijective (algebraMap k K))
    {x y : LGroup σ k} :
    (∃ g, inl g * baseChange σ K x * (inl g)⁻¹ = baseChange σ K y) ↔
      ∃ g, inl g * x * (inl g)⁻¹ = y := by
  refine ⟨fun ⟨g', hg'⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨AlgHom.pointsBaseChange K g, by simp [← hg]⟩⟩
  obtain ⟨g, rfl⟩ := (AlgHom.pointsBaseChange_bijective K hK).2 g'
  exact ⟨g, (baseChange_bijective σ K hK).1 (by simpa using hg')⟩

/-- Base change of the L-group is natural in the affine group and in `W`. -/
theorem baseChange_map {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ' : W' →* Aut H'} (φ : H' ⟶ H) (f : W →* W')
    (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom) (x : LGroup σ k) :
    baseChange σ' K (map φ f h k x) =
      map (baseChangeMap (K := K) φ) f (fun w ↦ baseChangeAction_comp_baseChangeMap (h w)) K
        (baseChange σ K x) := by
  rw [baseChange_apply, mapValue_map, baseChangeMulEquiv_map, baseChange_apply]

@[fun_prop]
theorem continuous_baseChange [TopologicalSpace W] [TopologicalSpace k] [TopologicalSpace K]
    [IsTopologicalSemiring K] [ContinuousSMul k K] : Continuous (baseChange σ K) :=
  (continuous_baseChangeMulEquiv σ K K).comp (continuous_mapValue σ (continuous_algebraMap k K))

end CommRing

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {W : Type*} [Group W] {σ : W →* Aut H} [Finite σ.range] {K : Type u} [Field K] [Algebra k K]
  [PerfectField K]

omit [PerfectField K] in
/-- An element of the L-group of `G` is semisimple exactly when it is semisimple in the L-group of
the base change of `G` to `K`, if `G` is of finite type and the coefficients are in a perfect
extension field `F` of `K`. -/
@[simp]
theorem isSemisimple_baseChangeMulEquiv_iff {F : Type u} [Field F] [PerfectField F] [Algebra k F]
    [Algebra K F] [IsScalarTower k K F] {x : LGroup σ F} :
    IsSemisimple (baseChangeMulEquiv σ K F x) ↔ IsSemisimple x := by
  wlog hσ : (orderOf (σ x.right) : F) ≠ 0
  · refine iff_of_false (fun h ↦ hσ ?_) fun h ↦ hσ h.natCast_orderOf_apply_right_ne_zero
    rw [← orderOf_baseChangeAction (algebraMap k K).injective]
    simpa only [baseChangeMulEquiv_right] using h.natCast_orderOf_apply_right_ne_zero
  have hw := pow_orderOf_eq_one (σ x.right)
  rw [isSemisimple_iff_twistedNorm hσ hw, isSemisimple_iff_twistedNorm hσ (by
      rw [baseChangeMulEquiv_right, ← orderOf_dvd_iff_pow_eq_one,
        orderOf_baseChangeAction (algebraMap k K).injective]),
    baseChangeMulEquiv_left, baseChangeMulEquiv_right]
  refine .trans (iff_of_eq <| congrArg _ ?_) (isSemisimplePoint_baseChangePointsMulEquiv_iff _)
  exact (MonoidHom.map_twistedNorm
    (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H)).toMonoidHom
    (τ := (pointsAction σ F x.right).toMonoidHom)
    (τ' := (pointsAction (baseChangeAction K σ) F x.right).toMonoidHom)
    (fun g ↦ algHomBaseChangePointsMulEquiv_pointsAction (K := K) σ x.right g) _ _).symm

/-- **Base change preserves semisimple elements** of the L-group, if `G` is of finite type and the
fields `k` and `K` are perfect. -/
theorem IsSemisimple.baseChange [PerfectField k] {x : LGroup σ k} (hx : IsSemisimple x) :
    IsSemisimple (LGroup.baseChange σ K x) :=
  isSemisimple_baseChangeMulEquiv_iff.mpr (hx.mapValue (Algebra.ofId k K))

/-- **Base change preserves and detects semisimple elements** of the L-group, if `G` is of finite
type and the fields `k` and `K` are perfect. -/
@[simp]
theorem isSemisimple_baseChange_iff [PerfectField k] {x : LGroup σ k} :
    IsSemisimple (LGroup.baseChange σ K x) ↔ IsSemisimple x := by
  refine ⟨fun hx ↦ ?_, .baseChange⟩
  -- The semisimple part commutes with the injective change of coefficients from `k` to `K`.
  rw [baseChange_apply, isSemisimple_baseChangeMulEquiv_iff,
    isSemisimple_mapValue_iff_isSemisimplePoint, isSemisimplePoint_iff_semisimplePart_eq_self,
    Point.semisimplePart_mapValue] at hx
  exact (isSemisimple_iff_semisimplePart_toFiniteForm_eq x).mpr
    (AlgHom.mapValue_injective (algebraMap k K).injective hx)

end Field

end TauCeti.Langlands.LGroup
