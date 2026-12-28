/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
import TauCeti.GroupTheory.SemidirectProduct.Coordinates

/-!
# Admissible Langlands parameters

Let a group `W` act on an affine group `G = Spec H` over a topological field `k` through a
homomorphism `σ : W →* Aut H` with finite range, and let `I` be a subgroup of `W`. In the main
example `W` is the Weil group of a nonarchimedean local field, `I` is its inertia group, `k = ℂ` and
`G` is the dual group of a reductive group over the field, so that `G(k) ⋊ W` is its L-group.

An *admissible parameter* is a continuous homomorphism `φ : W × SL₂(k) →* G(k) ⋊ W` over `W` such
that

* the elements `φ (w, 1)` with `w` in `I` have finitely many `G(k)`-coordinates;
* the elements `φ (w, 1)` are semisimple in the L-group;
* the restriction of `φ` to `SL₂(k)` comes from a homomorphism `SL₂ → G` of affine groups.

The first condition says that `I` has finite image in the finite form `G ⋊ Q` of the L-group, for
any finite group `Q` through which `W` acts
(`TauCeti.Langlands.AdmissibleParameter.finite_image_toFiniteForm`). If `I` is the kernel of a
degree `W →* ℤ` and `k` has characteristic zero, the second condition can be tested on one element
of nonzero degree, for example on a lift of Frobenius, by
`MonoidHom.forall_isSemisimple_lGroup_iff_of_finite_image_ker`. This is the usual condition that `φ`
is Frobenius semisimple.

The kernel of the projection to `W`, which is `G(k)`, acts on admissible parameters by
conjugation. Conjugation by other elements of the L-group can change the projection to `W`.

These parameters are different from the L-parameters `TauCeti.LParameter` of Fargues and Scholze,
whose coefficients have no topology and which involve neither `SL₂` nor a semisimplicity condition.

## Main definitions

* `TauCeti.Langlands.AdmissibleParameter σ I`: admissible parameters, with the conjugation action.
* `TauCeti.Langlands.AdmissibleParameter.weil`: the restriction to `W`.
* `TauCeti.Langlands.AdmissibleParameter.ofWeil`: the parameters trivial on `SL₂(k)`.
* `TauCeti.Langlands.AdmissibleParameter.standard`: the parameter `(w, s) ↦ (1, w)`.

## Main results

* `MonoidHom.exists_admissibleParameter_eq_comp_fst_of_finite`: in characteristic zero, a continuous
  section of the L-group with finitely many `G(k)`-coordinates is an admissible parameter trivial on
  `SL₂(k)`.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.20.
* A. Borel, *Automorphic L-functions*, §8.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type v} [Group W] [TopologicalSpace W]

/-- An **admissible parameter** for the L-group `G(k) ⋊ W`, where `W` acts on `G = Spec H` through
`σ`, relative to a subgroup `I` of `W`, the inertia group in the main example: a continuous
homomorphism from `W × SL₂(k)` over `W` with finite image of `I` in the finite forms of the L-group,
with semisimple values on `W`, and algebraic on `SL₂`. -/
structure AdmissibleParameter (σ : W →* Aut H) [Finite σ.range] (I : Subgroup W) where
  /-- The underlying homomorphism of an admissible parameter. -/
  toMonoidHom : W × SL(2, k) →* LGroup σ k
  /-- An admissible parameter is a homomorphism over `W`. -/
  rightHom_comp_toMonoidHom : rightHom.comp toMonoidHom = MonoidHom.fst W SL(2, k)
  /-- An admissible parameter is continuous. -/
  continuous_toMonoidHom : Continuous toMonoidHom
  /-- The elements of `I` go to elements with finitely many `G(k)`-coordinates. -/
  finite_image_left : ((fun w ↦ (toMonoidHom (w, 1)).left) '' (I : Set W)).Finite
  /-- The values on `W` are semisimple. -/
  isSemisimple_toMonoidHom (w : W) : LGroup.IsSemisimple (toMonoidHom (w, 1))
  /-- The restriction to `SL₂(k)` is given by a homomorphism of affine groups. -/
  exists_algebraic : ∃ f : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2, ∀ s : SL(2, k),
    toMonoidHom (1, s) = inl (BialgHom.mapDomain f.hom
      ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s))

namespace AdmissibleParameter

variable {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}

instance : FunLike (AdmissibleParameter σ I) (W × SL(2, k)) (LGroup σ k) where
  coe φ := φ.toMonoidHom
  coe_injective φ φ' h := by
    cases φ
    cases φ'
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (AdmissibleParameter σ I) (W × SL(2, k)) (LGroup σ k) where
  map_mul φ := φ.toMonoidHom.map_mul
  map_one φ := φ.toMonoidHom.map_one

instance : ContinuousMapClass (AdmissibleParameter σ I) (W × SL(2, k)) (LGroup σ k) where
  map_continuous φ := φ.continuous_toMonoidHom

/-- An admissible parameter is determined by its underlying homomorphism. -/
@[ext]
theorem ext {φ φ' : AdmissibleParameter σ I} (h : ∀ x, φ x = φ' x) : φ = φ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toMonoidHom (φ : AdmissibleParameter σ I) : ⇑φ.toMonoidHom = φ :=
  (rfl)

theorem toMonoidHom_injective :
    Function.Injective (toMonoidHom : AdmissibleParameter σ I → W × SL(2, k) →* LGroup σ k) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[simp]
theorem toMonoidHom_inj {φ φ' : AdmissibleParameter σ I} :
    φ.toMonoidHom = φ'.toMonoidHom ↔ φ = φ' :=
  toMonoidHom_injective.eq_iff

/-- The `W`-coordinate of an admissible parameter is the first projection. -/
@[simp]
theorem right_apply (φ : AdmissibleParameter σ I) (x : W × SL(2, k)) : (φ x).right = x.1 :=
  DFunLike.congr_fun φ.rightHom_comp_toMonoidHom x

/-! ### Restriction to `W` -/

/-- The restriction of an admissible parameter to `W`. -/
def weil (φ : AdmissibleParameter σ I) : W →* LGroup σ k :=
  φ.toMonoidHom.comp (MonoidHom.inl W SL(2, k))

@[simp]
theorem weil_apply (φ : AdmissibleParameter σ I) (w : W) : φ.weil w = φ (w, 1) :=
  (rfl)

/-- The restriction of an admissible parameter to `W` is a section of the L-group. -/
@[simp]
theorem rightHom_comp_weil (φ : AdmissibleParameter σ I) :
    rightHom.comp φ.weil = MonoidHom.id W :=
  MonoidHom.ext fun w ↦ by simp

theorem continuous_weil (φ : AdmissibleParameter σ I) : Continuous φ.weil :=
  φ.continuous_toMonoidHom.comp (Continuous.prodMk_left 1)

/-- The values of an admissible parameter on `W` are semisimple. -/
theorem isSemisimple_weil (φ : AdmissibleParameter σ I) (w : W) :
    LGroup.IsSemisimple (φ.weil w) :=
  φ.isSemisimple_toMonoidHom w

/-- The image of `I` in every finite form `G ⋊ Q` of the L-group is finite. -/
theorem finite_image_toFiniteForm (φ : AdmissibleParameter σ I) {Q : Type u} [Group Q] [Finite Q]
    {ρ : Q →* Aut H} {η : W →* Q} (h : ρ.comp η = σ) :
    ((fun w ↦ LGroup.toFiniteForm h (φ.weil w)) '' (I : Set W)).Finite := by
  rw [← Set.image_image (LGroup.toFiniteForm h), LGroup.finite_image_toFiniteForm_iff,
    Set.image_image]
  exact φ.finite_image_left

/-! ### Conjugation by the kernel of the projection -/

section Conj

variable [SeparatelyContinuousMul (LGroup σ k)]

/-- Conjugation by `x` in the kernel of the projection to `W`, that is, by a point of `G`, sends an
admissible parameter `φ` to `y ↦ x * φ y * x⁻¹`. -/
instance : SMul (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I) where
  smul x φ :=
    { toMonoidHom := (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp φ.toMonoidHom
      rightHom_comp_toMonoidHom := MonoidHom.ext fun y ↦ by
        have hx : (x : LGroup σ k).right = 1 := x.property
        simp [hx]
      continuous_toMonoidHom :=
        (continuous_mul_const _).comp ((continuous_const_mul _).comp φ.continuous_toMonoidHom)
      finite_image_left := by
        have : Finite (pointsAction σ k).range := by
          have hσ := (σ.range : Set (Aut H)).toFinite
          rw [MonoidHom.coe_range] at hσ
          exact (finite_range_pointsAction hσ k).to_subtype
        have h := (finite_image_left_image_conj_iff (x : LGroup σ k)
          (S := φ.weil '' (I : Set W))).mpr (by
            rw [Set.image_image]
            exact φ.finite_image_left)
        rwa [Set.image_image, Set.image_image] at h
      isSemisimple_toMonoidHom w :=
        (LGroup.isSemisimple_conj_iff _ _).mpr (φ.isSemisimple_toMonoidHom w)
      exists_algebraic := by
        obtain ⟨g, hg⟩ := (range_inl_eq_ker_rightHom (φ := pointsAction σ k)).ge x.property
        obtain ⟨f, hf⟩ := φ.exists_algebraic
        refine ⟨g • f, fun s ↦ ?_⟩
        have h := CommHopfAlgCat.Hom.mapDomain_smul_apply f g (CommAlgCat.of k k)
          ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)
        rw [HopfAlgebra.extendPoint_self] at h
        rw [h, map_mul, map_mul, map_inv, ← hf, hg]
        exact MulAut.conj_apply _ _ }

@[simp]
theorem smul_apply (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I)
    (y : W × SL(2, k)) : (x • φ) y = x * φ y * (x : LGroup σ k)⁻¹ :=
  (rfl)

@[simp]
theorem toMonoidHom_smul (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I) :
    (x • φ).toMonoidHom = (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp φ.toMonoidHom :=
  (rfl)

/-- If `x • φ = φ'`, the underlying homomorphism of `φ'` is the conjugate by `x` of that of `φ`. -/
theorem conj_comp_toMonoidHom {φ φ' : AdmissibleParameter σ I}
    {x : (rightHom : LGroup σ k →* W).ker} (h : x • φ = φ') :
    (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp φ.toMonoidHom = φ'.toMonoidHom := by
  rw [← h, toMonoidHom_smul]

@[simp]
theorem weil_smul (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I) :
    (x • φ).weil = (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp φ.weil :=
  (rfl)

/-- The kernel of the projection to `W` acts on admissible parameters by conjugation. -/
instance : MulAction (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I) where
  one_smul φ := ext fun y ↦ by simp
  mul_smul x x' φ := ext fun y ↦ by simp [mul_assoc]

end Conj

/-! ### Parameters trivial on `SL₂` -/

/-- The admissible parameter `(w, s) ↦ f w` of a continuous section `f` of the L-group with
semisimple values, for which the elements of `I` have finitely many `G(k)`-coordinates. -/
def ofWeil (f : W →* LGroup σ k) (hf : rightHom.comp f = MonoidHom.id W) (hc : Continuous f)
    (hI : ((fun w ↦ (f w).left) '' (I : Set W)).Finite) (hs : ∀ w, LGroup.IsSemisimple (f w)) :
    AdmissibleParameter σ I where
  toMonoidHom := f.comp (MonoidHom.fst W SL(2, k))
  rightHom_comp_toMonoidHom := by rw [← MonoidHom.comp_assoc, hf, MonoidHom.id_comp]
  continuous_toMonoidHom := hc.comp continuous_fst
  finite_image_left := hI
  isSemisimple_toMonoidHom := hs
  exists_algebraic := ⟨CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp
    (Bialgebra.counitBialgHom k H)), fun s ↦ by
      rw [CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]
      simp⟩

section OfWeil

variable (f : W →* LGroup σ k) (hf : rightHom.comp f = MonoidHom.id W) (hc : Continuous f)
  (hI : ((fun w ↦ (f w).left) '' (I : Set W)).Finite) (hs : ∀ w, LGroup.IsSemisimple (f w))

@[simp]
theorem ofWeil_apply (x : W × SL(2, k)) : ofWeil f hf hc hI hs x = f x.1 :=
  (rfl)

@[simp]
theorem toMonoidHom_ofWeil :
    (ofWeil f hf hc hI hs).toMonoidHom = f.comp (MonoidHom.fst W SL(2, k)) :=
  (rfl)

@[simp]
theorem weil_ofWeil : (ofWeil f hf hc hI hs).weil = f :=
  (rfl)

end OfWeil

/-- **Sections with finite image are admissible.** In characteristic zero, let `f` be a continuous
section of the L-group with finitely many `G(k)`-coordinates. Then `(w, s) ↦ f w` is an admissible
parameter. -/
theorem _root_.MonoidHom.exists_admissibleParameter_eq_comp_fst_of_finite [CharZero k]
    (f : W →* LGroup σ k) (hf : rightHom.comp f = MonoidHom.id W) (hc : Continuous f)
    (hfin : (Set.range fun w ↦ (f w).left).Finite) :
    ∃ φ : AdmissibleParameter σ I, φ.toMonoidHom = f.comp (MonoidHom.fst W SL(2, k)) := by
  refine ⟨ofWeil f hf hc (hfin.subset (Set.image_subset_range _ _)) fun w ↦ ?_,
    toMonoidHom_ofWeil ..⟩
  refine LGroup.isSemisimple_of_finite_image_left (S := f.range) ?_ ⟨w, rfl⟩
  rwa [MonoidHom.coe_range, ← Set.range_comp]

variable (σ I) in
/-- The **standard parameter** `(w, s) ↦ (1, w)`. For the Weil group of a nonarchimedean local field
and the dual group of an unramified group it is the unramified parameter with trivial dual-group
component. -/
def standard [NeZero (Nat.card σ.range : k)] : AdmissibleParameter σ I :=
  ofWeil inr rightHom_comp_inr continuous_inr
    ((Set.finite_singleton 1).subset (by rintro _ ⟨w, -, rfl⟩; simp)) fun w ↦ by simp

@[simp]
theorem standard_apply [NeZero (Nat.card σ.range : k)] (x : W × SL(2, k)) :
    standard σ I x = inr x.1 :=
  (rfl)

@[simp]
theorem weil_standard [NeZero (Nat.card σ.range : k)] : (standard σ I).weil = inr :=
  (rfl)

instance [NeZero (Nat.card σ.range : k)] : Inhabited (AdmissibleParameter σ I) :=
  ⟨standard σ I⟩

end AdmissibleParameter

end TauCeti.Langlands
