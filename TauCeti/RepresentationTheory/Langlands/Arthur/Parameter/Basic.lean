/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Weyl
public import TauCeti.RepresentationTheory.Langlands.Arthur.Restriction
import TauCeti.Algebra.Group.Prod
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Arthur parameters

Let a group `W` act on an affine group `G = Spec H` over a topological field `k` through a
homomorphism `σ : W →* Aut H` with finite range, and let `I` be a subgroup of `W`. In the main
example `W` is the Weil group of a nonarchimedean local field `F`, `I` is its inertia group, `k = ℂ`
and `G` is the dual group of a reductive group over `F`, so that `G(k) ⋊ W` is its L-group and
`W × SL₂(k)` is the Langlands group of `F`.

An *Arthur parameter* is a continuous homomorphism `ψ : (W × SL₂(k)) × SL₂(k) →* G(k) ⋊ W` over `W`
whose restriction to `W × SL₂(k)` is an admissible parameter and whose restriction to the second
factor `SL₂(k)`, the *Arthur* `SL₂`, comes from a homomorphism `SL₂ → G` of affine groups. The image
of `W` is not required to be bounded, and no relevance condition is imposed.

The Langlands group of an archimedean local field is its Weil group. In this case Arthur parameters
are those of the present file with `I = ⊥` which are trivial on the first factor `SL₂(k)`.

For a continuous character `χ : W → kˣ` which takes finitely many values on `I`, the *associated
Langlands parameter* is

`φ_ψ (w, s) = ψ ((w, s), diag(χ w, (χ w)⁻¹))`.

For `k = ℂ` the character of interest is the positive square root of the norm of the Weil group. The
inverse character gives a conjugate parameter, by the Weyl element of the Arthur `SL₂`.

These parameters are different from the Arthur homomorphisms `TauCeti.Langlands.ArthurHom`, whose
values lie in the points of an affine group, and which involve one factor `SL₂` and no topology.

## Main definitions

* `TauCeti.Langlands.ArthurParameter σ I`: Arthur parameters, with the conjugation action.
* `TauCeti.Langlands.ArthurParameter.restrict`: the restriction to `W × SL₂(k)`.
* `TauCeti.Langlands.ArthurParameter.admissibleParameter`: the associated Langlands parameter `φ_ψ`.
* `TauCeti.Langlands.AdmissibleParameter.coprodSL2`: the Arthur parameter `(x, s) ↦ φ x * θ s` of an
  admissible parameter `φ` and an algebraic homomorphism `θ` with commuting values.
* `TauCeti.Langlands.AdmissibleParameter.toArthurParameter`: an admissible parameter as an Arthur
  parameter trivial on the Arthur `SL₂`.

## Main results

* `TauCeti.Langlands.ArthurParameter.restrict_mul_arthurSL2`: an Arthur parameter is the product of
  its restrictions to `W × SL₂(k)` and to the Arthur `SL₂`, whose values commute.
* `TauCeti.Langlands.ArthurParameter.admissibleParameter_smul`: `ψ ↦ φ_ψ` respects conjugation.
* `TauCeti.Langlands.ArthurParameter.admissibleParameter_inv`: the character `χ⁻¹` gives the
  conjugate of `φ_ψ` by the value of `ψ` at the Weyl element of the Arthur `SL₂`.
* `TauCeti.Langlands.AdmissibleParameter.admissibleParameter_toArthurParameter`: if `ψ` is the
  extension of `φ` then `φ_ψ = φ`.
* `TauCeti.Langlands.AdmissibleParameter.mem_range_toArthurParameter`: the Arthur parameters that
  come from admissible parameters are those which are trivial on the Arthur `SL₂`.

## References

* J. Arthur, *Unipotent automorphic representations: conjectures*, Astérisque 171–172 (1989),
  §4 and §6.
* J. Arthur, *The endoscopic classification of representations*, §1.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §2.2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat Matrix.SpecialLinearGroup
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type v} [Group W] [TopologicalSpace W]

/-- An **Arthur parameter** for the L-group `G(k) ⋊ W`, where `W` acts on `G = Spec H` through `σ`,
relative to a subgroup `I` of `W`, the inertia group in the main example: a continuous homomorphism
from `(W × SL₂(k)) × SL₂(k)` over `W` with finite image of `I` in the finite forms of the L-group,
with semisimple values on `W`, and algebraic on each of the two factors `SL₂`. -/
structure ArthurParameter (σ : W →* Aut H) [Finite σ.range] (I : Subgroup W) where
  /-- The underlying homomorphism of an Arthur parameter. -/
  toMonoidHom : (W × SL(2, k)) × SL(2, k) →* LGroup σ k
  /-- An Arthur parameter is a homomorphism over `W`. -/
  rightHom_comp_toMonoidHom :
    rightHom.comp toMonoidHom = (MonoidHom.fst W SL(2, k)).comp (MonoidHom.fst _ _)
  /-- An Arthur parameter is continuous. -/
  continuous_toMonoidHom : Continuous toMonoidHom
  /-- The elements of `I` go to elements with finitely many `G(k)`-coordinates. -/
  finite_image_left : ((fun w ↦ (toMonoidHom ((w, 1), 1)).left) '' (I : Set W)).Finite
  /-- The values on `W` are semisimple. -/
  isSemisimple_toMonoidHom (w : W) : LGroup.IsSemisimple (toMonoidHom ((w, 1), 1))
  /-- The restriction to the first factor `SL₂(k)` is given by a homomorphism of affine groups. -/
  isAlgebraic_comp_inl_comp_inr : LGroup.IsAlgebraic
    (toMonoidHom.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr W SL(2, k))))
  /-- The restriction to the second factor `SL₂(k)` is given by a homomorphism of affine groups. -/
  isAlgebraic_comp_inr : LGroup.IsAlgebraic (toMonoidHom.comp (MonoidHom.inr (W × SL(2, k)) _))

namespace ArthurParameter

variable {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}

instance : FunLike (ArthurParameter σ I) ((W × SL(2, k)) × SL(2, k)) (LGroup σ k) where
  coe ψ := ψ.toMonoidHom
  coe_injective ψ ψ' h := by
    cases ψ
    cases ψ'
    congr
    exact DFunLike.coe_injective h

instance :
    MonoidHomClass (ArthurParameter σ I) ((W × SL(2, k)) × SL(2, k)) (LGroup σ k) where
  map_mul ψ := ψ.toMonoidHom.map_mul
  map_one ψ := ψ.toMonoidHom.map_one

instance :
    ContinuousMapClass (ArthurParameter σ I) ((W × SL(2, k)) × SL(2, k)) (LGroup σ k) where
  map_continuous ψ := ψ.continuous_toMonoidHom

/-- An Arthur parameter is determined by its underlying homomorphism. -/
@[ext]
theorem ext {ψ ψ' : ArthurParameter σ I} (h : ∀ x, ψ x = ψ' x) : ψ = ψ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toMonoidHom (ψ : ArthurParameter σ I) : ⇑ψ.toMonoidHom = ψ :=
  (rfl)

theorem toMonoidHom_injective : Function.Injective
    (toMonoidHom : ArthurParameter σ I → (W × SL(2, k)) × SL(2, k) →* LGroup σ k) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[simp]
theorem toMonoidHom_inj {ψ ψ' : ArthurParameter σ I} :
    ψ.toMonoidHom = ψ'.toMonoidHom ↔ ψ = ψ' :=
  toMonoidHom_injective.eq_iff

/-- The `W`-coordinate of an Arthur parameter is the projection to `W`. -/
@[simp]
theorem right_apply (ψ : ArthurParameter σ I) (x : (W × SL(2, k)) × SL(2, k)) :
    (ψ x).right = x.1.1 :=
  DFunLike.congr_fun ψ.rightHom_comp_toMonoidHom x

/-! ### The restrictions to the factors -/

/-- The restriction of an Arthur parameter to `W × SL₂(k)`, as an admissible parameter. -/
def restrict (ψ : ArthurParameter σ I) : AdmissibleParameter σ I where
  toMonoidHom := ψ.toMonoidHom.comp (MonoidHom.inl _ _)
  rightHom_comp_toMonoidHom := MonoidHom.ext fun x ↦ by simp
  continuous_toMonoidHom := ψ.continuous_toMonoidHom.comp (Continuous.prodMk_left 1)
  finite_image_left := ψ.finite_image_left
  isSemisimple_toMonoidHom := ψ.isSemisimple_toMonoidHom
  isAlgebraic_comp_inr := ψ.isAlgebraic_comp_inl_comp_inr

@[simp]
theorem restrict_apply (ψ : ArthurParameter σ I) (x : W × SL(2, k)) : ψ.restrict x = ψ (x, 1) :=
  (rfl)

/-- The restriction of an Arthur parameter to the Arthur `SL₂`. -/
def arthurSL2 (ψ : ArthurParameter σ I) : SL(2, k) →* LGroup σ k :=
  ψ.toMonoidHom.comp (MonoidHom.inr _ _)

@[simp]
theorem arthurSL2_apply (ψ : ArthurParameter σ I) (s : SL(2, k)) : ψ.arthurSL2 s = ψ (1, s) :=
  (rfl)

/-- The restriction of an Arthur parameter to the Arthur `SL₂` is algebraic. -/
theorem isAlgebraic_arthurSL2 (ψ : ArthurParameter σ I) : LGroup.IsAlgebraic ψ.arthurSL2 :=
  ψ.isAlgebraic_comp_inr

/-- The values of the two restrictions of an Arthur parameter commute. -/
theorem commute_restrict_arthurSL2 (ψ : ArthurParameter σ I) (x : W × SL(2, k)) (s : SL(2, k)) :
    Commute (ψ.restrict x) (ψ.arthurSL2 s) := by
  simpa using ψ.toMonoidHom.commute_apply_mk_one_apply_one_mk x s

/-- The value of an Arthur parameter at `(x, s)` is the product of the values of its two
restrictions at `x` and `s`. -/
theorem restrict_mul_arthurSL2 (ψ : ArthurParameter σ I) (x : W × SL(2, k)) (s : SL(2, k)) :
    ψ.restrict x * ψ.arthurSL2 s = ψ (x, s) := by
  simpa using ψ.toMonoidHom.apply_mk_one_mul_apply_one_mk x s

/-- An Arthur parameter is determined by its restrictions to `W × SL₂(k)` and to the Arthur
`SL₂`. -/
theorem ext_restrict {ψ ψ' : ArthurParameter σ I} (h : ψ.restrict = ψ'.restrict)
    (h' : ψ.arthurSL2 = ψ'.arthurSL2) : ψ = ψ' :=
  ext fun x ↦ by rw [← restrict_mul_arthurSL2, ← restrict_mul_arthurSL2, h, h']

/-- An Arthur parameter which is trivial on the Arthur `SL₂` is determined by its restriction to
`W × SL₂(k)`. -/
theorem apply_of_arthurSL2_eq_one {ψ : ArthurParameter σ I} (h : ψ.arthurSL2 = 1)
    (x : (W × SL(2, k)) × SL(2, k)) : ψ x = ψ.restrict x.1 := by
  simpa using ψ.toMonoidHom.apply_eq_apply_symm_fst_of_forall
    (MulEquiv.refl ((W × SL(2, k)) × SL(2, k))) (fun s ↦ by simpa using DFunLike.congr_fun h s) x

/-! ### Conjugation by the kernel of the projection -/

section Conj

variable [SeparatelyContinuousMul (LGroup σ k)]

/-- Conjugation by `x` in the kernel of the projection to `W`, that is, by a point of `G`, sends an
Arthur parameter `ψ` to `y ↦ x * ψ y * x⁻¹`. -/
instance : SMul (rightHom : LGroup σ k →* W).ker (ArthurParameter σ I) where
  smul x ψ :=
    { toMonoidHom := (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp ψ.toMonoidHom
      rightHom_comp_toMonoidHom := MonoidHom.ext fun y ↦ by
        have hx : (x : LGroup σ k).right = 1 := x.property
        simp [hx]
      continuous_toMonoidHom :=
        (continuous_mul_const _).comp ((continuous_const_mul _).comp ψ.continuous_toMonoidHom)
      finite_image_left := by
        simpa using (x • ψ.restrict).finite_image_left
      isSemisimple_toMonoidHom w :=
        (LGroup.isSemisimple_conj_iff _ _).mpr (ψ.isSemisimple_toMonoidHom w)
      isAlgebraic_comp_inl_comp_inr := ψ.isAlgebraic_comp_inl_comp_inr.conj x
      isAlgebraic_comp_inr := ψ.isAlgebraic_comp_inr.conj x }

@[simp]
theorem smul_apply (x : (rightHom : LGroup σ k →* W).ker) (ψ : ArthurParameter σ I)
    (y : (W × SL(2, k)) × SL(2, k)) : (x • ψ) y = x * ψ y * (x : LGroup σ k)⁻¹ :=
  (rfl)

@[simp]
theorem toMonoidHom_smul (x : (rightHom : LGroup σ k →* W).ker) (ψ : ArthurParameter σ I) :
    (x • ψ).toMonoidHom = (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp ψ.toMonoidHom :=
  (rfl)

/-- The kernel of the projection to `W` acts on Arthur parameters by conjugation. -/
instance : MulAction (rightHom : LGroup σ k →* W).ker (ArthurParameter σ I) where
  one_smul ψ := ext fun y ↦ by simp
  mul_smul x x' ψ := ext fun y ↦ by simp [mul_assoc]

/-- Restriction to `W × SL₂(k)` commutes with conjugation. -/
@[simp]
theorem restrict_smul (x : (rightHom : LGroup σ k →* W).ker) (ψ : ArthurParameter σ I) :
    (x • ψ).restrict = x • ψ.restrict :=
  AdmissibleParameter.ext fun y ↦ by simp

/-- Restriction to the Arthur `SL₂` commutes with conjugation. -/
@[simp]
theorem arthurSL2_smul (x : (rightHom : LGroup σ k →* W).ker) (ψ : ArthurParameter σ I) :
    (x • ψ).arthurSL2 = (MulAut.conj (x : LGroup σ k)).toMonoidHom.comp ψ.arthurSL2 :=
  (rfl)

end Conj

/-! ### The associated Langlands parameter -/

section LParameter

/-- The **Langlands parameter associated with an Arthur parameter** `ψ` and a continuous character
`χ` of `W` which takes finitely many values on `I`: the admissible parameter
`(w, s) ↦ ψ ((w, s), diag(χ w, (χ w)⁻¹))`. For the Weil group of a local field and `k = ℂ`, the
character is the positive square root of the norm. The values at `(1, s)` are those of `ψ`. -/
def admissibleParameter (ψ : ArthurParameter σ I) (χ : W →ₜ* kˣ)
    (hχ : (χ '' (I : Set W)).Finite) : AdmissibleParameter σ I where
  toMonoidHom := MonoidHom.mk' (fun x ↦ ψ (x, diag2nUnit zero_ne_one (χ x.1))) fun x y ↦ by
    rw [← map_mul ψ, Prod.fst_mul, map_mul χ, diag2nUnit_mul, ← Prod.mk_mul_mk]
  rightHom_comp_toMonoidHom := MonoidHom.ext fun x ↦ by simp
  continuous_toMonoidHom := (map_continuous ψ).comp <| continuous_id.prodMk <|
    (continuous_diag2nUnit zero_ne_one).comp ((map_continuous χ).comp continuous_fst)
  finite_image_left := by
    -- The value at `w` is the product of one of the finitely many values of `ψ` at the matrices
    -- `diag(χ w, (χ w)⁻¹)` and of `ψ ((w, 1), 1)`.
    refine ((hχ.image fun u ↦ (ψ.arthurSL2 (diag2nUnit zero_ne_one u)).left).mul
      ψ.finite_image_left).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    refine Set.mem_mul.mpr ⟨_, Set.mem_image_of_mem _ (Set.mem_image_of_mem χ hw), _,
      Set.mem_image_of_mem _ hw, ?_⟩
    have h := ψ.restrict_mul_arthurSL2 (w, 1) (diag2nUnit zero_ne_one (χ w))
    rw [(ψ.commute_restrict_arthurSL2 _ _).eq] at h
    simpa using congrArg SemidirectProduct.left h
  isSemisimple_toMonoidHom w := by
    rw [MonoidHom.mk'_apply, ← restrict_mul_arthurSL2]
    exact (ψ.isAlgebraic_arthurSL2.isSemisimple_mul_diag2nUnit_iff
      (ψ.commute_restrict_arthurSL2 _ _)).mpr (ψ.restrict.isSemisimple_toMonoidHom w)
  isAlgebraic_comp_inr := by
    convert ψ.isAlgebraic_comp_inl_comp_inr using 1
    exact MonoidHom.ext fun s ↦ by simp

variable (ψ : ArthurParameter σ I) (χ : W →ₜ* kˣ) (hχ : (χ '' (I : Set W)).Finite)

@[simp]
theorem admissibleParameter_apply (x : W × SL(2, k)) :
    ψ.admissibleParameter χ hχ x = ψ (x, diag2nUnit zero_ne_one (χ x.1)) :=
  (rfl)

/-- For the trivial character the associated Langlands parameter is the restriction of `ψ`. -/
@[simp]
theorem admissibleParameter_one :
    ψ.admissibleParameter 1 ((Set.finite_singleton 1).subset (by simp)) = ψ.restrict :=
  AdmissibleParameter.ext fun x ↦ by simp

/-- If `ψ` is trivial on the Arthur `SL₂`, the associated Langlands parameter is the restriction of
`ψ`, whatever `χ` is. -/
theorem admissibleParameter_eq_restrict (h : ψ.arthurSL2 = 1) :
    ψ.admissibleParameter χ hχ = ψ.restrict :=
  AdmissibleParameter.ext fun x ↦ by
    rw [admissibleParameter_apply, apply_of_arthurSL2_eq_one h]

variable [SeparatelyContinuousMul (LGroup σ k)]

/-- **Conjugate Arthur parameters have conjugate Langlands parameters.** -/
@[simp]
theorem admissibleParameter_smul (x : (rightHom : LGroup σ k →* W).ker) :
    (x • ψ).admissibleParameter χ hχ = x • ψ.admissibleParameter χ hχ :=
  AdmissibleParameter.ext fun y ↦ by simp

/-- **The opposite diagonal gives a conjugate parameter.** Replacing `χ` by `χ⁻¹`, that is,
`diag(χ w, (χ w)⁻¹)` by `diag((χ w)⁻¹, χ w)`, conjugates the associated Langlands parameter by the
value of `ψ` at the Weyl element of the Arthur `SL₂`. -/
theorem admissibleParameter_inv [ContinuousMul k] :
    ψ.admissibleParameter χ⁻¹ (by simpa [Set.image_image] using hχ.image (·⁻¹)) =
      (⟨ψ (1, transvectionWeylUnit zero_ne_one 1), by simp [MonoidHom.mem_ker]⟩ :
        (rightHom : LGroup σ k →* W).ker) • ψ.admissibleParameter χ hχ :=
  AdmissibleParameter.ext fun x ↦ by
    simp only [admissibleParameter_apply, AdmissibleParameter.smul_apply, ← map_mul, ← map_inv,
      Prod.mk_mul_mk, Prod.inv_mk, transvectionWeylUnit_mul_diag2nUnit_mul_inv]
    simp

end LParameter

section Complex

variable {H : _root_.CommHopfAlgCat.{0} ℂ} {σ : W →* Aut H} [Finite σ.range]
  (ψ : ArthurParameter σ I) (norm : W →ₜ* Units.posSubgroup ℝ)
  (hχ : (Complex.ofRealSqrtHom.comp norm '' (I : Set W)).Finite)

/-- For `k = ℂ` and the positive square root of a norm on `W`, the associated Langlands parameter is
`x ↦ ψ (x, d(w))`, where `x` lies over `w` and `d(w)` is the norm diagonal
`diag(‖w‖ ^ (1/2), ‖w‖ ^ (-1/2))`. -/
theorem admissibleParameter_ofRealSqrtHom_apply (x : W × SL(2, ℂ)) :
    ψ.admissibleParameter (Complex.ofRealSqrtHom.comp norm) hχ x =
      ψ (x, normDiagonal (norm x.1)) := by
  rw [admissibleParameter_apply, normDiagonal_apply, ContinuousMonoidHom.comp_toFun]

/-- For `k = ℂ` the associated Langlands parameter is the restriction of `ψ` along the Arthur
diagonal `x ↦ (x, d(x))`. -/
theorem coe_admissibleParameter_ofRealSqrtHom :
    ⇑(ψ.admissibleParameter (Complex.ofRealSqrtHom.comp norm) hχ) =
      (norm.comp (ContinuousMonoidHom.fst W SL(2, ℂ))).arthurRestriction (.ofClass ψ) :=
  funext fun x ↦ by simp [normDiagonal_apply]

end Complex

end ArthurParameter

/-! ### Arthur parameters from admissible parameters -/

namespace AdmissibleParameter

variable {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}

section Prod

variable [IsTopologicalRing k]

/-- The Arthur parameter `(x, s) ↦ φ x * θ s` of an admissible parameter `φ` and an algebraic
homomorphism `θ` from `SL₂(k)` to the L-group whose values commute with those of `φ`. -/
def coprodSL2 (φ : AdmissibleParameter σ I) (θ : SL(2, k) →* LGroup σ k) (hθ : LGroup.IsAlgebraic θ)
    (h : ∀ x s, Commute (φ x) (θ s)) : ArthurParameter σ I where
  toMonoidHom := φ.toMonoidHom.noncommCoprod θ h
  rightHom_comp_toMonoidHom := MonoidHom.ext fun x ↦ by simp [hθ.right_apply]
  continuous_toMonoidHom := by
    -- The values of `θ` have trivial `W`-coordinate, so in the order `θ s * φ x` the action of `W`
    -- does not enter.
    refine SemidirectProduct.continuous_iff.mpr ⟨?_, ?_⟩
    · simpa [MonoidHom.noncommCoprod_apply', -MonoidHom.noncommCoprod_apply, hθ.right_apply,
        Function.comp_def, Pi.mul_def] using
        (SemidirectProduct.continuous_left.comp (hθ.continuous.comp continuous_snd)).mul
          (SemidirectProduct.continuous_left.comp (φ.continuous_toMonoidHom.comp continuous_fst))
    · simpa [MonoidHom.noncommCoprod_apply', -MonoidHom.noncommCoprod_apply, hθ.right_apply,
        Function.comp_def] using
        continuous_fst.comp (continuous_fst (X := W × SL(2, k)) (Y := SL(2, k)))
  finite_image_left := by simpa using φ.finite_image_left
  isSemisimple_toMonoidHom w := by simpa using φ.isSemisimple_toMonoidHom w
  isAlgebraic_comp_inl_comp_inr := by
    rw [← MonoidHom.comp_assoc, MonoidHom.noncommCoprod_comp_inl]
    exact φ.isAlgebraic_comp_inr
  isAlgebraic_comp_inr := by rwa [MonoidHom.noncommCoprod_comp_inr]

variable (φ : AdmissibleParameter σ I) (θ : SL(2, k) →* LGroup σ k) (hθ : LGroup.IsAlgebraic θ)
  (h : ∀ x s, Commute (φ x) (θ s))

@[simp]
theorem coprodSL2_apply (x : (W × SL(2, k)) × SL(2, k)) : φ.coprodSL2 θ hθ h x = φ x.1 * θ x.2 :=
  (rfl)

@[simp]
theorem restrict_coprodSL2 : (φ.coprodSL2 θ hθ h).restrict = φ :=
  ext fun x ↦ by simp

@[simp]
theorem arthurSL2_coprodSL2 : (φ.coprodSL2 θ hθ h).arthurSL2 = θ :=
  MonoidHom.ext fun s ↦ by simp

/-- Conjugation of the Arthur parameter `(x, s) ↦ φ x * θ s` conjugates `φ` and `θ`. -/
theorem smul_coprodSL2 [SeparatelyContinuousMul (LGroup σ k)]
    (x : (rightHom : LGroup σ k →* W).ker) :
    x • φ.coprodSL2 θ hθ h =
      (x • φ).coprodSL2 ((MulAut.conj (x : LGroup σ k)).toMonoidHom.comp θ) (hθ.conj x)
        fun y s ↦ (h y s).map (MulAut.conj (x : LGroup σ k)) :=
  ArthurParameter.ext_restrict (by simp) (by simp)

end Prod

/-- An admissible parameter `φ`, as the Arthur parameter `(x, s) ↦ φ x` trivial on the Arthur
`SL₂`. -/
def toArthurParameter (φ : AdmissibleParameter σ I) : ArthurParameter σ I where
  toMonoidHom := φ.toMonoidHom.comp (MonoidHom.fst _ _)
  rightHom_comp_toMonoidHom := by rw [← MonoidHom.comp_assoc, φ.rightHom_comp_toMonoidHom]
  continuous_toMonoidHom := φ.continuous_toMonoidHom.comp continuous_fst
  finite_image_left := φ.finite_image_left
  isSemisimple_toMonoidHom := φ.isSemisimple_toMonoidHom
  isAlgebraic_comp_inl_comp_inr := φ.isAlgebraic_comp_inr
  isAlgebraic_comp_inr := by
    rw [MonoidHom.comp_assoc, MonoidHom.fst_comp_inr, MonoidHom.comp_one]
    exact LGroup.isAlgebraic_one

@[simp]
theorem toArthurParameter_apply (φ : AdmissibleParameter σ I) (x : (W × SL(2, k)) × SL(2, k)) :
    φ.toArthurParameter x = φ x.1 :=
  (rfl)

@[simp]
theorem restrict_toArthurParameter (φ : AdmissibleParameter σ I) :
    φ.toArthurParameter.restrict = φ :=
  ext fun x ↦ by simp

@[simp]
theorem arthurSL2_toArthurParameter (φ : AdmissibleParameter σ I) :
    φ.toArthurParameter.arthurSL2 = 1 :=
  MonoidHom.ext fun s ↦ by simp

theorem toArthurParameter_injective :
    Function.Injective (toArthurParameter : AdmissibleParameter σ I → ArthurParameter σ I) :=
  Function.LeftInverse.injective restrict_toArthurParameter

/-- **The associated Langlands parameter of `φ` is `φ`**, for an admissible parameter `φ` regarded
as an Arthur parameter trivial on the Arthur `SL₂`. -/
@[simp]
theorem admissibleParameter_toArthurParameter (φ : AdmissibleParameter σ I) (χ : W →ₜ* kˣ)
    (hχ : (χ '' (I : Set W)).Finite) : φ.toArthurParameter.admissibleParameter χ hχ = φ :=
  ext fun x ↦ by simp

/-- An Arthur parameter comes from an admissible parameter exactly when it is trivial on the Arthur
`SL₂`. -/
theorem mem_range_toArthurParameter {ψ : ArthurParameter σ I} :
    ψ ∈ Set.range (toArthurParameter : AdmissibleParameter σ I → ArthurParameter σ I) ↔
      ψ.arthurSL2 = 1 := by
  refine ⟨?_, fun h ↦ ⟨ψ.restrict, ArthurParameter.ext fun x ↦ ?_⟩⟩
  · rintro ⟨φ, rfl⟩
    exact φ.arthurSL2_toArthurParameter
  · rw [toArthurParameter_apply, ArthurParameter.apply_of_arthurSL2_eq_one h]

/-- The extension of admissible parameters to Arthur parameters commutes with conjugation. -/
@[simp]
theorem toArthurParameter_smul [SeparatelyContinuousMul (LGroup σ k)]
    (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I) :
    (x • φ).toArthurParameter = x • φ.toArthurParameter :=
  ArthurParameter.ext fun y ↦ by simp

end AdmissibleParameter

namespace ArthurParameter

variable {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}

instance [NeZero (Nat.card σ.range : k)] : Inhabited (ArthurParameter σ I) :=
  ⟨(AdmissibleParameter.standard σ I).toArthurParameter⟩

/-- Every Arthur parameter is the product of its restrictions to `W × SL₂(k)` and to the Arthur
`SL₂`. -/
@[simp]
theorem coprodSL2_restrict_arthurSL2 [IsTopologicalRing k] (ψ : ArthurParameter σ I) :
    ψ.restrict.coprodSL2 ψ.arthurSL2 ψ.isAlgebraic_arthurSL2 ψ.commute_restrict_arthurSL2 = ψ :=
  ext_restrict (by simp) (by simp)

end ArthurParameter

end TauCeti.Langlands
