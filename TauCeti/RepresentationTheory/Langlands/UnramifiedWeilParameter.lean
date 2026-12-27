/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.GroupTheory.CrossedCocycle.Inflation
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.TwistedConjClasses
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Extension

/-!
# The unramified parameter in the Galois form of the L-group

Let the absolute Galois group of a nonarchimedean local field act on a group
`H` through the unramified quotient. Prescribe a point `t : H` above a lift
`F` of **geometric** Frobenius. At a Weil element `w` take the first coordinate
of the power of `(t, F)` with exponent the negative of the arithmetic Weil
degree. The second coordinate is always the actual Galois image of `w`.
In particular an inertia element maps to itself in the Galois factor.

The parameter is determined by its restriction to inertia and its value at
one geometric Frobenius lift. Its first coordinate factors through the discrete
degree, so even after a change of coefficients only the target topology matters.
Conjugation by a dual point corresponds to twisted conjugation of the prescribed
point by that same element, using the action of geometric Frobenius.

For a Galois section encoded as a crossed cocycle, matching is up to one
simultaneous dual conjugation on the whole Weil group. The equivalent test
at inertia and geometric Frobenius involves twisted conjugation on the
prescribed point. Neither test takes a semisimplification.

See Buzzard–Gee, §§2.2 and 3.2 (arXiv:1009.0785).
-/

public section

noncomputable section

open TauCeti.ClassFieldTheory SemidirectProduct

namespace TauCeti.Langlands

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {H : Type*} [Group H]
  {μ : Field.absoluteGaloisGroup K →* MulAut H} {F : WeilGroup K}
  (hμ : inertiaSubgroup K ≤ μ.ker) (hF : IsArithFrobeniusLift K (weilToAbsolute K F)⁻¹)

/-- The Weil homomorphism with trivial first coordinate on inertia and
first coordinate `t` on geometric Frobenius. -/
def unramifiedWeilParameter (t : H) : WeilGroup K →* H ⋊[μ] Field.absoluteGaloisGroup K where
  toFun w :=
    ⟨((⟨t, weilToAbsolute K F⟩ : H ⋊[μ] Field.absoluteGaloisGroup K) ^
      (-(weilDegree K w).toAdd)).left, weilToAbsolute K w⟩
  map_one' := by simp
  map_mul' w v := by
    have hw : IsArithFrobeniusLift K (weilToAbsolute K F⁻¹) := by rwa [map_inv]
    have ha : μ (weilToAbsolute K w) = μ ((weilToAbsolute K F) ^ (-(weilDegree K w).toAdd)) := by
      have h := GaloisRep.eq_weilUnramifiedHom (μ (weilToAbsolute K F⁻¹))
        (μ.comp (weilToAbsolute K)) (fun _ h ↦ MonoidHom.mem_ker.mp (hμ h)) hw rfl
      rw [← MonoidHom.comp_apply μ (weilToAbsolute K) w, h, GaloisRep.weilUnramifiedHom_apply,
        map_inv, map_inv, inv_zpow', map_zpow]
    have hr (x : H ⋊[μ] Field.absoluteGaloisGroup K) (n : ℤ) :
        (x ^ n).right = x.right ^ n := map_zpow (rightHom (φ := μ)) x n
    apply SemidirectProduct.ext
    · simp only [map_mul, toAdd_mul, neg_add, zpow_add, mul_left, hr, ha]
    · exact map_mul _ _ _

variable (t : H)

@[simp]
theorem unramifiedWeilParameter_right (w : WeilGroup K) :
    (unramifiedWeilParameter hμ hF t w).right = weilToAbsolute K w := (rfl)

theorem unramifiedWeilParameter_left (w : WeilGroup K) :
    (unramifiedWeilParameter hμ hF t w).left =
      ((⟨t, weilToAbsolute K F⟩ : H ⋊[μ] Field.absoluteGaloisGroup K) ^
        (-(weilDegree K w).toAdd)).left := (rfl)

/-- Every geometric Frobenius lift has the prescribed first coordinate. -/
theorem unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv {w : WeilGroup K}
    (hw : IsArithFrobeniusLift K (weilToAbsolute K w)⁻¹) :
    unramifiedWeilParameter hμ hF t w = ⟨t, weilToAbsolute K w⟩ := by
  have hd : -(weilDegree K w).toAdd = 1 := by
    rw [← toAdd_inv, ← map_inv, weilDegree_eq_ofAdd_one_iff.mpr (by rwa [map_inv]), toAdd_ofAdd]
  refine SemidirectProduct.ext ?_ rfl
  rw [unramifiedWeilParameter_left, hd, zpow_one]

/-- The parameter restricted to inertia is the canonical inclusion. -/
@[simp]
theorem unramifiedWeilParameter_inertiaToWeil (σ : inertiaSubgroup K) :
    unramifiedWeilParameter hμ hF t (inertiaToWeil K σ) = inr σ.val := by
  refine SemidirectProduct.ext ?_ (weilToAbsolute_inertiaToWeil σ)
  simp [unramifiedWeilParameter_left]

/-- The unramified parameter is continuous for any topology on the dual group.
Continuity of the Galois action is not required. -/
@[fun_prop]
theorem continuous_unramifiedWeilParameter [TopologicalSpace H] :
    Continuous (unramifiedWeilParameter hμ hF t) := by
  refine SemidirectProduct.continuous_iff.mpr ⟨?_, continuous_weilToAbsolute K⟩
  let x : H ⋊[μ] Field.absoluteGaloisGroup K := ⟨t, weilToAbsolute K F⟩
  have hx : Continuous (GaloisRep.weilUnramifiedCharacter K x⁻¹) := map_continuous _
  simpa only [Function.comp_def, GaloisRep.weilUnramifiedCharacter_apply, inv_zpow,
    unramifiedWeilParameter_left, zpow_neg, x] using
    continuous_left.comp hx

/-- A homomorphism equals the unramified parameter if and only if it agrees on
inertia and on one geometric Frobenius lift. -/
theorem eq_unramifiedWeilParameter_iff (s : WeilGroup K →* H ⋊[μ] Field.absoluteGaloisGroup K) :
    s = unramifiedWeilParameter hμ hF t ↔
      (∀ σ : inertiaSubgroup K, s (inertiaToWeil K σ) = inr σ.val) ∧
      s F = ⟨t, weilToAbsolute K F⟩ := by
  constructor
  · rintro rfl
    exact ⟨unramifiedWeilParameter_inertiaToWeil hμ hF t,
      unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF t hF⟩
  · rintro ⟨hi, ht⟩
    have hw : IsArithFrobeniusLift K (weilToAbsolute K F⁻¹) := by rwa [map_inv]
    refine weilGroup_monoidHom_ext hw (MonoidHom.ext fun σ ↦ ?_) ?_
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hi, unramifiedWeilParameter_inertiaToWeil]
    · rw [map_inv, map_inv, ht,
        unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF t hF]

/-- Evaluating at the chosen Frobenius recovers the prescribing point. -/
theorem unramifiedWeilParameter_injective :
    Function.Injective (unramifiedWeilParameter hμ hF) := by
  intro a b h
  have he := DFunLike.congr_fun h F
  rw [unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF a hF,
    unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF b hF] at he
  exact congrArg SemidirectProduct.left he

/-- Twisting the point over geometric Frobenius conjugates the entire Weil parameter. -/
theorem unramifiedWeilParameter_twist (y : H) (w : WeilGroup K) :
    unramifiedWeilParameter hμ hF (y * t * (μ (weilToAbsolute K F) y)⁻¹) w =
      inl y * unramifiedWeilParameter hμ hF t w * (inl y)⁻¹ := by
  have he : (MulAut.conj (inl y : H ⋊[μ] Field.absoluteGaloisGroup K)).toMonoidHom.comp
      (unramifiedWeilParameter hμ hF t) =
      unramifiedWeilParameter hμ hF (y * t * (μ (weilToAbsolute K F) y)⁻¹) := by
    rw [eq_unramifiedWeilParameter_iff]
    constructor
    · intro σ
      rw [MonoidHom.comp_apply, unramifiedWeilParameter_inertiaToWeil, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, mul_inv_eq_iff_eq_mul, inr_mul_inl, MonoidHom.mem_ker.mp (hμ σ.property)]
      rfl
    · rw [MonoidHom.comp_apply,
        unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF t hF,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mk_eq_inl_mul_inr, mk_eq_inl_mul_inr,
        inl_mul_inl_mul_inr_mul_inv]
  exact DFunLike.congr_fun he.symm w

/-- Conjugacy of the full parameters by the normal factor is exactly equality of the
twisted conjugacy classes of the two points for the action of geometric Frobenius. -/
theorem exists_conj_unramifiedWeilParameter_iff (u : H) :
    (∃ y : H, ∀ w, inl y * unramifiedWeilParameter hμ hF t w * (inl y)⁻¹ =
      unramifiedWeilParameter hμ hF u w) ↔
    ∃ y : H, y * t * (μ (weilToAbsolute K F) y)⁻¹ = u := by
  refine exists_congr fun y ↦ ?_
  simp only [← unramifiedWeilParameter_twist]
  exact DFunLike.ext_iff.symm.trans (unramifiedWeilParameter_injective hμ hF).eq_iff

/-- The parameter is independent of the chosen geometric Frobenius lift. -/
theorem unramifiedWeilParameter_eq {F' : WeilGroup K}
    (hF' : IsArithFrobeniusLift K (weilToAbsolute K F')⁻¹) :
    unramifiedWeilParameter hμ hF t = unramifiedWeilParameter hμ hF' t :=
  (eq_unramifiedWeilParameter_iff hμ hF' t _).mpr
    ⟨unramifiedWeilParameter_inertiaToWeil hμ hF t,
      unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF t hF'⟩

/-- An equivariant change of coefficients commutes with the homomorphism.
In particular the map on coefficients need not be continuous. -/
theorem map_unramifiedWeilParameter {J : Type*} [Group J]
    {ν : Field.absoluteGaloisGroup K →* MulAut J} (hν : inertiaSubgroup K ≤ ν.ker)
    (f : H →* J) (hf : ∀ σ x, f (μ σ x) = ν σ (f x)) :
    (SemidirectProduct.map (φ₁ := μ) (φ₂ := ν) f (MonoidHom.id _)
      (fun σ ↦ MonoidHom.ext (hf σ))).comp (unramifiedWeilParameter hμ hF t) =
      unramifiedWeilParameter hν hF (f t) := by
  rw [eq_unramifiedWeilParameter_iff]
  constructor
  · intro σ
    simp
  · rw [MonoidHom.comp_apply, unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF t hF]
    rfl

variable (c : CrossedCocycle μ)

/-- The restriction of a Galois section equals the unramified parameter if and only if its
dual coordinate is trivial on inertia and correct at geometric Frobenius. -/
theorem toSemidirectHom_eq_unramifiedWeilParameter_iff :
    (c.comap (weilToAbsolute K)).toSemidirectHom = unramifiedWeilParameter hμ hF t ↔
      (∀ σ ∈ inertiaSubgroup K, c σ = 1) ∧ c (weilToAbsolute K F) = t := by
  rw [eq_unramifiedWeilParameter_iff]
  simp [SemidirectProduct.ext_iff, Subtype.forall]

/-- The Galois section of the crossed cocycle, restricted to the Weil group, agrees
with the unramified parameter after a single conjugation by an element of the dual group.
No semisimplification is taken. -/
def IsUnramifiedWeilMatch : Prop :=
  ∃ x : H, ((x • c).comap (weilToAbsolute K)).toSemidirectHom = unramifiedWeilParameter hμ hF t

theorem isUnramifiedWeilMatch_def :
    IsUnramifiedWeilMatch hμ hF t c ↔
      ∃ x : H, ((x • c).comap (weilToAbsolute K)).toSemidirectHom =
        unramifiedWeilParameter hμ hF t :=
  Iff.rfl

/-- Full Weil matching is the conjunction of the inertia test and
twisted conjugacy on a geometric Frobenius. -/
theorem isUnramifiedWeilMatch_iff :
    IsUnramifiedWeilMatch hμ hF t c ↔ (∀ σ ∈ inertiaSubgroup K, c σ = 1) ∧
      ∃ x : H, x * c (weilToAbsolute K F) * (μ (weilToAbsolute K F) x)⁻¹ = t := by
  have hi (x : H) : (∀ σ ∈ inertiaSubgroup K, (x • c) σ = 1) ↔
      ∀ σ ∈ inertiaSubgroup K, c σ = 1 := by
    refine ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ CrossedCocycle.smul_apply_eq_one_of_mem hμ h x hσ⟩
    simpa using CrossedCocycle.smul_apply_eq_one_of_mem hμ h x⁻¹ hσ
  simp only [IsUnramifiedWeilMatch, toSemidirectHom_eq_unramifiedWeilParameter_iff,
    hi, exists_and_left]
  simp only [CrossedCocycle.smul_apply]

/-- Matching is independent of the chosen geometric Frobenius lift. -/
theorem isUnramifiedWeilMatch_congr_lift {F' : WeilGroup K}
    (hF' : IsArithFrobeniusLift K (weilToAbsolute K F')⁻¹) :
    IsUnramifiedWeilMatch hμ hF t c ↔ IsUnramifiedWeilMatch hμ hF' t c := by
  simp only [IsUnramifiedWeilMatch, unramifiedWeilParameter_eq hμ hF t hF']

/-- Conjugating a Galois section by the dual group does not affect matching. -/
@[simp]
theorem isUnramifiedWeilMatch_smul_iff (y : H) :
    IsUnramifiedWeilMatch hμ hF t (y • c) ↔ IsUnramifiedWeilMatch hμ hF t c := by
  simp only [isUnramifiedWeilMatch_def, smul_smul]
  symm
  exact (mul_right_surjective y).exists

/-- Matching depends only on the twisted conjugacy class of the prescribed point
over geometric Frobenius. -/
@[simp]
theorem isUnramifiedWeilMatch_twist_iff (y : H) :
    IsUnramifiedWeilMatch hμ hF (y * t * (μ (weilToAbsolute K F) y)⁻¹) c ↔
      IsUnramifiedWeilMatch hμ hF t c := by
  rw [isUnramifiedWeilMatch_iff, isUnramifiedWeilMatch_iff]
  apply and_congr_right
  intro _
  let φ := (μ (weilToAbsolute K F)).toMonoidHom
  -- View the action of Frobenius as the endomorphism defining the twisted classes.
  change (∃ x, x * c (weilToAbsolute K F) * (φ x)⁻¹ = y * t * (φ y)⁻¹) ↔
    ∃ x, x * c (weilToAbsolute K F) * (φ x)⁻¹ = t
  rw [← MonoidHom.TwistedConjClasses.mk_eq_mk_iff (σ := φ),
    ← MonoidHom.TwistedConjClasses.mk_eq_mk_iff (σ := φ),
    MonoidHom.TwistedConjClasses.mk_mul_mul_inv (σ := φ) y t]

end TauCeti.Langlands
