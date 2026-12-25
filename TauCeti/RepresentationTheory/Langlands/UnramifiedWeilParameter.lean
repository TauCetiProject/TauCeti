/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.Topology.Algebra.Group.Semidirect.Product
import TauCeti.Algebra.Group.Action.TwistedConj
import TauCeti.GroupTheory.CrossedCocycle.Inflation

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
    obtain ⟨σ, hw⟩ := exists_eq_inertiaToWeil_mul_zpow (Φ := F⁻¹)
      (weilDegree_eq_ofAdd_one_iff.mpr (by rwa [map_inv])) w
    have ha := congrArg (fun z ↦ μ (weilToAbsolute K z)) hw
    rw [map_mul, weilToAbsolute_inertiaToWeil, map_mul, MonoidHom.mem_ker.mp (hμ σ.property),
      one_mul, inv_zpow', map_zpow] at ha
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
    apply MonoidHom.ext
    intro w
    obtain ⟨σ, hw⟩ := exists_eq_inertiaToWeil_mul_zpow (Φ := F⁻¹)
      (weilDegree_eq_ofAdd_one_iff.mpr (by rwa [map_inv])) w
    rw [inv_zpow'] at hw
    rw [hw, map_mul, map_mul, hi, unramifiedWeilParameter_inertiaToWeil,
      map_zpow, map_zpow, ht, unramifiedWeilParameter_apply_of_isArithFrobeniusLift_inv hμ hF t hF]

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
  have horb (d : CrossedCocycle μ) :
      IsUnramifiedWeilMatch hμ hF t d ↔
        ∃ d' ∈ MulAction.orbit H d, (d'.comap (weilToAbsolute K)).toSemidirectHom =
          unramifiedWeilParameter hμ hF t := by
    rw [isUnramifiedWeilMatch_def]
    simp only [MulAction.mem_orbit_iff, exists_exists_eq_and]
  rw [horb, horb, MulAction.orbit_smul]

/-- Matching depends only on the twisted conjugacy class of the prescribed point
over geometric Frobenius. -/
theorem isUnramifiedWeilMatch_twist_iff (y : H) :
    IsUnramifiedWeilMatch hμ hF (y * t * (μ (weilToAbsolute K F) y)⁻¹) c ↔
      IsUnramifiedWeilMatch hμ hF t c := by
  rw [isUnramifiedWeilMatch_iff, isUnramifiedWeilMatch_iff]
  apply and_congr_right
  intro _
  let φ := (μ (weilToAbsolute K F)).toMonoidHom
  let := φ.twistedConjAction
  let := φ.twistedConjAction.toSMul
  have ho (u : H) : u ∈ MulAction.orbit H (c (weilToAbsolute K F)) ↔
      ∃ x : H, x * c (weilToAbsolute K F) * (μ (weilToAbsolute K F) x)⁻¹ = u := by
    simp only [MulAction.mem_orbit_iff, MonoidHom.twistedConjAction_smul,
      φ, MulEquiv.coe_toMonoidHom]
  rw [← ho, ← ho, ← MulAction.orbit_eq_iff, ← MulAction.orbit_eq_iff]
  have he : y • t = y * t * (μ (weilToAbsolute K F) y)⁻¹ :=
    MonoidHom.twistedConjAction_smul φ y t
  rw [← he, MulAction.orbit_smul]

end TauCeti.Langlands
