/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
public import TauCeti.Topology.Algebra.Group.Semidirect.Product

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

include hF in
private theorem pow_inv_mul_mem_inertia (w : WeilGroup K) :
    weilToAbsolute K ((F ^ (-(weilDegree K w).toAdd))⁻¹ * w) ∈ inertiaSubgroup K := by
  have hf : weilDegree K F⁻¹ = Multiplicative.ofAdd 1 :=
    weilDegree_eq_ofAdd_one_iff.mpr (by rwa [map_inv])
  have hd : weilDegree K (F ^ (-(weilDegree K w).toAdd)) = weilDegree K w := by
    rw [zpow_neg, ← inv_zpow, map_zpow, hf, ← ofAdd_zsmul]
    simp
  apply Subgroup.mem_comap.mp ((ker_weilDegree K).le ?_)
  rw [MonoidHom.mem_ker, map_mul, map_inv, hd, inv_mul_cancel]

/-- The Weil homomorphism with trivial first coordinate on inertia and
first coordinate `t` on geometric Frobenius. -/
def unramifiedWeilParameter (t : H) : WeilGroup K →* H ⋊[μ] Field.absoluteGaloisGroup K where
  toFun w :=
    ⟨((⟨t, weilToAbsolute K F⟩ : H ⋊[μ] Field.absoluteGaloisGroup K) ^
      (-(weilDegree K w).toAdd)).left, weilToAbsolute K w⟩
  map_one' := by simp
  map_mul' w v := by
    have ha := MonoidHom.mem_ker.mp (hμ (pow_inv_mul_mem_inertia hF w))
    rw [map_mul, map_inv, map_zpow, map_mul, map_inv, inv_mul_eq_one] at ha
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
theorem unramifiedWeilParameter_of_isArithFrobeniusLift_inv {w : WeilGroup K}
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

/-- Continuity requires no topological hypotheses on the action. -/
@[fun_prop]
theorem continuous_unramifiedWeilParameter [TopologicalSpace H] :
    Continuous (unramifiedWeilParameter hμ hF t) := by
  refine SemidirectProduct.continuous_iff.mpr ⟨?_, continuous_weilToAbsolute K⟩
  let x : H ⋊[μ] Field.absoluteGaloisGroup K := ⟨t, weilToAbsolute K F⟩
  have hx : Continuous (GaloisRep.weilUnramifiedCharacter K x⁻¹) := map_continuous _
  simpa only [Function.comp_def, GaloisRep.weilUnramifiedCharacter_apply, inv_zpow,
    unramifiedWeilParameter_left, zpow_neg, x] using
    continuous_left.comp hx

/-- Equality on inertia and one geometric Frobenius implies equality everywhere. -/
theorem eq_unramifiedWeilParameter_iff (s : WeilGroup K →* H ⋊[μ] Field.absoluteGaloisGroup K) :
    s = unramifiedWeilParameter hμ hF t ↔
      (∀ σ : inertiaSubgroup K, s (inertiaToWeil K σ) = inr σ.val) ∧
      s F = ⟨t, weilToAbsolute K F⟩ := by
  constructor
  · rintro rfl
    exact ⟨unramifiedWeilParameter_inertiaToWeil hμ hF t,
      unramifiedWeilParameter_of_isArithFrobeniusLift_inv hμ hF t hF⟩
  · rintro ⟨hi, ht⟩
    apply MonoidHom.ext
    intro w
    have hr := (range_inertiaToWeil K).ge (Subgroup.mem_comap.mpr
      (pow_inv_mul_mem_inertia hF w))
    obtain ⟨σ, hσ⟩ := hr
    have hw := inv_mul_eq_iff_eq_mul.mp hσ.symm
    rw [hw, map_mul, map_mul, hi, unramifiedWeilParameter_inertiaToWeil,
      map_zpow, map_zpow, ht, unramifiedWeilParameter_of_isArithFrobeniusLift_inv hμ hF t hF]

/-- The parameter is independent of the chosen geometric Frobenius lift. -/
theorem unramifiedWeilParameter_eq {F' : WeilGroup K}
    (hF' : IsArithFrobeniusLift K (weilToAbsolute K F')⁻¹) :
    unramifiedWeilParameter hμ hF t = unramifiedWeilParameter hμ hF' t :=
  (eq_unramifiedWeilParameter_iff hμ hF' t _).mpr
    ⟨unramifiedWeilParameter_inertiaToWeil hμ hF t,
      unramifiedWeilParameter_of_isArithFrobeniusLift_inv hμ hF t hF'⟩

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
  · rw [MonoidHom.comp_apply, unramifiedWeilParameter_of_isArithFrobeniusLift_inv hμ hF t hF]
    rfl

variable (c : CrossedCocycle μ)

/-- The restriction of a Galois section agrees on the Weil group if its
dual coordinate is trivial on inertia and correct at geometric Frobenius. -/
theorem toSemidirectHom_eq_unramifiedWeilParameter_iff :
    (c.comap (weilToAbsolute K)).toSemidirectHom = unramifiedWeilParameter hμ hF t ↔
      (∀ σ ∈ inertiaSubgroup K, c σ = 1) ∧ c (weilToAbsolute K F) = t := by
  rw [eq_unramifiedWeilParameter_iff]
  simp [SemidirectProduct.ext_iff, Subtype.forall]

/-- A single dual conjugation on all of W, with no semisimplification. -/
def IsUnramifiedWeilMatch : Prop :=
  ∃ x : H, ((x • c).comap (weilToAbsolute K)).toSemidirectHom = unramifiedWeilParameter hμ hF t

/-- Full Weil matching is the conjunction of the inertia test and
twisted conjugacy on a geometric Frobenius. -/
theorem isUnramifiedWeilMatch_iff :
    IsUnramifiedWeilMatch hμ hF t c ↔ (∀ σ ∈ inertiaSubgroup K, c σ = 1) ∧
      ∃ x : H, x * c (weilToAbsolute K F) * (μ (weilToAbsolute K F) x)⁻¹ = t := by
  have hi (x : H) : (∀ σ ∈ inertiaSubgroup K, (x • c) σ = 1) ↔
      ∀ σ ∈ inertiaSubgroup K, c σ = 1 := by
    refine forall_congr' fun σ ↦ forall_congr' fun hσ ↦ ?_
    rw [CrossedCocycle.smul_apply, MonoidHom.mem_ker.mp (hμ hσ),
      MulAut.one_apply, mul_inv_eq_one, mul_eq_left]
  simp only [IsUnramifiedWeilMatch, toSemidirectHom_eq_unramifiedWeilParameter_iff,
    hi, exists_and_left]
  simp only [CrossedCocycle.smul_apply]

theorem isUnramifiedWeilMatch_iff_of_change_lift {F' : WeilGroup K}
    (hF' : IsArithFrobeniusLift K (weilToAbsolute K F')⁻¹) :
    IsUnramifiedWeilMatch hμ hF t c ↔ IsUnramifiedWeilMatch hμ hF' t c := by
  simp only [IsUnramifiedWeilMatch, unramifiedWeilParameter_eq hμ hF t hF']

theorem isUnramifiedWeilMatch_smul_iff (y : H) :
    IsUnramifiedWeilMatch hμ hF t (y • c) ↔ IsUnramifiedWeilMatch hμ hF t c := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x * y, by rw [mul_smul]; exact hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x * y⁻¹, by rw [← mul_smul, inv_mul_cancel_right]; exact hx⟩

/-- Twisted conjugacy on the point is exactly the conjugation in the
semidirect product above geometric Frobenius. -/
theorem isUnramifiedWeilMatch_twist_iff (y : H) :
    IsUnramifiedWeilMatch hμ hF (y * t * (μ (weilToAbsolute K F) y)⁻¹) c ↔
      IsUnramifiedWeilMatch hμ hF t c := by
  rw [isUnramifiedWeilMatch_iff, isUnramifiedWeilMatch_iff]
  apply and_congr_right
  intro _
  simp only [← CrossedCocycle.smul_apply]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨y⁻¹ * x, ?_⟩
    rw [mul_smul, CrossedCocycle.smul_apply, hx, map_inv, inv_inv,
      mul_assoc y t, inv_mul_cancel_left, inv_mul_cancel_right]
  · rintro ⟨x, hx⟩
    exact ⟨y * x, by rw [mul_smul, CrossedCocycle.smul_apply, hx]⟩

end TauCeti.Langlands
