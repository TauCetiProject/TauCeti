/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Supplement
public import TauCeti.RepresentationTheory.DegeneratePrincipalSeries.Siegel

/-!
# The compact picture of the Siegel degenerate principal series

Let `E / F` be a quadratic étale algebra, `V` a signed hermitian space over `E` of rank `n`, and
`I(χ, s)` the degenerate principal series of the unitary similitude group `GU(W)` of
`W = V ⊕ (-V)`, induced from the Siegel parabolic `P`
(`TauCeti.SignedHermitianSpace.siegelDegeneratePrincipalSeries`). Its vectors are the smooth
functions `f` on `GU(W)` with `f (p g) = δ(p) ^ (1 / 2) χ(det Δ(p))⁻¹ |det Δ(p)|_E ^ s
|ν(p)| ^ (-s n / 2) f(g)` for `p ∈ P`.

Let `K` be an open subgroup of `GU(W)` with `GU(W) = P K` such that `|ν|` and `|det Δ|_E` are
trivial on `P ∩ K`. Over a non-archimedean local field, a special maximal compact subgroup is such
a `K` by the Iwasawa decomposition, since a continuous homomorphism from a compact group to the
positive reals is trivial. This file takes `K` as given. If `V ≠ 0`, `2` is invertible in `E` and
the absolute value of `F` is bounded by `1` on an open valuation subring of `F`, then such a `K`
exists by `TauCeti.SignedHermitianSpace.exists_isOpen_siegelParabolic_mul_eq_univ`, in
`TauCeti.LinearAlgebra.SesquilinearForm.Doubling.Siegel.OpenSupplement`. On `P ∩ K`
the covariance character of `I(χ, s)` is then `χ(det Δ)⁻¹` for every `s`
(`TauCeti.SignedHermitianSpace.coe_siegelNormalizedCharacter_eq_of_abs_eq_one`). So restricting
functions to `K` identifies every fiber `I(χ, s)`, as a representation of `K`, with one space
`TauCeti.SignedHermitianSpace.siegelCompactPicture`: the smooth functions `φ` on `K` with
`φ (p k) = χ(det Δ(p))⁻¹ φ(k)` for `p ∈ P ∩ K`, which depends neither on `s` nor on `v`. This is
the *compact picture* of `I(χ, s)`. The inverse extends `φ` to the function
`p k ↦ δ(p) ^ (1 / 2) χ(det Δ(p))⁻¹ |det Δ(p)|_E ^ s |ν(p)| ^ (-s n / 2) φ(k)` of `I(χ, s)`.

The identification is the restriction of coinduction to a supplement,
`Representation.coindResEquivOfMulEqUniv`, together with the comparison of smooth vectors
`Representation.coindRes_mem_smoothVectors_iff`. Since the compact picture does not depend on
`s`, it is a common space in which the fibers `I(χ, s)` and families of sections `s ↦ f s` can be
compared; holomorphic and polynomial sections are not treated here.

## Main definitions

* `TauCeti.SignedHermitianSpace.siegelCompactPicture`: the smooth functions on `K` covariant under
  `P ∩ K` by `χ(det Δ)⁻¹`, with `K` acting by right translation.
* `TauCeti.SignedHermitianSpace.siegelCompactPictureEquiv`: for `GU(W) = P K` with `K` open and
  `|ν|`, `|det Δ|_E` trivial on `P ∩ K`, the isomorphism of representations of `K` from `I(χ, s)` to
  the compact picture given by restriction to `K`.

## Main results

* `TauCeti.SignedHermitianSpace.siegelDegeneratePrincipalSeries_ext_on`: under `GU(W) = P K`, two
  vectors of `I(χ, s)` that agree on `K` are equal.
* `TauCeti.SignedHermitianSpace.siegelDegeneratePrincipalSeries_pi_ext_on`: two families of
  sections `s ↦ f s` whose restrictions to `K` agree for every `s` are equal.
* `TauCeti.SignedHermitianSpace.siegelCompactPictureEquiv_symm_apply_mul`: the extension of a
  compact-picture function `φ` takes the value `δ(p) ^ (1 / 2) χ(det Δ(p))⁻¹ |det Δ(p)|_E ^ s
  |ν(p)| ^ (-s n / 2) φ(k)` at `p k`, and the value `φ(k)` at `k`
  (`TauCeti.SignedHermitianSpace.siegelCompactPictureEquiv_symm_apply`).

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.2.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §3.1.
-/

public section

open Module
open scoped NNReal Pointwise

namespace TauCeti.SignedHermitianSpace

section Carrier

variable {F E V : Type*} [CommRing F] [CommRing E] [StarRing E] [Algebra F E] [AddCommGroup V]
  [Module E V] [Module.Free E V] [Module.Finite E V] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace F] [ContinuousMul F]

variable (F)

/-- **The compact picture of the Siegel degenerate principal series.** For a subgroup `K` of the
unitary similitude group `GU(W)` of `W = V ⊕ (-V)` and a character `χ` of `Eˣ`, the smooth
functions `φ` on `K` with `φ (p k) = χ(det Δ(p))⁻¹ φ(k)` for `p` in `P ∩ K`, where `P` is the
Siegel parabolic, with `K` acting by right translation. It does not depend on `s`: when `K` is
open, `GU(W) = P K` and `|ν|`, `|det Δ|_E` are trivial on `P ∩ K`, restriction to `K` identifies
every fiber `I(χ, s)` with it (`siegelCompactPictureEquiv`). -/
noncomputable def siegelCompactPicture (K : Subgroup (H.form.doubled.similitudeGroup F))
    (χ : Eˣ →* ℂˣ) :
    Subrepresentation (Representation.coind
      (Subgroup.inclusion (inf_le_right :
        (H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) ⊓ K ≤ K))
      (Representation.ofLinearCharacter
        (((χ.comp (LinearEquiv.det.comp (H.form.siegelDiagHom F))).comp
          (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F) : _ →* _)).comp
          (Subgroup.inclusion inf_le_left))⁻¹)) :=
  Representation.smoothVectors _

variable {F}

/-- A function on `K` covariant under `P ∩ K` by `χ(det Δ)⁻¹` lies in the compact picture exactly
when its stabilizer under right translation by `K` is open. -/
theorem mem_siegelCompactPicture_iff {K : Subgroup (H.form.doubled.similitudeGroup F)}
    {χ : Eˣ →* ℂˣ}
    {φ : Representation.coindV
      (Subgroup.inclusion (inf_le_right :
        (H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) ⊓ K ≤ K))
      (Representation.ofLinearCharacter
        (((χ.comp (LinearEquiv.det.comp (H.form.siegelDiagHom F))).comp
          (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F) : _ →* _)).comp
          (Subgroup.inclusion inf_le_left))⁻¹)} :
    φ ∈ H.siegelCompactPicture F K χ ↔
      IsOpen ((Representation.coind _ _).stabilizer φ : Set K) :=
  Representation.mem_smoothVectors_iff

/-- Two vectors of the compact picture are equal if they are equal as functions on `K`. -/
@[ext]
theorem siegelCompactPicture_ext {K : Subgroup (H.form.doubled.similitudeGroup F)}
    {χ : Eˣ →* ℂˣ} {φ φ' : H.siegelCompactPicture F K χ} (h : ∀ k, φ.val.val k = φ'.val.val k) :
    φ = φ' :=
  Subtype.ext (Subtype.ext (funext h))

/-- **The covariance of the compact picture.** A vector `φ` of the compact picture satisfies
`φ (p k) = χ(det Δ(p))⁻¹ φ(k)` for every `p` in the Siegel parabolic with `p ∈ K`. -/
theorem siegelCompactPicture_apply_mul {K : Subgroup (H.form.doubled.similitudeGroup F)}
    {χ : Eˣ →* ℂˣ} (φ : H.siegelCompactPicture F K χ) (p : H.form.siegelParabolic F)
    (hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K) (k : K) :
    φ.val.val (⟨_, hp⟩ * k) =
      (χ (LinearEquiv.det (H.form.siegelDiagHom F p)) : ℂ)⁻¹ * φ.val.val k := by
  have hmem : Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈
      (H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) ⊓ K :=
    ⟨by simp [Subgroup.mem_subgroupOf], hp⟩
  have hx : Subgroup.inclusion inf_le_right (⟨_, hmem⟩ :
      ↥((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) ⊓ K)) =
      (⟨_, hp⟩ : K) :=
    Subtype.ext (Subgroup.coe_inclusion _ _)
  have hp' : Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F)
      (Subgroup.inclusion inf_le_left (⟨_, hmem⟩ :
        ↥((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) ⊓ K))) = p :=
    Subtype.ext (by simp)
  simpa [← hx, hp', Units.val_inv_eq_inv_val] using φ.val.property ⟨_, hmem⟩ k

/-- The subgroup `K` acts on the compact picture by right translation. -/
@[simp]
theorem siegelCompactPicture_toRepresentation_apply
    {K : Subgroup (H.form.doubled.similitudeGroup F)} {χ : Eˣ →* ℂˣ} (k x : K)
    (φ : H.siegelCompactPicture F K χ) :
    ((H.siegelCompactPicture F K χ).toRepresentation k φ).val.val x = φ.val.val (x * k) := by
  rw [Subrepresentation.coe_toRepresentation_apply, Representation.coe_coind_apply]

end Carrier

section Restriction

variable {F E V : Type*} [CommRing F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Invertible (2 : E)] [Module.Free E V] [Module.Finite E V] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace F] [ContinuousMul F]

/-- **A vector of the degenerate principal series is determined by its restriction to a
supplement.** If `GU(W) = P K`, two vectors of `I(χ, s)` that agree on `K` are equal. -/
theorem siegelDegeneratePrincipalSeries_ext_on {K : Subgroup (H.form.doubled.similitudeGroup F)}
    (hPK : ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ)
    {v : F →*₀ ℝ≥0} {χ : Eˣ →* ℂˣ} {s : ℂ} {f f' : H.siegelDegeneratePrincipalSeries F v χ s}
    (h : ∀ k ∈ K, f.val.val k = f'.val.val k) : f = f' :=
  Subtype.ext <| Representation.coindRes_injective (τ := MonoidHom.comp _
    (Subgroup.inclusion inf_le_left)) (fun _ ↦ rfl) hPK <| Subtype.ext <| funext fun k ↦ by
    simpa using h k k.property

/-- **Families of sections are determined on a supplement.** If `GU(W) = P K`, two families
`s ↦ f s` and `s ↦ f' s` of vectors of `I(χ, s)` whose restrictions to `K` agree for every `s`
are equal. -/
theorem siegelDegeneratePrincipalSeries_pi_ext_on
    {K : Subgroup (H.form.doubled.similitudeGroup F)}
    (hPK : ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ)
    {v : F →*₀ ℝ≥0} {χ : Eˣ →* ℂˣ} {f f' : ∀ s, H.siegelDegeneratePrincipalSeries F v χ s}
    (h : ∀ s, ∀ k ∈ K, (f s).val.val k = (f' s).val.val k) : f = f' :=
  funext fun s ↦ H.siegelDegeneratePrincipalSeries_ext_on hPK (h s)

end Restriction

section Equiv

variable {F E V : Type*} [Field F] [StarMul F] [TrivialStar F] [CommRing E] [StarRing E]
  [Nontrivial E] [Algebra F E] [StarModule F E] [AddCommGroup V] [Module E V] [Module F V]
  [IsScalarTower F E V] [Module.Free E V] [Module.Finite E V] [Invertible (2 : E)] {ε : ℤˣ}
  (H : SignedHermitianSpace E V (starRingEnd E) ε)
  {K : Subgroup (H.form.doubled.similitudeGroup F)}

/-- On `P ∩ K` the covariance character of `I(χ, s)` is the character `χ(det Δ)⁻¹` of the
compact picture, when `|ν|` and `|det Δ|_E` are trivial on `P ∩ K`. -/
private theorem ofLinearCharacter_siegelCompactPicture_eq
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) {v : F →*₀ ℝ≥0} (χ : Eˣ →* ℂˣ) (s : ℂ)
    (hKν : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1)
    (hKdet : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1)
    (x : ↥((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) ⊓ K)) :
    Representation.ofLinearCharacter
        (((χ.comp (LinearEquiv.det.comp (H.form.siegelDiagHom F))).comp
          (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F) : _ →* _)).comp
          (Subgroup.inclusion inf_le_left))⁻¹ x =
      Representation.ofLinearCharacter ((H.siegelNormalizedCharacter F v χ s).comp
        (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F) : _ →* _))
        (Subgroup.inclusion inf_le_left x) := by
  have hpx : Subgroup.inclusion (H.form.siegelParabolic_le F)
      (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F)
        (Subgroup.inclusion inf_le_left x)) = (x : _) := Subtype.ext (by simp)
  have hp : Subgroup.inclusion (H.form.siegelParabolic_le F)
      (Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F)
        (Subgroup.inclusion inf_le_left x)) ∈ K := by
    rw [hpx]
    exact (Subgroup.mem_inf.1 x.property).2
  refine LinearMap.ext fun z ↦ ?_
  simp only [Representation.ofLinearCharacter_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
    H.coe_siegelNormalizedCharacter_eq_of_abs_eq_one hfix ht v χ s (hKν _ hp) (hKdet _ hp)]
  simp

variable [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace F] [ContinuousMul F]

/-- **The compact picture of `I(χ, s)`.** Let `K` be an open subgroup of `GU(W)` with
`GU(W) = P K` such that `|ν|` and `|det Δ|_E` are trivial on `P ∩ K`. Restricting functions to
`K` is an isomorphism of representations of `K` from the degenerate principal series `I(χ, s)` to
the compact picture `siegelCompactPicture F K χ`, for every `s ∈ ℂ`; so all the fibers `I(χ, s)`
have the same compact picture. Its inverse extends a compact-picture function `φ` to the function
`p k ↦ δ(p) ^ (1 / 2) χ(det Δ(p))⁻¹ |det Δ(p)|_E ^ s |ν(p)| ^ (-s n / 2) φ(k)`
(`siegelCompactPictureEquiv_symm_apply_mul`). -/
noncomputable def siegelCompactPictureEquiv
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (hKo : IsOpen (K : Set (H.form.doubled.similitudeGroup F)))
    (hPK : ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ)
    {v : F →*₀ ℝ≥0} (hKν : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1)
    (hKdet : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1)
    (χ : Eˣ →* ℂˣ) (s : ℂ) :
    Representation.Equiv
      ((H.siegelDegeneratePrincipalSeries F v χ s).toRepresentation.comp K.subtype)
      (H.siegelCompactPicture F K χ).toRepresentation :=
  -- restriction to `K` of the whole coinduction, which then matches smooth vectors on both sides
  let e := Representation.coindResEquivOfMulEqUniv _ _
    (H.ofLinearCharacter_siegelCompactPicture_eq hfix ht χ s hKν hKdet) hPK
  { toFun f := ⟨e f.val, by
      rw [Representation.coe_coindResEquivOfMulEqUniv]
      exact (Representation.coindRes_mem_smoothVectors_iff hKo _ hPK).2
        (Representation.mem_smoothVectors_iff.2
          (H.mem_siegelDegeneratePrincipalSeries_iff.1 f.property))⟩
    invFun φ := ⟨e.symm φ.val,
      H.mem_siegelDegeneratePrincipalSeries_iff.2 <| Representation.mem_smoothVectors_iff.1 <|
        (Representation.coindResEquivOfMulEqUniv_symm_mem_smoothVectors_iff hKo _ hPK).2
          φ.property⟩
    left_inv f := Subtype.ext <| e.symm_apply_apply f.val
    right_inv φ := Subtype.ext <| e.apply_symm_apply φ.val
    map_add' _ _ := Subtype.ext (map_add _ _ _)
    map_smul' _ _ := Subtype.ext (map_smul _ _ _)
    isIntertwining' k := LinearMap.ext fun f ↦ H.siegelCompactPicture_ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, e,
        siegelCompactPicture_toRepresentation_apply, Representation.coindResEquivOfMulEqUniv_apply,
        siegelDegeneratePrincipalSeries_toRepresentation_apply, MonoidHom.comp_apply,
        Subgroup.coe_subtype, Subgroup.coe_mul] }

/-- The compact picture of a vector of `I(χ, s)` is its restriction to `K`. -/
@[simp]
theorem siegelCompactPictureEquiv_apply
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (hKo : IsOpen (K : Set (H.form.doubled.similitudeGroup F)))
    (hPK : ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ)
    {v : F →*₀ ℝ≥0} (hKν : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1)
    (hKdet : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1)
    (χ : Eˣ →* ℂˣ) (s : ℂ) (f : H.siegelDegeneratePrincipalSeries F v χ s) (k : K) :
    (H.siegelCompactPictureEquiv hfix ht hKo hPK hKν hKdet χ s f).val.val k = f.val.val k :=
  Representation.coindResEquivOfMulEqUniv_apply _ hPK f.val k

/-- The vector of `I(χ, s)` with compact picture `φ` agrees with `φ` on `K`. -/
@[simp]
theorem siegelCompactPictureEquiv_symm_apply
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (hKo : IsOpen (K : Set (H.form.doubled.similitudeGroup F)))
    (hPK : ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ)
    {v : F →*₀ ℝ≥0} (hKν : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1)
    (hKdet : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1)
    (χ : Eˣ →* ℂˣ) (s : ℂ) (φ : H.siegelCompactPicture F K χ) (k : K) :
    ((H.siegelCompactPictureEquiv hfix ht hKo hPK hKν hKdet χ s).symm φ).val.val k =
      φ.val.val k :=
  Representation.coindResEquivOfMulEqUniv_symm_apply _ hPK φ.val k

/-- **Extension from the compact picture.** The vector of `I(χ, s)` with compact picture `φ` takes
the value `δ(p) ^ (1 / 2) χ(det Δ(p))⁻¹ |det Δ(p)|_E ^ s |ν(p)| ^ (-s n / 2) φ(k)` at `p k`, for
`p` in the Siegel parabolic and `k ∈ K`. -/
@[simp]
theorem siegelCompactPictureEquiv_symm_apply_mul
    (hfix : ∀ z : E, IsSelfAdjoint z → z ∈ Set.range (algebraMap F E)) {t : Eˣ}
    (ht : (t : E) ∈ skewAdjoint E) (hKo : IsOpen (K : Set (H.form.doubled.similitudeGroup F)))
    (hPK : ((H.form.siegelParabolic F).subgroupOf (H.form.doubled.similitudeGroup F) : Set _) *
      (K : Set (H.form.doubled.similitudeGroup F)) = Set.univ)
    {v : F →*₀ ℝ≥0} (hKν : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v ((p : ((V × V) ≃ₗ[E] V × V) × Fˣ).2 : F) = 1)
    (hKdet : ∀ p : H.form.siegelParabolic F,
      Subgroup.inclusion (H.form.siegelParabolic_le F) p ∈ K →
      v (Algebra.norm F (LinearMap.det (H.form.siegelDiagHom F p : Module.End E V))) = 1)
    (χ : Eˣ →* ℂˣ) (s : ℂ) (φ : H.siegelCompactPicture F K χ) (p : H.form.siegelParabolic F)
    (k : K) :
    ((H.siegelCompactPictureEquiv hfix ht hKo hPK hKν hKdet χ s).symm φ).val.val
        (Subgroup.inclusion (H.form.siegelParabolic_le F) p * k) =
      H.siegelNormalizedCharacter F v χ s p * φ.val.val k := by
  have hp : Subgroup.inclusion (H.form.siegelParabolic_le F) p =
      ((Subgroup.subgroupOfEquivOfLe (H.form.siegelParabolic_le F)).symm p :
        H.form.doubled.similitudeGroup F) :=
    Subtype.ext (by simp)
  rw [hp]
  exact (Representation.coindResEquivOfMulEqUniv_symm_apply_mul _ hPK φ.val _ k).trans
    (by simp)

end Equiv

end TauCeti.SignedHermitianSpace
