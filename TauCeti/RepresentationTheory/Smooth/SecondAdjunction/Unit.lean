/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized
public import TauCeti.RepresentationTheory.Smooth.SecondAdjunction.OpenCell
import Mathlib.Tactic.Group

/-!
# The unit of the second adjunction

Let `P` and `Q` be opposite parabolic subgroups of a `p`-adic reductive group `G`, with common Levi
subgroup `M` and unipotent radicals `N` and `N'`. Let `i_P` be normalized parabolic induction from
`P` and `r_Q` the normalized Jacquet functor of `Q`. Bernstein's second adjointness theorem says
that `i_P` is left adjoint to `r_Q`. This file constructs the unit of this adjunction

`η : 𝟭 ⟶ i_P ⋙ r_Q`.

The cell `P N'` is open in `G`. For a smooth representation `W` of `M`, a locally constant function
`t : N' → W` with compact support extends by zero to a vector `f` of `i_P W` supported in `P N'`,
and `η` sends `∫ t dμ` to the class of `f`, for a chosen Haar measure `μ` on `N'`. The modulus
characters of `P` and `Q` are inverse to each other on `M`, so that the two normalizations cancel
the modulus by which `M` acts on `μ`, and `η` is `M`-equivariant.

The statements are for topological groups, with the needed properties of `P` and `Q` as hypotheses,
and for a commutative coefficient ring `A` with a unit `r` such that `r ^ 2 = q`.

## Main definitions

* `TauCeti.SmoothRep.secondAdjunctionUnit`: the unit `η`.

## Main results

* `TauCeti.SmoothRep.secondAdjunctionUnit_app_hom_hom_integral`: the formula `∫ t dμ ↦ [f]`.
* `TauCeti.SmoothRep.mono_secondAdjunctionUnit_app`: `η` is injective on every smooth
  representation.
* `TauCeti.SmoothRep.exists_secondAdjunctionUnit_app_hom_hom_eq_iff`: the image of `η`.
* `TauCeti.SmoothRep.secondAdjunctionUnit_app_hom_hom_smul_apply_one`,
  `TauCeti.SmoothRep.isIso_secondAdjunctionUnit_app`: for `P = G` the unit is inverse to evaluation
  at `1`, if `μ` has mass `1`, and it is an isomorphism.
* `TauCeti.SmoothRep.not_epi_secondAdjunctionUnit_app`: `η` is not surjective if `W` and `N'` are
  nontrivial and some element of `G` conjugates `N'` into `N`, as for minimal parabolic subgroups.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  unpublished notes, §0.1 and §6.
* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter III, §3.1.
-/

public section

open CategoryTheory Function LocallyConstant Representation Topology

namespace TauCeti.SmoothRep

universe u v v' w'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P Q N N' : Subgroup G} [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] [NonarchimedeanGroup N'] [WeaklyLocallyCompactSpace N']
  [T2Space N'] [(N'.subgroupOf Q).Normal]
  (hN' : ∀ C : Set N', IsCompact C →
    ∃ U : CompactOpenSubgroup N', HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (μ : HaarMeasureWithValues A N') {U₀ : CompactOpenSubgroup N'}
  (hμ : IsUnit (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)))
  (h : IsOpenEmbedding fun x : P × N' ↦ (x.1 : G) * x.2)
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]
  (φ : P →ₜ* M) (ι : M →ₜ* Q) (ι' : M → P) (hιι' : ∀ m, (ι' m : G) = ι m)
  (hι' : ∀ m, φ (ι' m) = m) (hP : P ≤ Subgroup.normalizer (N : Set G))
  (hQ : Q ≤ Subgroup.normalizer (N' : Set G)) (hN'Q : N' ≤ Q) {q : ℕ} (hq : 1 < q)
  (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
  (hmod' : ∀ p : Q, ∃ k : ℤ, N'.conjModulus (Subgroup.inclusion hQ p) = (q : ℚ≥0) ^ k)
  (hinv : ∀ m, N'.conjModulus (Subgroup.inclusion hQ (ι m)) *
    N.conjModulus (Subgroup.inclusion hP (ι' m)) = 1)
  {r : Aˣ} (hr : (r : A) ^ 2 = q)

include hinv hr in
omit [T2Space N'] [(N'.subgroupOf Q).Normal] [SeparatelyContinuousMul M] in
/-- On `M`, the normalizing characters of `P` and `Q` cancel the modulus of conjugation on `N'`. -/
private theorem modulus_eq_one (m : M) :
    (N'.modulusChar hQ hq hmod' r (ι m))⁻¹ *
      (HaarMeasureWithValues.conjModulus A hQ U₀.isCompact
        (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ) (ι m) *
          N.modulusChar hP hq hmod r (ι' m)) = 1 := by
  obtain ⟨k, hk⟩ := hmod' (ι m)
  have hk' : N.conjModulus (Subgroup.inclusion hP (ι' m)) = (q : ℚ≥0) ^ (-k) := by
    rw [zpow_neg, ← hk]
    exact eq_inv_of_mul_eq_one_right (hinv m)
  rw [HaarMeasureWithValues.conjModulus_eq_modulusChar hQ U₀.isCompact _ hq hmod' (u := r ^ 2)
      (by rw [Units.val_pow_eq_pow_val, hr]),
    Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ _ hk,
    Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ _ hk,
    Subgroup.modulusChar_apply_of_conjModulus_eq _ _ _ _ hk']
  group

/-- **The unit of the second adjunction** `𝟭 ⟶ i_P ⋙ r_Q`, for parabolic subgroups `P` and `Q` with
unipotent radicals `N` and `N'` such that `P N'` is an open cell, and for a Haar measure `μ` on `N'`
that is invertible on some compact open subgroup. It sends `∫ t dμ` to the class of the vector of
`i_P W` supported in `P N'` with restriction `t` to `N'`. -/
noncomputable def secondAdjunctionUnit :
    𝟭 (SmoothRep.{max v w'} A M) ⟶ normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r ⋙
      resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G) ⋙
        normalizedJacquetFunctor A ι hQ hq hmod' r :=
  openCellUnit.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr)

/-- **The characterisation of the unit.** Let `f` be a vector of `i_P W` that vanishes outside the
cell `P N'`, and let its restriction `t` to `N'` have compact support. Then the unit sends `∫ t dμ`
to the class of `f`. -/
theorem secondAdjunctionUnit_app_hom_hom_integral (W : SmoothRep.{max v w'} A M)
    {f : ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W).obj}
    (hf : ∀ g, (∀ (p : P) (n : N'), (p : G) * n ≠ g) → f.val.val g = 0)
    (t : compactlySupported A N' W.obj) (ht : ∀ n : N', f.val.val n = t.val n) :
    ((secondAdjunctionUnit.{u, v, v', w'} hN' μ hμ h φ ι ι' hιι' hι' hP hQ hN'Q hq hmod hmod'
      hinv hr).app W).hom.hom (μ.integral t) =
      Coinvariants.mk (((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W)).obj.ρ.comp
          (N'.subgroupOf Q).subtype) f :=
  openCellUnit_app_hom_hom_integral.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr) W hf t ht

/-- **The image of the unit** consists of the classes of the vectors of `i_P W` that vanish outside
the cell `P N'` and have compact support modulo `P`. -/
theorem exists_secondAdjunctionUnit_app_hom_hom_eq_iff (W : SmoothRep.{max v w'} A M)
    {y : Coinvariants (((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
      ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W)).obj.ρ.comp
        (N'.subgroupOf Q).subtype)} :
    (∃ x, ((secondAdjunctionUnit.{u, v, v', w'} hN' μ hμ h φ ι ι' hιι' hι' hP hQ hN'Q hq hmod hmod'
      hinv hr).app W).hom.hom x = y) ↔
      ∃ f : ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W).obj,
        (∀ g, (∀ (p : P) (n : N'), (p : G) * n ≠ g) → f.val.val g = 0) ∧
          IsCompact (coindSupport f.val) ∧ Coinvariants.mk _ f = y :=
  exists_openCellUnit_app_hom_hom_eq_iff.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr) W

/-- **The unit of the second adjunction is injective** on every smooth representation of `M`. -/
theorem mono_secondAdjunctionUnit_app (W : SmoothRep.{max v w'} A M) :
    Mono ((secondAdjunctionUnit.{u, v, v', w'} hN' μ hμ h φ ι ι' hιι' hι' hP hQ hN'Q hq hmod hmod'
      hinv hr).app W) :=
  mono_openCellUnit_app.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr) W

/-- **The unit for `P = G`** is inverse to the evaluation at `1`, up to the mass of `μ` on the
trivial group `N'`. If this mass is `1`, the unit sends `f 1` to the class of `f`. -/
theorem secondAdjunctionUnit_app_hom_hom_smul_apply_one (hPG : P = ⊤)
    (W : SmoothRep.{max v w'} A M)
    (f : ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W).obj) :
    ((secondAdjunctionUnit.{u, v, v', w'} hN' μ hμ h φ ι ι' hιι' hι' hP hQ hN'Q hq hmod hmod'
      hinv hr).app W).hom.hom (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact) • f.val.val 1) =
      Coinvariants.mk (((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W)).obj.ρ.comp
          (N'.subgroupOf Q).subtype) f :=
  openCellUnit_app_hom_hom_smul_apply_one.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr) hPG W f

/-- The unit is an isomorphism for `P = G`. -/
theorem isIso_secondAdjunctionUnit_app (hPG : P = ⊤)
    (W : SmoothRep.{max v w'} A M) :
    IsIso ((secondAdjunctionUnit.{u, v, v', w'} hN' μ hμ h φ ι ι' hιι' hι' hP hQ hN'Q hq hmod hmod'
      hinv hr).app W) :=
  isIso_openCellUnit_app.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr) hPG W

/-- **The unit is not surjective** if `W` and `N'` are nontrivial and some `w ∈ G` conjugates `N'`
into the elements of `P` with trivial image in `M` and trivial modulus. -/
theorem not_epi_secondAdjunctionUnit_app [Nontrivial N'] {w : G}
    (hwN : ∀ n : N', ∃ p : P, (p : G) = w * n * w⁻¹ ∧ φ p = 1 ∧
      N.conjModulus (Subgroup.inclusion hP p) = 1)
    (W : SmoothRep.{max v w'} A M) [Nontrivial W.obj] :
    ¬ Epi ((secondAdjunctionUnit.{u, v, v', w'} hN' μ hμ h φ ι ι' hιι' hι' hP hQ hN'Q hq hmod hmod'
      hinv hr).app W) :=
  not_epi_openCellUnit_app.{u, v, v', w'} hN' μ hμ h φ
    (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) hN'Q hQ ι ι' hιι' hι' _
    (modulus_eq_one μ hμ ι ι' hP hQ hq hmod hmod' hinv hr)
    (fun n ↦ (hwN n).imp fun _ hp ↦
      ⟨hp.1, hp.2.1, Subgroup.modulusChar_apply_eq_one hP hq hmod r hp.2.2⟩) W

end TauCeti.SmoothRep
