/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.Pullback
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Algebra.Subalgebra.Equalizer
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.RingTheory.Invariant.Free
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.RingHom.Etale

/-!
# Pinching two points of an affine scheme: the étale double cover

Let `A` be an algebra over a commutative ring `R` with two augmentations `ε₁ ε₂ : A →ₐ[R] R`, that
is, two sections `p₁`, `p₂` of `Spec A` over `Spec R`. The equalizer `AlgHom.equalizer ε₁ ε₂` of
the functions taking the same value at both is the ring of `Spec A` with the two sections pinched.

If `Spec A` is irreducible, no Zariski neighbourhood of the pinched section is a union of two
branches. For disjoint sections this file constructs an étale neighbourhood that is such a union.

The **crossed fibre product** `AlgHom.crossedPullback ε₁ ε₂` is the ring of pairs `(a, a')` in
`A × A` with `ε₁ a = ε₂ a'` and `ε₂ a = ε₁ a'`: two copies of `Spec A`, the `p₁` of each glued to
the `p₂` of the other. Exchanging the copies is an involution with quotient the pinched scheme. If
the sections are disjoint, that is, if some function `f` has `f(p₁) = 1` and `f(p₂) = 0`, it is
free and this double cover is étale. If moreover `2f - 1` is invertible, `1` and `T = (f, 1 - f)`,
a root of `X² - X + f(1 - f)`, span it over the equalizer (`AlgHom.exists_equalizer_add_mul_eq`).

Let `(f₁, f₂)` be a pair in the crossed fibre product with `f₁(p₁)` and `f₂(p₂)` invertible and
`f₁(p₂)` and `f₂(p₁)` nilpotent. Inverting it removes from each copy the point where it meets the
other copy a second time, and leaves the wedge of the principal opens of `f₁` and `f₂`.

## Main definitions

* `AlgHom.crossedPullback`: the crossed fibre product, a subalgebra of `A × A`.
* `AlgHom.equalizerToCrossedPullback`: the diagonal map from the equalizer.
* `AlgHom.crossedPullbackToPullback`, `AlgHom.equalizerToPullback`: for augmentations of two
  `A`-algebras `S₁`, `S₂`, the maps from the crossed fibre product and from the equalizer of the
  induced augmentations of `A` to the wedge `S₁ ×_R S₂`.

## Main results

* `AlgHom.etale_equalizerToCrossedPullback`: the crossed fibre product is étale over the
  equalizer, if some `f` has `ε₁ f = 1` and `ε₂ f = 0`.
* `AlgHom.isLocalizationMap_crossedPullbackToPullback`: let `S₁`, `S₂` be the localizations of `A`
  away from `f₁`, `f₂`, with augmentations `ε₁`, `ε₂`. If `(f₁, f₂)` lies in the crossed fibre
  product and `ε₂ f₁` is nilpotent, inverting `(f₁, f₂)` there gives the wedge `S₁ ×_R S₂`.
* `AlgHom.etale_equalizerToPullback`: for such `S₁`, `S₂`, `ε₁`, `ε₂`, if `ε₂ f₁` and `ε₁ f₂` are
  nilpotent, the wedge `S₁ ×_R S₂` is étale over the equalizer.

## References

* S. U. Chase, D. K. Harrison and A. Rosenberg, *Galois theory and Galois cohomology of
  commutative rings*, Mem. Amer. Math. Soc. 52 (1965), 15–33, Theorem 1.3, for the étaleness of a
  ring over its invariants under a free action of a finite group.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), for
  the fibre product of rings `A ×_{R × R} R` as the pinching of `Spec A` along two sections.
* F. Knudsen, *The projectivity of the moduli space of stable curves II: the stacks `M_{g,n}`*,
  Math. Scand. 52 (1983), 161–199, on identifying two disjoint sections of a curve.
-/

public noncomputable section

namespace AlgHom

section CrossedPullback

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (ε₁ ε₂ : A →ₐ[R] R)

/-- The **crossed fibre product** of two augmentations `ε₁ ε₂ : A →ₐ[R] R`: the subalgebra of
`A × A` of the pairs `(a, a')` with `ε₁ a = ε₂ a'` and `ε₂ a = ε₁ a'`. For commutative rings, its
spectrum is two copies of `Spec A`, the first section of each glued to the second of the other. -/
abbrev crossedPullback : Subalgebra R (A × A) :=
  (ε₁.prod ε₂).pullback (ε₂.prod ε₁)

variable {ε₁ ε₂} in
/-- A pair `(a, a')` is in the crossed fibre product iff `ε₁ a = ε₂ a'` and `ε₂ a = ε₁ a'`. -/
theorem mem_crossedPullback_iff {x : A × A} :
    x ∈ crossedPullback ε₁ ε₂ ↔ ε₁ x.1 = ε₂ x.2 ∧ ε₂ x.1 = ε₁ x.2 := by
  rw [mem_pullback_iff, prod_apply, prod_apply, Prod.mk.injEq]

/-- The diagonal map `b ↦ (b, b)` from the equalizer of `ε₁`, `ε₂` to the crossed fibre product. -/
def equalizerToCrossedPullback : equalizer ε₁ ε₂ →ₐ[R] crossedPullback ε₁ ε₂ :=
  (ε₁.prod ε₂).pullbackLift (ε₂.prod ε₁) (equalizer ε₁ ε₂).val (equalizer ε₁ ε₂).val
    (AlgHom.ext fun b ↦ by simp [(mem_equalizer _ _ _).mp b.property])

@[simp]
theorem coe_equalizerToCrossedPullback_apply (b : equalizer ε₁ ε₂) :
    (equalizerToCrossedPullback ε₁ ε₂ b : A × A) = ((b : A), (b : A)) := by
  simp only [equalizerToCrossedPullback, coe_pullbackLift_apply, Subalgebra.val_apply]

@[simp]
theorem pullbackFst_equalizerToCrossedPullback_apply (b : equalizer ε₁ ε₂) :
    pullbackFst _ _ (equalizerToCrossedPullback ε₁ ε₂ b) = b := by simp [pullbackFst_apply]

@[simp]
theorem pullbackSnd_equalizerToCrossedPullback_apply (b : equalizer ε₁ ε₂) :
    pullbackSnd _ _ (equalizerToCrossedPullback ε₁ ε₂ b) = b := by simp [pullbackSnd_apply]

@[simp]
theorem pullbackFst_comp_equalizerToCrossedPullback :
    (pullbackFst _ _).comp (equalizerToCrossedPullback ε₁ ε₂) = (equalizer ε₁ ε₂).val :=
  pullbackFst_comp_pullbackLift _ _ _

@[simp]
theorem pullbackSnd_comp_equalizerToCrossedPullback :
    (pullbackSnd _ _).comp (equalizerToCrossedPullback ε₁ ε₂) = (equalizer ε₁ ε₂).val :=
  pullbackSnd_comp_pullbackLift _ _ _

end CrossedPullback

/-- **The crossed fibre product is spanned by `1` and `(f, 1 - f)` over the equalizer.** If
`ε₁ f = 1`, `ε₂ f = 0` and `u` is a left inverse of `2f - 1`, every element of the crossed fibre
product is `(b + c f, b + c (1 - f))` with `b` and `c` in the equalizer of `ε₁` and `ε₂`. -/
theorem exists_equalizer_add_mul_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ε₁ ε₂ : A →ₐ[R] R} {f u : A} (hf₁ : ε₁ f = 1) (hf₂ : ε₂ f = 0)
    (hu : u * (2 * f - 1) = 1) {y : A × A} (hy : y ∈ crossedPullback ε₁ ε₂) :
    ∃ b c : equalizer ε₁ ε₂, y = ((b : A) + c * f, (b : A) + c * (1 - f)) := by
  obtain ⟨h₁, h₂⟩ := mem_crossedPullback_iff.mp hy
  have hu₁ := congrArg ε₁ hu
  have hu₂ := congrArg ε₂ hu
  simp only [map_mul, map_sub, map_ofNat, hf₁, hf₂, map_one] at hu₁ hu₂
  have hc : (y.1 - y.2) * u ∈ equalizer ε₁ ε₂ := by
    simp only [mem_equalizer, map_mul, map_sub]
    linear_combination h₁ + h₂ + (ε₁ y.1 - ε₁ y.2) * hu₁ + (ε₂ y.1 - ε₂ y.2) * hu₂
  have hb : y.1 - (y.1 - y.2) * u * f ∈ equalizer ε₁ ε₂ := by
    simp only [mem_equalizer, map_mul, map_sub, hf₁, hf₂]
    linear_combination -h₂ - (ε₁ y.1 - ε₁ y.2) * hu₁
  have h : y.1 - (y.1 - y.2) * (u * (2 * f - 1)) = y.2 := by rw [hu, mul_one, sub_sub_cancel]
  exact ⟨⟨_, hb⟩, ⟨_, hc⟩, Prod.ext (by simp) (h.symm.trans (by noncomm_ring))⟩

/-- Let `s` be the involution `(a, a') ↦ (a', a)` of the crossed fibre product. If some `f` has
`ε₁ f = 1` and `ε₂ f = 0`, the differences `s y - y` generate the unit ideal. -/
private theorem span_range_sub_eq_top_of_coe_eq_swap {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {ε₁ ε₂ : A →ₐ[R] R} {f : A} (hf₁ : ε₁ f = 1) (hf₂ : ε₂ f = 0)
    {s : crossedPullback ε₁ ε₂ → crossedPullback ε₁ ε₂}
    (hs : ∀ y, (s y : A × A) = (y : A × A).swap) :
    Ideal.span (Set.range fun y ↦ s y - y) = ⊤ := by
  let T : crossedPullback ε₁ ε₂ := ⟨(f, 1 - f), by simp [hf₁, hf₂]⟩
  let H : crossedPullback ε₁ ε₂ := ⟨(4 * f * (1 - f), 0), by simp [hf₁, hf₂]⟩
  let K : crossedPullback ε₁ ε₂ :=
    ⟨(1 + 4 * f * (1 - f), 1 + 4 * f * (1 - f)), by simp [hf₁, hf₂]⟩
  -- With `h = 4 * f * (1 - f)`, the differences of `T` and `H` have squares `1 - h` and `h ^ 2`.
  have h1 : K * (s T - T) * (s T - T) + (s H - H) * (s H - H) = 1 := Subtype.ext <| by
    push_cast [T, H, K, hs, Prod.swap_prod_mk, Prod.mk_sub_mk, Prod.mk_mul_mk, Prod.mk_add_mk]
    exact Prod.mk_eq_one.mpr ⟨by noncomm_ring, by noncomm_ring⟩
  rw [Ideal.eq_top_iff_one, ← h1]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨T, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨H, rfl⟩))

/-- **The double cover of a pinching is étale.** If some `f : A` has `ε₁ f = 1` and `ε₂ f = 0`, the
crossed fibre product of the augmentations `ε₁ ε₂ : A →ₐ[R] R` is étale over their equalizer. -/
theorem etale_equalizerToCrossedPullback {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ε₁ ε₂ : A →ₐ[R] R} {f : A} (hf₁ : ε₁ f = 1) (hf₂ : ε₂ f = 0) :
    (equalizerToCrossedPullback ε₁ ε₂).toRingHom.Etale := by
  algebraize [(equalizerToCrossedPullback ε₁ ε₂).toRingHom]
  have halg (b : equalizer ε₁ ε₂) : (algebraMap _ (crossedPullback ε₁ ε₂) b : A × A) = (↑b, ↑b) :=
    coe_equalizerToCrossedPullback_apply ε₁ ε₂ b
  -- The involution `σ` exchanging the components generates a group of order at most two.
  let s (y : crossedPullback ε₁ ε₂) : crossedPullback ε₁ ε₂ := ⟨(y : A × A).swap,
    mem_crossedPullback_iff.mpr ((mem_crossedPullback_iff.mp y.property).symm.imp .symm .symm)⟩
  let σ : crossedPullback ε₁ ε₂ ≃ₐ[equalizer ε₁ ε₂] crossedPullback ε₁ ε₂ :=
    { toFun := s, invFun := s
      left_inv y := Subtype.ext (Prod.swap_swap _), right_inv y := Subtype.ext (Prod.swap_swap _)
      map_mul' _ _ := Subtype.ext (Prod.swap_mul _ _)
      map_add' _ _ := Subtype.ext (Prod.swap_add _ _)
      map_smul' b y := Subtype.ext (by simp [s, Algebra.smul_def, halg]) }
  have hs (y : crossedPullback ε₁ ε₂) : (σ y : A × A) = (y : A × A).swap := by simp [σ, s]
  have hσ : σ ^ 2 = 1 := AlgEquiv.ext fun y ↦ Subtype.ext <| by
    rw [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply, hs, hs, Prod.swap_swap]
  let g₀ : Subgroup.zpowers σ := ⟨σ, Subgroup.mem_zpowers σ⟩
  have hg₀ (y : crossedPullback ε₁ ε₂) : (↑(g₀ • y) : A × A) = (y : A × A).swap := by
    rw [Subgroup.smul_def, AlgEquiv.smul_def, hs]
  have hG (g : Subgroup.zpowers σ) (hg : g ≠ 1) : g = g₀ := Subtype.ext <|
    ((Subgroup.mem_zpowers_iff_of_sq_eq_one hσ).mp g.property).resolve_left (by simpa using hg)
  have := (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, hσ⟩).finite_zpowers
  have : Algebra.IsInvariant (equalizer ε₁ ε₂) (crossedPullback ε₁ ε₂) (Subgroup.zpowers σ) := by
    refine ⟨fun y hy ↦ ?_⟩
    have h : (y : A × A).2 = (y : A × A).1 :=
      congrArg Prod.fst ((hg₀ y).symm.trans (congrArg Subtype.val (hy g₀)))
    have hy₁ := (mem_crossedPullback_iff.mp y.property).1.trans (congrArg ε₂ h)
    exact ⟨⟨_, (mem_equalizer _ _ _).mpr hy₁⟩, Subtype.ext ((halg _).trans (Prod.ext rfl h.symm))⟩
  have : FaithfulSMul (equalizer ε₁ ε₂) (crossedPullback ε₁ ε₂) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun b c h ↦ Subtype.ext <| by
      simpa only [halg] using congrArg (fun z : crossedPullback ε₁ ε₂ ↦ (z : A × A).1) h
  refine RingHom.etale_algebraMap.mpr (TauCeti.MulSemiringAction.etale
    (G := Subgroup.zpowers σ) fun g hg ↦ ?_)
  simpa only [hG g hg] using span_range_sub_eq_top_of_coe_eq_swap hf₁ hf₂ hg₀

section Wedge

variable {R : Type*} (A : Type*) {S₁ S₂ : Type*} [CommSemiring R] [CommSemiring A] [Semiring S₁]
  [Semiring S₂] [Algebra R A] [Algebra R S₁] [Algebra R S₂] [Algebra A S₁] [Algebra A S₂]
  [IsScalarTower R A S₁] [IsScalarTower R A S₂] (ε₁ : S₁ →ₐ[R] R) (ε₂ : S₂ →ₐ[R] R)

/-- For augmentations `ε₁`, `ε₂` of two `A`-algebras `S₁`, `S₂`, the map from the crossed fibre
product of the induced augmentations of `A` to the wedge `S₁ ×_R S₂`, sending `(a, a')` to the
pair of the image of `a` in `S₁` and the image of `a'` in `S₂`. -/
def crossedPullbackToPullback :
    crossedPullback (ε₁.comp (IsScalarTower.toAlgHom R A S₁))
      (ε₂.comp (IsScalarTower.toAlgHom R A S₂)) →ₐ[R] ε₁.pullback ε₂ :=
  pullbackMap _ _ ε₁ ε₂ (IsScalarTower.toAlgHom R A S₁) (IsScalarTower.toAlgHom R A S₂)
    (AlgHom.fst R R R) (fst_prod _ _).symm (fst_prod _ _).symm

@[simp]
theorem coe_crossedPullbackToPullback_apply (x : crossedPullback (ε₁.comp _) (ε₂.comp _)) :
    (crossedPullbackToPullback A ε₁ ε₂ x : S₁ × S₂) =
      (algebraMap A S₁ (x : A × A).1, algebraMap A S₂ (x : A × A).2) := by
  simp only [crossedPullbackToPullback, coe_pullbackMap_apply, IsScalarTower.coe_toAlgHom']

@[simp]
theorem pullbackFst_crossedPullbackToPullback_apply (x) :
    pullbackFst ε₁ ε₂ (crossedPullbackToPullback A ε₁ ε₂ x) =
      algebraMap A S₁ (pullbackFst _ _ x) := by simp [pullbackFst_apply]

@[simp]
theorem pullbackSnd_crossedPullbackToPullback_apply (x) :
    pullbackSnd ε₁ ε₂ (crossedPullbackToPullback A ε₁ ε₂ x) =
      algebraMap A S₂ (pullbackSnd _ _ x) := by simp [pullbackSnd_apply]

@[simp]
theorem pullbackFst_comp_crossedPullbackToPullback :
    (pullbackFst ε₁ ε₂).comp (crossedPullbackToPullback A ε₁ ε₂) =
      (IsScalarTower.toAlgHom R A S₁).comp (pullbackFst _ _) :=
  pullbackFst_comp_pullbackMap _ _ _ _ _

@[simp]
theorem pullbackSnd_comp_crossedPullbackToPullback :
    (pullbackSnd ε₁ ε₂).comp (crossedPullbackToPullback A ε₁ ε₂) =
      (IsScalarTower.toAlgHom R A S₂).comp (pullbackSnd _ _) :=
  pullbackSnd_comp_pullbackMap _ _ _ _ _

/-- For augmentations `ε₁`, `ε₂` of two `A`-algebras `S₁`, `S₂`, the map from the equalizer of the
induced augmentations of `A` to the wedge `S₁ ×_R S₂` given by `A → S₁` and `A → S₂`. -/
def equalizerToPullback :
    equalizer (ε₁.comp (IsScalarTower.toAlgHom R A S₁))
      (ε₂.comp (IsScalarTower.toAlgHom R A S₂)) →ₐ[R] ε₁.pullback ε₂ :=
  (crossedPullbackToPullback A ε₁ ε₂).comp (equalizerToCrossedPullback _ _)

/-- The map from the equalizer to the wedge factors through the crossed fibre product. -/
theorem crossedPullbackToPullback_comp_equalizerToCrossedPullback :
    (crossedPullbackToPullback A ε₁ ε₂).comp (equalizerToCrossedPullback _ _) =
      equalizerToPullback A ε₁ ε₂ :=
  (rfl)

@[simp]
theorem coe_equalizerToPullback_apply (b : equalizer (ε₁.comp _) (ε₂.comp _)) :
    (equalizerToPullback A ε₁ ε₂ b : S₁ × S₂) = (algebraMap A S₁ b, algebraMap A S₂ b) := by
  simp [equalizerToPullback]

@[simp]
theorem pullbackFst_equalizerToPullback_apply (b) :
    pullbackFst ε₁ ε₂ (equalizerToPullback A ε₁ ε₂ b) = algebraMap A S₁ b := by
  simp [pullbackFst_apply]

@[simp]
theorem pullbackSnd_equalizerToPullback_apply (b) :
    pullbackSnd ε₁ ε₂ (equalizerToPullback A ε₁ ε₂ b) = algebraMap A S₂ b := by
  simp [pullbackSnd_apply]

@[simp]
theorem pullbackFst_comp_equalizerToPullback :
    (pullbackFst ε₁ ε₂).comp (equalizerToPullback A ε₁ ε₂) =
      (IsScalarTower.toAlgHom R A S₁).comp (equalizer _ _).val :=
  AlgHom.ext fun b ↦ by simp

@[simp]
theorem pullbackSnd_comp_equalizerToPullback :
    (pullbackSnd ε₁ ε₂).comp (equalizerToPullback A ε₁ ε₂) =
      (IsScalarTower.toAlgHom R A S₂).comp (equalizer _ _).val :=
  AlgHom.ext fun b ↦ by simp

end Wedge

/-- **The wedge is a localization of the double cover.** Let `S₁` and `S₂` be the localizations
of `A` away from `f₁` and `f₂`, with augmentations `ε₁` and `ε₂`, and let `τ = (f₁, f₂)` lie in
the crossed fibre product of the induced augmentations of `A`, with `f₁` nilpotent at the second
section. Then the wedge `S₁ ×_R S₂` is the localization of that product away from `τ`. -/
theorem isLocalizationMap_crossedPullbackToPullback {R A S₁ S₂ : Type*} [CommSemiring R]
    [CommSemiring A] [CommSemiring S₁] [CommSemiring S₂] [Algebra R A] [Algebra R S₁] [Algebra R S₂]
    [Algebra A S₁] [Algebra A S₂] [IsScalarTower R A S₁] [IsScalarTower R A S₂]
    {ε₁ : S₁ →ₐ[R] R} {ε₂ : S₂ →ₐ[R] R}
    (τ : crossedPullback (ε₁.comp (IsScalarTower.toAlgHom R A S₁))
      (ε₂.comp (IsScalarTower.toAlgHom R A S₂)))
    [IsLocalization.Away (τ : A × A).1 S₁] [IsLocalization.Away (τ : A × A).2 S₂]
    (hτ : IsNilpotent (ε₂ (algebraMap A S₂ (τ : A × A).1))) :
    (Submonoid.powers τ).IsLocalizationMap (crossedPullbackToPullback A ε₁ ε₂) := by
  obtain ⟨h, h'⟩ := mem_crossedPullback_iff.mp τ.property
  simp only [comp_apply, IsScalarTower.coe_toAlgHom'] at h h'
  obtain ⟨k, hk⟩ := hτ
  have hk' : ε₁ (algebraMap A S₁ (τ : A × A).2) ^ k = 0 := by rw [← h', hk]
  refine ⟨?_, fun z ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact isUnit_of_map_unit (ε₁.pullback ε₂).val _
      (by simp [Prod.isUnit_iff, IsLocalization.Away.algebraMap_isUnit, IsUnit.pow])
  · obtain ⟨n, a₁, h₁⟩ := IsLocalization.Away.surj (τ : A × A).1 (z : S₁ × S₂).1
    obtain ⟨m, a₂, h₂⟩ := IsLocalization.Away.surj (τ : A × A).2 (z : S₁ × S₂).2
    have hz := pullback_comm_sq_apply ε₁ ε₂ z
    refine ⟨(⟨(a₁ * (τ : A × A).1 ^ (m + k), a₂ * (τ : A × A).2 ^ (n + k)),
      mem_crossedPullback_iff.mpr ⟨?_, ?_⟩⟩, ⟨_, n + m + k, rfl⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp only [comp_apply, IsScalarTower.coe_toAlgHom', map_mul, map_pow, ← h₁, ← h₂, hz, h]
      ring
    · simp [pow_add, hk, hk']
    · simp [← h₁, pow_add, mul_assoc]
    · simp [← h₂, add_comm n m, pow_add, mul_assoc]
  · have hxy' := congrArg Subtype.val hxy
    simp only [coe_crossedPullbackToPullback_apply, Prod.mk.injEq] at hxy'
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (τ : A × A).1 hxy'.1
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (τ : A × A).2 hxy'.2
    refine ⟨⟨_, m + n, rfl⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp [pow_add, mul_assoc, hn]
    · simp [pow_add, mul_right_comm _ (_ ^ n), hm]

/-- **A pinching is étale locally a wedge.** Let `S₁`, `S₂` be the localizations of `A` away from
`f₁`, `f₂`, with augmentations `ε₁`, `ε₂`. If the values of `ε₂` at `f₁` and of `ε₁` at `f₂` are
nilpotent, `S₁ ×_R S₂` is étale over the equalizer of the two induced augmentations of `A`. -/
theorem etale_equalizerToPullback {R A S₁ S₂ : Type*} [CommRing R] [CommRing A] [CommRing S₁]
    [CommRing S₂] [Algebra R A] [Algebra R S₁] [Algebra R S₂] [Algebra A S₁] [Algebra A S₂]
    [IsScalarTower R A S₁] [IsScalarTower R A S₂] {ε₁ : S₁ →ₐ[R] R} {ε₂ : S₂ →ₐ[R] R}
    {f₁ f₂ : A} [IsLocalization.Away f₁ S₁] [IsLocalization.Away f₂ S₂]
    (h₁₂ : IsNilpotent (ε₂ (algebraMap A S₂ f₁))) (h₂₁ : IsNilpotent (ε₁ (algebraMap A S₁ f₂))) :
    (equalizerToPullback A ε₁ ε₂).toRingHom.Etale := by
  -- Replace `f₁` and `f₂` by functions `g₁` and `g₂` with values `1, 0` and `0, 1`.
  obtain ⟨g₁, _, h₁, h₁'⟩ := IsLocalization.Away.exists_isLocalizationAway_apply_eq_one f₁ ε₁
    ((ε₂ : S₂ →+* R).comp (algebraMap A S₂)) (by simpa using h₁₂)
  obtain ⟨g₂, _, h₂, h₂'⟩ := IsLocalization.Away.exists_isLocalizationAway_apply_eq_one f₂ ε₂
    ((ε₁ : S₁ →+* R).comp (algebraMap A S₁)) (by simpa using h₂₁)
  simp only [RingHom.comp_apply, RingHom.coe_coe] at h₁' h₂'
  let τ : crossedPullback (ε₁.comp (IsScalarTower.toAlgHom R A S₁))
      (ε₂.comp (IsScalarTower.toAlgHom R A S₂)) :=
    ⟨(g₁, g₂), mem_crossedPullback_iff.mpr (by simp [h₁, h₂, h₁', h₂'])⟩
  algebraize [(crossedPullbackToPullback A ε₁ ε₂).toRingHom]
  have : IsLocalization.Away τ (ε₁.pullback ε₂) :=
    ⟨isLocalizationMap_crossedPullbackToPullback τ ⟨1, by simp [τ, h₁']⟩⟩
  rw [← crossedPullbackToPullback_comp_equalizerToCrossedPullback, toRingHom_eq_coe, comp_toRingHom]
  exact RingHom.Etale.comp
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (A := ε₁.pullback ε₂) τ))
    (etale_equalizerToCrossedPullback (ε₁ := ε₁.comp (IsScalarTower.toAlgHom R A S₁))
      (ε₂ := ε₂.comp (IsScalarTower.toAlgHom R A S₂)) (f := g₁) (by simp [h₁]) (by simp [h₁']))

end AlgHom
