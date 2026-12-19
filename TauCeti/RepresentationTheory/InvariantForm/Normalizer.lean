/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Normalizer
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# The normalizer of an absolutely irreducible representation and an invariant form

Let `ρ` be an absolutely irreducible representation of a group `G` on a vector space `V` over a
field `k`, and let `B` be a nonzero invariant bilinear form of `ρ`. An invertible endomorphism `T`
of `V` normalizing the image of `ρ` carries `B` to another invariant form, and the invariant forms
of `ρ` are the multiples of `B`. Hence `T` is a similitude of `B`: there is a unit `μ(T)`, its
*multiplier*, with

`B (T x) (T y) = μ(T) * B x y`.

The operator `T` with its multiplier is an element of the similitude group
`LinearMap.similitudeGroup` of `B`, which gives a homomorphism from the normalizer of the image
of `ρ` to the similitude group
(`TauCeti.Representation.IsInvariantForm.normalizerSimilitude`). Its composite with the
multiplier of the similitude group is the multiplier of the normalizing operators, a
homomorphism to the units of `k`
(`TauCeti.Representation.IsInvariantForm.normalizerMultiplier`). Its kernel consists of the
isometries of `B` normalizing the image, and it contains the operators `ρ g`.

When `ρ` is moreover faithful, the normalizer acts on `G` by automorphisms
(`Representation.normalizerHom`), and an automorphism of `G` is induced by a normalizing operator
exactly when it preserves the isomorphism class of `ρ`; the operator is then determined up to a
scalar. This file answers the question of which of these automorphisms are induced by an
*isometry* of `B`.

* Two isometries inducing the same automorphism differ by a sign: a normalizing isometry inducing
  the trivial automorphism is `1` or `-1`
  (`normalizerHom_eq_one_and_normalizerMultiplier_eq_one_iff` in the namespace
  `TauCeti.Representation.IsInvariantForm`).
* The inner automorphisms are induced by the isometries `ρ g`, and a commutator of two
  automorphisms induced by normalizing operators is induced by an isometry, the commutator of the
  operators, because the multiplier takes values in a commutative group. Hence a group `A` of
  automorphisms induced by normalizing operators that is contained in the join of its commutator
  subgroup with the group of the inner automorphisms of `G` consists of automorphisms induced by
  isometries (`TauCeti.Representation.IsInvariantForm.le_map_ker_normalizerMultiplier`). This
  applies when `A` contains the inner automorphisms and its quotient by them is a perfect group
  (`Group.IsPerfect.commutator_sup_ker_eq_top`).

The hypothesis on `A` cannot be dropped. The multiplier of an operator inducing a given
automorphism is determined up to the square of a scalar only, and its class modulo squares can be
nontrivial: for the quaternion group of order eight acting on `ℚ(i) ^ 2`, with its invariant
alternating form, and an element `g` of order four, the operator `1 + ρ g` normalizes the image
and has multiplier `2`, which is not a square in `ℚ(i)`, so the automorphism it induces is induced
by no isometry.

The isometries of `B` that normalize the image of `ρ` and induce an automorphism in a given group
`A` of automorphisms form the group `Representation.isometryNormalizer`, defined for a faithful
representation over a commutative semiring and an arbitrary bilinear form, with its homomorphism
`Representation.isometryNormalizerHom` to `A`. For a faithful absolutely irreducible
representation over a field with a nonzero invariant form, and a group `A` as above, this
homomorphism is onto, its kernel consists of `1` and `-1`, and so, in characteristic not two, the
group is a double cover of `A`. When `-1` is an operator `ρ z`, the isometries above the inner
automorphisms are exactly the operators `ρ g`.

In Conway's construction of the Monster this is how the group of shape `2^{1+24}.Co₁` is made to
act on the module `4096_x` of the extraspecial group `Q_x`: the automorphisms of `Q_x` above the
perfect group `Co₁` are induced by isometries of `4096_x`, each determined up to a sign.

## Main definitions

* `TauCeti.Representation.IsInvariantForm.normalizerSimilitude`: the homomorphism from the
  normalizer of the image of an absolutely irreducible representation with a nonzero invariant
  form to the similitude group of the form.
* `TauCeti.Representation.IsInvariantForm.normalizerMultiplier`: the multiplier, a homomorphism
  from that normalizer to the units of the field.
* `Representation.isometryNormalizer`: the group of the isometries of a bilinear form normalizing
  the image of a faithful representation above a group of automorphisms.
* `Representation.isometryNormalizerHom`: the homomorphism from that group to the group of
  automorphisms.

## Main results

In the namespace `TauCeti.Representation.IsInvariantForm`, for an absolutely irreducible
representation over a field with a nonzero invariant form (faithful from the fifth item on):

* `exists_mem_similitudeGroup_of_mem_normalizer`: an operator normalizing the image is a
  similitude of the form.
* `apply_normalizer_apply`: an operator normalizing the image multiplies the form by its
  multiplier.
* `normalizerMultiplier_eq_one_iff`: the kernel of the multiplier consists of the isometries.
* `normalizerMultiplier_asGroupHom`: the operators of the representation have multiplier one.
* `normalizerHom_eq_one_and_normalizerMultiplier_eq_one_iff`: the normalizing isometries inducing
  the trivial automorphism are `1` and `-1`.
* `le_map_ker_normalizerMultiplier`, `isometryNormalizerHom_surjective`: a group of automorphisms
  induced by normalizing operators and contained in the join of its commutator subgroup with the
  group of the inner automorphisms consists of automorphisms induced by isometries.
* `ker_isometryNormalizerHom`: the kernel of `Representation.isometryNormalizerHom` is the
  intersection of the group of isometries with `{1, -1}`.
* `natCard_isometryNormalizer`: in characteristic not two, and for a group of automorphisms as
  in the sixth item, the group of isometries has twice as many elements as the group of
  automorphisms.
* `isometryNormalizerHom_mem_range_conj_iff`: when `-1` is an operator of the representation, the
  isometries inducing inner automorphisms are the operators of the representation.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. **79**
  (1985), 513–540, for the operators on the module `4096_x` inducing the automorphisms of the
  extraspecial group `Q_x` above `Co₁`.
-/

public section

namespace TauCeti.Representation.IsInvariantForm

open LinearMap (BilinForm)

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {B : BilinForm k V}

/-- **An operator normalizing the image of an absolutely irreducible representation is a
similitude of a nonzero invariant form**: if `T` is an invertible endomorphism normalizing the
image of `ρ`, then `B (T x) (T y) = c * B x y` for a unit `c`, that is, `T` with `c` is an
element of the similitude group `LinearMap.similitudeGroup` of `B`. The representation need not
be faithful, so `T` need not be an equivalence of `ρ` with its twist by an automorphism of the
group, the case of
`TauCeti.Representation.IsInvariantForm.exists_ne_zero_forall_apply_equiv_eq_mul`. -/
theorem exists_mem_similitudeGroup_of_mem_normalizer (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0)
    (hρ : ρ.IsAbsolutelyIrreducible) {T : (V →ₗ[k] V)ˣ}
    (hT : T ∈ Subgroup.normalizer (Set.range ρ.asGroupHom)) :
    ∃ c : kˣ, (LinearMap.GeneralLinearGroup.generalLinearEquiv k V T, c) ∈
      B.similitudeGroup k := by
  -- The form `B (T x) (T y)` is invariant, so it is a multiple of `B`.
  obtain ⟨a, ha⟩ : ∃ a : k, B.compl₁₂ (T : V →ₗ[k] V) (T : V →ₗ[k] V) = a • B := by
    refine hB.exists_eq_smul_of_isAbsolutelyIrreducible hB0 hρ
      (isInvariantForm_iff.mpr fun g x y ↦ ?_)
    -- The operator `T ρ(g) T⁻¹` is some `ρ g'`, which preserves `B`.
    obtain ⟨g', hg'⟩ := (Subgroup.mem_set_normalizer_iff.mp hT (ρ.asGroupHom g)).mp ⟨g, rfl⟩
    have h : (T : V →ₗ[k] V) * ρ g = ρ g' * (T : V →ₗ[k] V) := by
      simpa only [Units.val_mul, Representation.asGroupHom_apply] using
        congrArg Units.val (eq_mul_inv_iff_mul_eq.mp hg').symm
    have hx (v : V) : (T : V →ₗ[k] V) (ρ g v) = ρ g' ((T : V →ₗ[k] V) v) := congr($h v)
    simp only [LinearMap.compl₁₂_apply, hx, hB.apply]
  -- The scalar is not zero, because `T` is onto and `B` is not zero.
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hT' (v : V) : (T : V →ₗ[k] V) (((T⁻¹ : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) v) = v :=
      congr($(T.mul_inv) v)
    refine hB0 (LinearMap.ext₂ fun x y ↦ ?_)
    simpa [hT'] using congr($ha (((T⁻¹ : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) x)
      (((T⁻¹ : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) y))
  exact ⟨Units.mk0 a ha0, LinearMap.mem_similitudeGroup_iff.mpr fun x y ↦ congr($ha x y)⟩

/-- **The similitude given by an operator normalizing the image of an absolutely irreducible
representation**, for a nonzero invariant bilinear form `B`: the homomorphism from the normalizer
of the image to the similitude group of `B` sending an operator `T` to the similitude with
underlying linear automorphism `T`
(`TauCeti.Representation.IsInvariantForm.coe_normalizerSimilitude`). A similitude of a nonzero
form is determined by its linear automorphism. -/
noncomputable def normalizerSimilitude (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0)
    (hρ : ρ.IsAbsolutelyIrreducible) :
    Subgroup.normalizer (Set.range ρ.asGroupHom) →* B.similitudeGroup k :=
  (MonoidHom.ofInjective (B.similitudeToLinearEquiv_injective k hB0)).symm.toMonoidHom.comp <|
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom.comp
      (Subgroup.subtype _)).codRestrict _ fun T ↦
        let ⟨_, hc⟩ := hB.exists_mem_similitudeGroup_of_mem_normalizer hB0 hρ T.property
        ⟨⟨_, hc⟩, B.similitudeToLinearEquiv_apply k _⟩

/-- **The multiplier of the operators normalizing an absolutely irreducible representation**, for
a nonzero invariant bilinear form `B`: the homomorphism sending an invertible endomorphism `T`
normalizing the image of the representation to the scalar `a` with `B (T x) (T y) = a * B x y`
(`TauCeti.Representation.IsInvariantForm.apply_normalizer_apply`), the multiplier
`LinearMap.similitudeMultiplier` of the similitude given by `T`. -/
noncomputable def normalizerMultiplier (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0)
    (hρ : ρ.IsAbsolutelyIrreducible) : Subgroup.normalizer (Set.range ρ.asGroupHom) →* kˣ :=
  (B.similitudeMultiplier k).comp (hB.normalizerSimilitude hB0 hρ)

variable (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)

/-- The similitude given by an operator `T` normalizing the image of an absolutely irreducible
representation is the pair of `T` and its multiplier. -/
@[simp]
theorem coe_normalizerSimilitude (T : Subgroup.normalizer (Set.range ρ.asGroupHom)) :
    (hB.normalizerSimilitude hB0 hρ T : (V ≃ₗ[k] V) × kˣ) =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V T,
        hB.normalizerMultiplier hB0 hρ T) :=
  Prod.ext ((B.similitudeToLinearEquiv_apply k _).symm.trans
    (MonoidHom.apply_ofInjective_symm (B.similitudeToLinearEquiv_injective k hB0) _))
    (B.similitudeMultiplier_apply k _).symm

/-- **An operator normalizing the image of an absolutely irreducible representation multiplies a
nonzero invariant form by its multiplier**: `B (T x) (T y) = μ(T) * B x y`. -/
theorem apply_normalizer_apply (T : Subgroup.normalizer (Set.range ρ.asGroupHom)) (x y : V) :
    B (((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) x) (((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) y) =
      (hB.normalizerMultiplier hB0 hρ T : k) * B x y := by
  have h := B.similitudeGroup_map_app k (hB.normalizerSimilitude hB0 hρ T) x y
  rwa [coe_normalizerSimilitude] at h

variable {hB hB0 hρ} in
/-- The multiplier of an operator `T` normalizing the image of an absolutely irreducible
representation is the unique scalar `a` with `B (T x) (T y) = a * B x y`. -/
theorem normalizerMultiplier_eq_iff {T : Subgroup.normalizer (Set.range ρ.asGroupHom)} {a : kˣ} :
    hB.normalizerMultiplier hB0 hρ T = a ↔ ∀ x y,
      B (((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) x) (((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) y) =
        a * B x y := by
  refine ⟨fun h x y ↦ h ▸ hB.apply_normalizer_apply hB0 hρ T x y, fun h ↦ ?_⟩
  -- The operator `T` with the scalar `a` is a similitude with the same linear automorphism.
  let g : B.similitudeGroup k := ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv k V T, a),
    LinearMap.mem_similitudeGroup_iff.mpr h⟩
  have hg : hB.normalizerSimilitude hB0 hρ T = g :=
    B.similitudeToLinearEquiv_injective k hB0 <| by
      rw [LinearMap.similitudeToLinearEquiv_apply, LinearMap.similitudeToLinearEquiv_apply,
        coe_normalizerSimilitude]
  simpa using congrArg (fun g : B.similitudeGroup k ↦ (g : (V ≃ₗ[k] V) × kˣ).2) hg

variable {hB hB0 hρ} in
/-- **The kernel of the multiplier consists of the isometries**: an operator normalizing the image
of an absolutely irreducible representation has multiplier one exactly when it preserves the
nonzero invariant form `B`. -/
theorem normalizerMultiplier_eq_one_iff {T : Subgroup.normalizer (Set.range ρ.asGroupHom)} :
    hB.normalizerMultiplier hB0 hρ T = 1 ↔
      BilinForm.IsIsometry B ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) := by
  simp only [normalizerMultiplier_eq_iff, Units.val_one, one_mul, BilinForm.isIsometry_iff]

/-- **The operators of the representation have multiplier one**: they preserve the invariant
form. -/
@[simp]
theorem normalizerMultiplier_asGroupHom (g : G) :
    hB.normalizerMultiplier hB0 hρ ⟨ρ.asGroupHom g, ρ.asGroupHom_mem_normalizer_range g⟩ = 1 :=
  normalizerMultiplier_eq_one_iff.mpr (hB.isIsometry g)

variable (hinj : Function.Injective ρ)

/-- **A normalizing isometry is determined up to a sign by the automorphism it induces**: for a
faithful absolutely irreducible representation with a nonzero invariant form, an invertible
endomorphism normalizing the image induces the trivial automorphism of the group and has
multiplier one exactly when it is `1` or `-1`. -/
theorem normalizerHom_eq_one_and_normalizerMultiplier_eq_one_iff
    (T : Subgroup.normalizer (Set.range ρ.asGroupHom)) :
    ρ.normalizerHom hinj T = 1 ∧ hB.normalizerMultiplier hB0 hρ T = 1 ↔
      (T : (V →ₗ[k] V)ˣ) = 1 ∨ (T : (V →ₗ[k] V)ˣ) = -1 := by
  have := hρ.finiteDimensional
  rw [Representation.normalizerHom_eq_one_iff hinj hρ.span_range_eq_top,
    normalizerMultiplier_eq_iff]
  constructor
  · rintro ⟨⟨c, hc⟩, hT⟩
    -- A scalar operator `c` multiplies the form by `c * c`.
    have hcc : c * c = 1 := (smul_left_inj (R := k) (M := BilinForm k V) hB0).mp <|
      LinearMap.ext₂ fun x y ↦ by simpa [← hc, mul_assoc] using hT x y
    refine (mul_self_eq_one_iff.mp hcc).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
      exact Units.ext (by simp [← hc, h])
  · rintro (h | h)
    · exact ⟨⟨1, by simp [h]⟩, by simp [h]⟩
    · exact ⟨⟨-1, by simp [h]⟩, by simp [h]⟩

/-- **Automorphisms induced by isometries.** Let `ρ` be a faithful absolutely irreducible
representation of `G` with a nonzero invariant form `B`, and let `A` be a group of automorphisms
of `G` induced by invertible endomorphisms normalizing the image of `ρ`. If `A` is contained in
the join of its commutator subgroup with the group of the inner automorphisms of `G`, then every
automorphism in `A` is induced by a normalizing isometry of `B`: the inner automorphisms are
induced by the operators `ρ g`, and the commutator of two normalizing operators has multiplier
one. -/
theorem le_map_ker_normalizerMultiplier {A : Subgroup (MulAut G)}
    (hA : A ≤ (ρ.normalizerHom hinj).range)
    (hA' : A ≤ ⁅A, A⁆ ⊔ (MulAut.conj : G →* MulAut G).range) :
    A ≤ (hB.normalizerMultiplier hB0 hρ).ker.map (ρ.normalizerHom hinj) := by
  refine hA'.trans (sup_le ?_ ?_)
  · calc ⁅A, A⁆ ≤ ⁅(ρ.normalizerHom hinj).range, (ρ.normalizerHom hinj).range⁆ :=
        Subgroup.commutator_mono hA hA
      _ = (commutator _).map (ρ.normalizerHom hinj) := by
        rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map]
      _ ≤ _ := Subgroup.map_mono (Group.Abelianization.commutator_le_ker _)
  · rintro _ ⟨g, rfl⟩
    exact ⟨⟨ρ.asGroupHom g, ρ.asGroupHom_mem_normalizer_range g⟩,
      hB.normalizerMultiplier_asGroupHom hB0 hρ g, Representation.normalizerHom_asGroupHom hinj g⟩

end TauCeti.Representation.IsInvariantForm

/-! ### The isometries normalizing the image above a group of automorphisms -/

namespace Representation

open LinearMap (BilinForm)
open TauCeti

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V) (hρ : Function.Injective ρ) (B : BilinForm k V)
  (A : Subgroup (MulAut G))

/-- **The isometries normalizing the image of a faithful representation above a group of
automorphisms**: for a faithful representation `ρ` of `G` on `V`, a bilinear form `B` on `V` and
a group `A` of automorphisms of `G`, the group of the invertible endomorphisms `T` of `V` that
preserve `B`, normalize the image of `ρ`, and induce on `G` an automorphism in `A`, that is, an
`α` in `A` with `ρ (α g) = T ρ(g) T⁻¹` (`Representation.mem_isometryNormalizer_iff`). -/
noncomputable def isometryNormalizer : Subgroup (V →ₗ[k] V)ˣ :=
  (A.comap (ρ.normalizerHom hρ)).map (Subgroup.subtype _) ⊓
    B.isometryGroup.comap (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom

variable {ρ hρ B A}

/-- An invertible endomorphism `T` lies in the group of the isometries normalizing the image of
`ρ` above `A` exactly when it preserves the form and intertwines `ρ` with its twist `ρ ∘ α` by
an automorphism `α` in `A`. -/
theorem mem_isometryNormalizer_iff {T : (V →ₗ[k] V)ˣ} :
    T ∈ ρ.isometryNormalizer hρ B A ↔ BilinForm.IsIsometry B (T : V →ₗ[k] V) ∧
      ∃ α ∈ A, ∀ g, ρ (α g) * (T : V →ₗ[k] V) = (T : V →ₗ[k] V) * ρ g := by
  have hiso : T ∈ B.isometryGroup.comap
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom ↔
        BilinForm.IsIsometry B (T : V →ₗ[k] V) := by
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, LinearMap.mem_isometryGroup_iff,
      LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv, BilinForm.isIsometry_iff]
  rw [isometryNormalizer, Subgroup.mem_inf, and_comm]
  refine and_congr hiso ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨_, hS, apply_normalizerHom_apply_mul hρ S⟩
  · rintro ⟨α, hα, h⟩
    have hT : ρ.normalizerHom hρ ⟨T, mem_normalizer_range_asGroupHom h⟩ = α :=
      (normalizerHom_eq_iff hρ _ α).mpr h
    exact ⟨⟨T, mem_normalizer_range_asGroupHom h⟩, Subgroup.mem_comap.mpr (hT.symm ▸ hα), rfl⟩

variable (ρ hρ B A) in
/-- The isometries normalizing the image of `ρ` above a group of automorphisms normalize the
image of `ρ`. -/
theorem isometryNormalizer_le_normalizer :
    ρ.isometryNormalizer hρ B A ≤ Subgroup.normalizer (Set.range ρ.asGroupHom) :=
  inf_le_left.trans (Subgroup.map_subtype_le _)

variable (ρ hρ B A) in
/-- **The automorphism induced by an isometry normalizing the image**: the homomorphism from the
group of the isometries normalizing the image of the faithful representation `ρ` above a group
`A` of automorphisms to `A`, sending `T` to the automorphism `α` with `ρ (α g) = T ρ(g) T⁻¹`
(`Representation.isometryNormalizerHom_eq_iff`). It is the restriction of
`Representation.normalizerHom`. -/
noncomputable def isometryNormalizerHom : ρ.isometryNormalizer hρ B A →* A :=
  ((ρ.normalizerHom hρ).comp
    (Subgroup.inclusion (ρ.isometryNormalizer_le_normalizer hρ B A))).codRestrict A fun T ↦ by
      obtain ⟨α, hα, h⟩ := (mem_isometryNormalizer_iff.mp T.property).2
      rwa [MonoidHom.comp_apply, (normalizerHom_eq_iff hρ _ α).mpr h]

/-- The automorphism induced by an isometry `T` normalizing the image is the automorphism induced
by `T` as an element of the normalizer of the image. -/
theorem coe_isometryNormalizerHom (T : ρ.isometryNormalizer hρ B A) :
    (ρ.isometryNormalizerHom hρ B A T : MulAut G) =
      ρ.normalizerHom hρ (Subgroup.inclusion (ρ.isometryNormalizer_le_normalizer hρ B A) T) :=
  (rfl)

/-- The automorphism induced by an isometry `T` normalizing the image is the unique automorphism
`α` such that `T` intertwines `ρ` with `ρ ∘ α`. -/
theorem isometryNormalizerHom_eq_iff {T : ρ.isometryNormalizer hρ B A} {α : A} :
    ρ.isometryNormalizerHom hρ B A T = α ↔
      ∀ g, ρ ((α : MulAut G) g) * ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) =
        ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) * ρ g := by
  rw [Subtype.ext_iff, coe_isometryNormalizerHom, normalizerHom_eq_iff]
  simp only [Subgroup.coe_inclusion]

/-- The automorphism `α` induced by an isometry `T` normalizing the image satisfies
`ρ (α g) T = T ρ(g)`. -/
@[simp]
theorem apply_isometryNormalizerHom_apply_mul (T : ρ.isometryNormalizer hρ B A) (g : G) :
    ρ ((ρ.isometryNormalizerHom hρ B A T : MulAut G) g) *
        ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) = ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) * ρ g :=
  isometryNormalizerHom_eq_iff.mp rfl g

/-- The operator `-1` is an isometry normalizing the image above every group of automorphisms. -/
theorem neg_one_mem_isometryNormalizer {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} {hρ : Function.Injective ρ} {B : BilinForm k V}
    {A : Subgroup (MulAut G)} : (-1 : (V →ₗ[k] V)ˣ) ∈ ρ.isometryNormalizer hρ B A :=
  mem_isometryNormalizer_iff.mpr
    ⟨BilinForm.isIsometry_iff.mpr fun x y ↦ by simp, 1, one_mem A, fun g ↦ by simp⟩

end Representation

namespace TauCeti.Representation.IsInvariantForm

open LinearMap (BilinForm)

section CommSemiring

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  {ρ : Representation k G V} {hρ : Function.Injective ρ} {B : BilinForm k V}
  {A : Subgroup (MulAut G)}

/-- **The operators of the representation are isometries normalizing the image**: for an
invariant form, the operator `ρ g` lies in the group of the isometries normalizing the image
above a group `A` of automorphisms as soon as conjugation by `g` lies in `A`. -/
theorem asGroupHom_mem_isometryNormalizer (hB : IsInvariantForm ρ B) {g : G}
    (hg : MulAut.conj g ∈ A) : ρ.asGroupHom g ∈ ρ.isometryNormalizer hρ B A :=
  Representation.mem_isometryNormalizer_iff.mpr
    ⟨hB.isIsometry g, _, hg, fun h ↦ by simp [Representation.asGroupHom_apply, ← map_mul]⟩

/-- The operator `ρ g` induces conjugation by `g`. -/
@[simp]
theorem isometryNormalizerHom_asGroupHom (hB : IsInvariantForm ρ B) {g : G}
    (hg : MulAut.conj g ∈ A) :
    ρ.isometryNormalizerHom hρ B A ⟨ρ.asGroupHom g, hB.asGroupHom_mem_isometryNormalizer hg⟩ =
      ⟨MulAut.conj g, hg⟩ :=
  Representation.isometryNormalizerHom_eq_iff.mpr
    fun h ↦ by simp [Representation.asGroupHom_apply, ← map_mul]

end CommSemiring

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {hinj : Function.Injective ρ} {B : BilinForm k V}
  {A : Subgroup (MulAut G)}
  (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)

include hB hB0 hρ

/-- **Every automorphism in a group generated by commutators and inner automorphisms is induced
by an isometry.** Let `ρ` be a faithful absolutely irreducible representation of `G` with a
nonzero invariant form `B`, and let `A` be a group of automorphisms of `G` induced by invertible
endomorphisms normalizing the image of `ρ`. If `A` is contained in the join of its commutator
subgroup with the group of the inner automorphisms of `G`, then the homomorphism to `A` from the
group of the isometries normalizing the image above `A` is onto. -/
theorem isometryNormalizerHom_surjective (hA : A ≤ (ρ.normalizerHom hinj).range)
    (hA' : A ≤ ⁅A, A⁆ ⊔ (MulAut.conj : G →* MulAut G).range) :
    Function.Surjective (ρ.isometryNormalizerHom hinj B A) := by
  rintro ⟨α, hα⟩
  obtain ⟨T, hT, rfl⟩ := hB.le_map_ker_normalizerMultiplier hB0 hρ hinj hA hA' hα
  have hmem : (T : (V →ₗ[k] V)ˣ) ∈ ρ.isometryNormalizer hinj B A :=
    Representation.mem_isometryNormalizer_iff.mpr ⟨normalizerMultiplier_eq_one_iff.mp hT, _, hα,
      Representation.apply_normalizerHom_apply_mul hinj T⟩
  exact ⟨⟨T, hmem⟩, rfl⟩

/-- **The isometries normalizing the image that induce the trivial automorphism are `1` and
`-1`**: the kernel of the homomorphism to a group `A` of automorphisms from the group of the
isometries normalizing the image of a faithful absolutely irreducible representation above `A`
is its intersection with `{1, -1}`. -/
theorem ker_isometryNormalizerHom :
    (ρ.isometryNormalizerHom hinj B A).ker =
      (Subgroup.zpowers (-1 : (V →ₗ[k] V)ˣ)).subgroupOf (ρ.isometryNormalizer hinj B A) := by
  ext T
  have hT : hB.normalizerMultiplier hB0 hρ
      (Subgroup.inclusion (ρ.isometryNormalizer_le_normalizer hinj B A) T) = 1 :=
    normalizerMultiplier_eq_one_iff.mpr (Representation.mem_isometryNormalizer_iff.mp T.property).1
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_zpowers_neg_one_iff,
    ← OneMemClass.coe_eq_one, Representation.coe_isometryNormalizerHom]
  exact (and_iff_left hT).symm.trans
    (hB.normalizerHom_eq_one_and_normalizerMultiplier_eq_one_iff hB0 hρ hinj _)

/-- **The group of the isometries normalizing the image is a double cover of the group of
automorphisms.** Let `ρ` be a faithful absolutely irreducible representation of `G` over a field
of characteristic not two with a nonzero invariant form `B`, and let `A` be a group of
automorphisms of `G` induced by invertible endomorphisms normalizing the image of `ρ` that is
contained in the join of its commutator subgroup with the group of the inner automorphisms of
`G`. Then the group of the isometries normalizing the image above `A` has twice as many elements
as `A`. -/
theorem natCard_isometryNormalizer [NeZero (2 : k)] (hA : A ≤ (ρ.normalizerHom hinj).range)
    (hA' : A ≤ ⁅A, A⁆ ⊔ (MulAut.conj : G →* MulAut G).range) :
    Nat.card (ρ.isometryNormalizer hinj B A) = 2 * Nat.card A := by
  -- The operators `1` and `-1` differ, because `V` is not zero and `2` is invertible.
  have hneg : (-1 : (V →ₗ[k] V)ˣ) ≠ 1 := fun h ↦ hB0 <| LinearMap.ext₂ fun x y ↦ by
    have hx : -x = x := by simpa using congr(($h : V →ₗ[k] V) x)
    have hx0 : x = 0 := by
      have h2 : (2 : k) • x = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, hx]
      exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
    simp [hx0]
  rw [← Subgroup.card_ker_mul_card_of_surjective
      (hB.isometryNormalizerHom_surjective hB0 hρ hA hA'),
    hB.ker_isometryNormalizerHom hB0 hρ,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe ((Subgroup.zpowers_le).mpr
      Representation.neg_one_mem_isometryNormalizer)).toEquiv,
    Subgroup.card_zpowers_neg_one_of_neg_one_ne_one hneg]

/-- **The isometries normalizing the image above the inner automorphisms are the operators of the
representation**, when `-1` is one of them: for a faithful absolutely irreducible representation
`ρ` with a nonzero invariant form and an element `z` with `ρ z = -1`, an isometry normalizing
the image induces an inner automorphism exactly when it is some `ρ g`. -/
theorem isometryNormalizerHom_mem_range_conj_iff {z : G} (hz : ρ z = -1)
    {T : ρ.isometryNormalizer hinj B A} :
    (ρ.isometryNormalizerHom hinj B A T : MulAut G) ∈ (MulAut.conj : G →* MulAut G).range ↔
      (T : (V →ₗ[k] V)ˣ) ∈ Set.range ρ.asGroupHom := by
  constructor
  · rintro ⟨g, hg⟩
    -- The operators `T` and `ρ g` induce the same automorphism, so they differ by a sign.
    have hgA : MulAut.conj g ∈ A := hg ▸ (ρ.isometryNormalizerHom hinj B A T).property
    have hker : T * ⟨ρ.asGroupHom g, hB.asGroupHom_mem_isometryNormalizer hgA⟩⁻¹ ∈
        (ρ.isometryNormalizerHom hinj B A).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hB.isometryNormalizerHom_asGroupHom hgA,
        mul_inv_eq_one]
      exact Subtype.ext hg.symm
    rw [hB.ker_isometryNormalizerHom hB0 hρ, Subgroup.mem_subgroupOf,
      Subgroup.mem_zpowers_neg_one_iff, Subgroup.coe_mul, InvMemClass.coe_inv] at hker
    rcases hker with h | h
    · exact ⟨g, (mul_inv_eq_one.mp h).symm⟩
    · have hz' : ρ.asGroupHom z = -1 := Units.ext hz
      exact ⟨z * g, by rw [map_mul, hz', mul_inv_eq_iff_eq_mul.mp h]⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, ((Representation.coe_isometryNormalizerHom T).trans
      ((Representation.normalizerHom_eq_iff hinj _ _).mpr fun h ↦ ?_)).symm⟩
    simp [← hg, Representation.asGroupHom_apply, ← map_mul]

end TauCeti.Representation.IsInvariantForm
