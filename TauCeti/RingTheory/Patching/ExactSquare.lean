/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import TauCeti.RingTheory.Localization.Away.MayerVietoris

/-!
# Exact squares of commutative rings

A square of commutative rings

```
R  ⟶ R₁
↓     ↓
R₂ ⟶ L
```

is *exact* when the sequence of `R`-modules
`0 → R → R₁ × R₂ → L → 0`, whose first map is the diagonal `r ↦ (r, r)` and whose last map is
the difference `(a, b) ↦ a - b` of the images in `L`, is exact at all three places.
Exact squares replace a descent datum over `R₁ ⊗[R] R₁` by a single overlap ring `L`: they are
the algebraic setting of the patching theorems of Kedlaya–Liu for finite projective modules and
finite étale algebras, of Zariski gluing along two basic opens, and of Beauville–Laszlo gluing.
Neither `R → R₁` nor `R → R₂` is assumed to be flat.

## Main definitions

* `TauCeti.ExactSquare R R₁ R₂ L`: the square of `R`, `R₁`, `R₂`, `L` is exact.
* `TauCeti.patchingDiagonal R R₁ R₂ M`: the map `m ↦ (1 ⊗ m, 1 ⊗ m)` from an `R`-module `M`
  to its two scalar extensions.
* `TauCeti.patchingDifference R R₁ R₂ L M`: the difference of the two scalar extension maps
  `(R₁ ⊗[R] M) × (R₂ ⊗[R] M) → L ⊗[R] M`.

## Main results

* `TauCeti.exactSquare_self`, `TauCeti.ExactSquare.of_subsingleton_right`,
  `TauCeti.ExactSquare.symm`, `TauCeti.ExactSquare.congr`: identity, degenerate right-branch,
  symmetry, and transport constructors for exact squares.
* `TauCeti.exactSquare_of_isCoprime`: for coprime `f g : R`, the Zariski square
  `R → R[1/f]`, `R[1/g] → R[1/(fg)]` is exact. This is the sheaf condition of the structure
  sheaf for the cover of `Spec R` by `D(f)` and `D(g)`.
* `TauCeti.ExactSquare.comp_algebraMap_eq`, `TauCeti.ExactSquare.range_algebraMap_prod`,
  and `TauCeti.ExactSquare.existsUnique_of_exact`: commutativity, equalizer characterization,
  and fibre-product uniqueness.
* `TauCeti.ExactSquare.lift` and `TauCeti.ExactSquare.eq_lift`: the pullback universal
  property of an exact square.
* `TauCeti.ExactSquare.surjective_patchingDifference`: the patching sequence of any module is
  exact on the right.
* `TauCeti.ExactSquare.exact_patchingDiagonal_patchingDifference`: the patching sequence of any
  module is exact in the middle, again by right exactness of tensor products.
* `TauCeti.ExactSquare.injective_patchingDiagonal`: for a flat module `M` the diagonal is also
  injective, so tensoring an exact square with `M` gives the short exact sequence
  `0 → M → (R₁ ⊗[R] M) × (R₂ ⊗[R] M) → L ⊗[R] M → 0`.
* `TauCeti.ExactSquare.injective_patchingDiagonal_of_flat_overlap`: when the overlap `L` is flat
  over `R`, the diagonal is injective for every module `M`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 1.3.7 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), glueing pairs.
-/

public section

open TensorProduct

namespace TauCeti

section Definition

variable (R R₁ R₂ L : Type*) [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-- A square of commutative rings `R → R₁, R₂ → L` is *exact* when
`0 → R → R₁ × R₂ → L → 0` is exact, where the first map is `r ↦ (r, r)` and the last map is
`(a, b) ↦ a - b`. Exactness in the middle says that a pair lies in the image of `R` if and only
if its two images in `L` agree; in particular the square commutes. -/
structure ExactSquare : Prop where
  /-- The diagonal map `R → R₁ × R₂` is injective. -/
  injective : Function.Injective fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r)
  /-- A pair comes from `R` if and only if its two images in `L` agree. -/
  exact : Function.Exact (fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r))
    fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2
  /-- Every element of `L` is a difference of images of elements of `R₁` and `R₂`. -/
  surjective : Function.Surjective fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2

end Definition

variable {R R₁ R₂ L : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

/-- An exact square commutes. -/
theorem ExactSquare.algebraMap_eq (h : ExactSquare R R₁ R₂ L) (r : R) :
    algebraMap R₁ L (algebraMap R R₁ r) = algebraMap R₂ L (algebraMap R R₂ r) :=
  sub_eq_zero.mp <| h.exact.apply_apply_eq_zero r

/-- The two composite ring homomorphisms `R →+* L` in an exact square agree. -/
theorem ExactSquare.comp_algebraMap_eq (h : ExactSquare R R₁ R₂ L) :
    (algebraMap R₁ L).comp (algebraMap R R₁) = (algebraMap R₂ L).comp (algebraMap R R₂) :=
  RingHom.ext h.algebraMap_eq

/-- The range of `R → R₁ × R₂` in an exact square is the equalizer of `R₁ → L` and `R₂ → L`. -/
theorem ExactSquare.range_algebraMap_prod (h : ExactSquare R R₁ R₂ L) :
    Set.range (fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r)) =
      {x : R₁ × R₂ | algebraMap R₁ L x.1 = algebraMap R₂ L x.2} :=
  Set.ext fun x ↦ (h.exact x).symm.trans sub_eq_zero

/-- In an exact square, a pair `(a, b)` comes from `R` if and only if `a` and `b` have the same
image in `L`. -/
theorem ExactSquare.exists_algebraMap_eq_iff (h : ExactSquare R R₁ R₂ L) (a : R₁) (b : R₂) :
    (∃ r : R, algebraMap R R₁ r = a ∧ algebraMap R R₂ r = b) ↔
      algebraMap R₁ L a = algebraMap R₂ L b := by
  rw [← sub_eq_zero, h.exact (a, b)]
  simp [Prod.ext_iff]

/-- An exact square satisfies `TauCeti.patchedModuleEquiv`'s fibre-product hypothesis. -/
theorem ExactSquare.existsUnique_of_exact (h : ExactSquare R R₁ R₂ L) {a₁ : R₁} {a₂ : R₂}
    (ha : algebraMap R₁ L a₁ = algebraMap R₂ L a₂) :
    ∃! r : R, algebraMap R R₁ r = a₁ ∧ algebraMap R R₂ r = a₂ := by
  obtain ⟨r, hr⟩ := (h.exact (a₁, a₂)).mp (sub_eq_zero.mpr ha)
  exact ⟨r, Prod.ext_iff.mp hr, fun r' hr' ↦ h.injective ((Prod.ext hr'.1 hr'.2).trans hr.symm)⟩

section Lift
variable {T : Type*} [Semiring T]
private noncomputable def ExactSquare.prodRangeEquiv (h : ExactSquare R R₁ R₂ L) :
    R ≃+* ((algebraMap R R₁).prod (algebraMap R R₂)).range :=
  let ι := (algebraMap R R₁).prod (algebraMap R R₂)
  RingEquiv.ofBijective ι.rangeRestrict
    ⟨ι.injective_codRestrict.mpr h.injective, ι.rangeRestrict_surjective⟩
/-- Pullback universal property of an exact square: lift compatible `f₁ : T →+* R₁` and
`f₂ : T →+* R₂` along `R → R₁ × R₂`. -/
noncomputable def ExactSquare.lift (h : ExactSquare R R₁ R₂ L) (f₁ : T →+* R₁)
    (f₂ : T →+* R₂) (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) : T →+* R :=
  h.prodRangeEquiv.symm.toRingHom.comp ((f₁.prod f₂).codRestrict _ fun t ↦
    (h.exact (f₁ t, f₂ t)).mp (sub_eq_zero.mpr (RingHom.congr_fun hf t)))
private theorem ExactSquare.prod_lift (h : ExactSquare R R₁ R₂ L) (f₁ : T →+* R₁) (f₂ : T →+* R₂)
    (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) (t : T) :
    (algebraMap R R₁ (h.lift f₁ f₂ hf t), algebraMap R R₂ (h.lift f₁ f₂ hf t)) =
      (f₁ t, f₂ t) :=
  congrArg Subtype.val (h.prodRangeEquiv.apply_symm_apply ((f₁.prod f₂).codRestrict _ (fun t ↦
    (h.exact (f₁ t, f₂ t)).mp (sub_eq_zero.mpr (RingHom.congr_fun hf t))) t))
@[simp] theorem ExactSquare.algebraMap_lift_left (h : ExactSquare R R₁ R₂ L) (f₁ : T →+* R₁)
    (f₂ : T →+* R₂) (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) (t : T) :
    algebraMap R R₁ (h.lift f₁ f₂ hf t) = f₁ t := congrArg Prod.fst (h.prod_lift f₁ f₂ hf t)
@[simp] theorem ExactSquare.algebraMap_lift_right (h : ExactSquare R R₁ R₂ L) (f₁ : T →+* R₁)
    (f₂ : T →+* R₂) (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) (t : T) :
    algebraMap R R₂ (h.lift f₁ f₂ hf t) = f₂ t := congrArg Prod.snd (h.prod_lift f₁ f₂ hf t)
@[simp] theorem ExactSquare.comp_lift_left (h : ExactSquare R R₁ R₂ L) (f₁ : T →+* R₁)
    (f₂ : T →+* R₂) (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) :
    (algebraMap R R₁).comp (h.lift f₁ f₂ hf) = f₁ := RingHom.ext (h.algebraMap_lift_left f₁ f₂ hf)
@[simp] theorem ExactSquare.comp_lift_right (h : ExactSquare R R₁ R₂ L) (f₁ : T →+* R₁)
    (f₂ : T →+* R₂) (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) :
    (algebraMap R R₂).comp (h.lift f₁ f₂ hf) = f₂ := RingHom.ext (h.algebraMap_lift_right f₁ f₂ hf)
/-- Two ring homomorphisms into `R` agree if their compositions with `R → R₁` and `R → R₂` do. -/
theorem ExactSquare.ringHom_ext (h : ExactSquare R R₁ R₂ L) {g₁ g₂ : T →+* R}
    (h₁ : (algebraMap R R₁).comp g₁ = (algebraMap R R₁).comp g₂)
    (h₂ : (algebraMap R R₂).comp g₁ = (algebraMap R R₂).comp g₂) : g₁ = g₂ :=
  RingHom.ext fun t ↦ h.injective (Prod.ext (RingHom.congr_fun h₁ t) (RingHom.congr_fun h₂ t))
/-- Uniqueness of the universal lift `h.lift f₁ f₂ hf`. -/
theorem ExactSquare.eq_lift (h : ExactSquare R R₁ R₂ L) {f₁ : T →+* R₁} {f₂ : T →+* R₂}
    (hf : (algebraMap R₁ L).comp f₁ = (algebraMap R₂ L).comp f₂) {g : T →+* R}
    (hg₁ : (algebraMap R R₁).comp g = f₁) (hg₂ : (algebraMap R R₂).comp g = f₂) :
    g = h.lift f₁ f₂ hf :=
  h.ringHom_ext (hg₁.trans (h.comp_lift_left f₁ f₂ hf).symm)
    (hg₂.trans (h.comp_lift_right f₁ f₂ hf).symm)
end Lift

variable (R) in
/-- The identity square of a commutative ring is exact. -/
theorem exactSquare_self : ExactSquare R R R R where
  injective _ _ h := congr_arg Prod.fst h
  exact x := by
    obtain ⟨a, b⟩ := x
    simp [sub_eq_zero, Prod.ext_iff, eq_comm]
  surjective y := ⟨(y, 0), by simp⟩

/-- Swapping `R₁` and `R₂` in an exact square preserves exactness. -/
theorem ExactSquare.symm (h : ExactSquare R R₁ R₂ L) : ExactSquare R R₂ R₁ L where
  injective _ _ heq := h.injective (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
  exact x := by
    rw [sub_eq_zero, eq_comm, ← sub_eq_zero, h.exact (x.2, x.1)]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Prod.ext (congrArg Prod.snd hr) (congrArg Prod.fst hr)⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, Prod.ext (congrArg Prod.snd hr) (congrArg Prod.fst hr)⟩⟩
  surjective y := let ⟨⟨a, b⟩, hab⟩ := h.surjective (-y)
    ⟨(b, a), by dsimp only at hab ⊢; rw [← neg_sub, hab, neg_neg]⟩

/-- Transport an `ExactSquare` across `R`-algebra equivalences on `R₁`, `R₂` and a ring
equivalence on `L`. -/
theorem ExactSquare.congr {R₁' R₂' L' : Type*} [CommRing R₁'] [CommRing R₂'] [CommRing L']
    [Algebra R R₁'] [Algebra R R₂'] [Algebra R₁' L'] [Algebra R₂' L']
    (h : ExactSquare R R₁ R₂ L) (e₁ : R₁ ≃ₐ[R] R₁') (e₂ : R₂ ≃ₐ[R] R₂') (e₁₂ : L ≃+* L')
    (hcomp₁ : ∀ x : R₁, e₁₂ (algebraMap R₁ L x) = algebraMap R₁' L' (e₁ x))
    (hcomp₂ : ∀ x : R₂, e₁₂ (algebraMap R₂ L x) = algebraMap R₂' L' (e₂ x)) :
    ExactSquare R R₁' R₂' L' where
  injective _ _ heq := h.injective <| Prod.ext
    (e₁.injective (by simpa only [AlgEquiv.commutes] using congrArg Prod.fst heq))
    (e₂.injective (by simpa only [AlgEquiv.commutes] using congrArg Prod.snd heq))
  exact := (Function.Exact.iff_of_ladder_addEquiv (AddEquiv.refl R)
    (e₁.toAddEquiv.prodCongr e₂.toAddEquiv) e₁₂.toAddEquiv
    (f₁₂ := ((algebraMap R R₁).prod (algebraMap R R₂)).toAddMonoidHom)
    (f₂₃ := (algebraMap R₁ L).toAddMonoidHom.comp (AddMonoidHom.fst R₁ R₂) -
      (algebraMap R₂ L).toAddMonoidHom.comp (AddMonoidHom.snd R₁ R₂))
    (g₁₂ := ((algebraMap R R₁').prod (algebraMap R R₂')).toAddMonoidHom)
    (g₂₃ := (algebraMap R₁' L').toAddMonoidHom.comp (AddMonoidHom.fst R₁' R₂') -
      (algebraMap R₂' L').toAddMonoidHom.comp (AddMonoidHom.snd R₁' R₂'))
    (AddMonoidHom.ext fun r ↦ Prod.ext (e₁.commutes r).symm (e₂.commutes r).symm)
    (AddMonoidHom.ext fun ⟨_, _⟩ ↦ by
      simp [AddMonoidHom.sub_apply, AddEquiv.prodCongr, hcomp₁, hcomp₂])).mpr h.exact
  surjective y := by
    obtain ⟨⟨a, b⟩, hab⟩ := h.surjective (e₁₂.symm y)
    refine ⟨(e₁ a, e₂ b), ?_⟩
    dsimp only at hab ⊢
    rw [← hcomp₁, ← hcomp₂, ← map_sub, hab, e₁₂.apply_symm_apply]

/-- A degenerate square `R → R, R₂ → L` with subsingleton `R₂` and `L` is exact. -/
theorem ExactSquare.of_subsingleton_right {R R₂ L : Type*} [CommRing R] [CommRing R₂]
    [CommRing L] [Algebra R R₂] [Algebra R L] [Algebra R₂ L] [Subsingleton R₂] [Subsingleton L] :
    ExactSquare R R R₂ L where
  injective _ _ h := congrArg Prod.fst h
  exact := fun ⟨r, _⟩ ↦
    ⟨fun _ ↦ ⟨r, Prod.ext rfl (Subsingleton.elim _ _)⟩, fun _ ↦ Subsingleton.elim _ _⟩
  surjective _ := ⟨(0, 0), Subsingleton.elim _ _⟩

section Zariski

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

/-- For coprime `f` and `g`, the Zariski square `R → R[1/f], R[1/g] → R[1/(f * g)]` is exact.
This is the sheaf condition of the structure sheaf of `Spec R` for the cover by the basic opens
`D(f)` and `D(g)`. -/
theorem exactSquare_of_isCoprime {f g : R} (hfg : IsCoprime f g) [IsLocalization.Away f R₁]
    [IsLocalization.Away g R₂] [IsLocalization.Away (f * g) L] :
    ExactSquare R R₁ R₂ L where
  injective := IsLocalization.Away.mayerVietoris_injective hfg
  exact := IsLocalization.Away.mayerVietoris_exact hfg
    (fun b ↦ (IsScalarTower.algebraMap_apply R R₁ L b).symm)
    (fun b ↦ (IsScalarTower.algebraMap_apply R R₂ L b).symm)
  surjective := IsLocalization.Away.mayerVietoris_surjective hfg
    (fun b ↦ (IsScalarTower.algebraMap_apply R R₁ L b).symm)
    (fun b ↦ (IsScalarTower.algebraMap_apply R R₂ L b).symm)

end Zariski

section Modules

variable (R R₁ R₂ L M : Type*) [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R L] [Algebra R₁ L] [Algebra R₂ L]
  [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] [AddCommGroup M] [Module R M]

/-- The canonical map `m ↦ (1 ⊗ m, 1 ⊗ m)` from a module to its two scalar extensions. -/
def patchingDiagonal : M →ₗ[R] (R₁ ⊗[R] M) × (R₂ ⊗[R] M) :=
  (TensorProduct.mk R R₁ M 1).prod (TensorProduct.mk R R₂ M 1)

/-- The difference `(x₁, x₂) ↦ x₁ - x₂` of the two scalar extension maps to the overlap
`L ⊗[R] M`, with the first piece taken positively. -/
def patchingDifference : (R₁ ⊗[R] M) × (R₂ ⊗[R] M) →ₗ[R] L ⊗[R] M :=
  ((IsScalarTower.toAlgHom R R₁ L).toLinearMap.rTensor M).coprod
    (-(IsScalarTower.toAlgHom R R₂ L).toLinearMap.rTensor M)

variable {R R₁ R₂ L M}

@[simp]
theorem patchingDiagonal_apply (m : M) :
    patchingDiagonal R R₁ R₂ M m = (1 ⊗ₜ m, 1 ⊗ₜ m) :=
  (rfl)

theorem patchingDifference_apply (x : (R₁ ⊗[R] M) × (R₂ ⊗[R] M)) :
    patchingDifference R R₁ R₂ L M x =
      (IsScalarTower.toAlgHom R R₁ L).toLinearMap.rTensor M x.1 -
        (IsScalarTower.toAlgHom R R₂ L).toLinearMap.rTensor M x.2 :=
  (sub_eq_add_neg _ _).symm

@[simp]
theorem patchingDifference_tmul (a : R₁) (b : R₂) (m n : M) :
    patchingDifference R R₁ R₂ L M (a ⊗ₜ m, b ⊗ₜ n) =
      algebraMap R₁ L a ⊗ₜ m - algebraMap R₂ L b ⊗ₜ n :=
  patchingDifference_apply _

theorem patchingDifference_comp_patchingDiagonal :
    patchingDifference R R₁ R₂ L M ∘ₗ patchingDiagonal R R₁ R₂ M = 0 := by
  ext m
  simp

/-- The diagonal `R → R₁ × R₂` of a square, as a linear map. -/
private def squareDiagonal : R →ₗ[R] R₁ × R₂ :=
  (Algebra.linearMap R R₁).prod (Algebra.linearMap R R₂)

/-- The difference `R₁ × R₂ → L` of a square, as a linear map. -/
private def squareDifference : R₁ × R₂ →ₗ[R] L :=
  (IsScalarTower.toAlgHom R R₁ L).toLinearMap ∘ₗ LinearMap.fst R _ _ -
    (IsScalarTower.toAlgHom R R₂ L).toLinearMap ∘ₗ LinearMap.snd R _ _

/-- The patching maps of `M` are the maps of the square tensored with `M`. -/
private theorem patchingDiagonal_comp_lid :
    patchingDiagonal R R₁ R₂ M ∘ₗ (TensorProduct.lid R M).toLinearMap =
      (TensorProduct.prodLeft R R R₁ R₂ M).toLinearMap ∘ₗ
        (squareDiagonal (R₁ := R₁) (R₂ := R₂)).rTensor M := by
  refine TensorProduct.ext' fun r m ↦ ?_
  simp [squareDiagonal, Algebra.algebraMap_eq_smul_one, smul_tmul]

private theorem patchingDifference_comp_prodLeft :
    patchingDifference R R₁ R₂ L M ∘ₗ (TensorProduct.prodLeft R R R₁ R₂ M).toLinearMap =
      (LinearEquiv.refl R (L ⊗[R] M)).toLinearMap ∘ₗ
        (squareDifference (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)).rTensor M := by
  ext x m <;> simp [squareDifference, patchingDifference_apply]

variable (M) in
/-- The diagonal map of `M` is injective as soon as the diagonal `R → R₁ × R₂` of the square
stays injective after tensoring with `M`. -/
private theorem injective_patchingDiagonal_of_injective_rTensor
    (hM : Function.Injective ((squareDiagonal (R := R) (R₁ := R₁) (R₂ := R₂)).rTensor M)) :
    Function.Injective (patchingDiagonal R R₁ R₂ M) := by
  have := patchingDiagonal_comp_lid (R := R) (R₁ := R₁) (R₂ := R₂) (M := M)
  have hd : ⇑(patchingDiagonal R R₁ R₂ M) = TensorProduct.prodLeft R R R₁ R₂ M ∘
      squareDiagonal.rTensor M ∘ (TensorProduct.lid R M).symm := by
    ext1 x
    simpa using congr($this ((TensorProduct.lid R M).symm x))
  rw [hd]
  exact (TensorProduct.prodLeft R R R₁ R₂ M).injective.comp <|
    hM.comp (TensorProduct.lid R M).symm.injective

end Modules

namespace ExactSquare

variable {R R₁ R₂ L : Type*} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R L] [Algebra R₁ L] [Algebra R₂ L]
  [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] (h : ExactSquare R R₁ R₂ L)
  (M : Type*) [AddCommGroup M] [Module R M]
include h

/-- The patching sequence of every module is exact on the right: tensor products are right
exact. -/
theorem surjective_patchingDifference :
    Function.Surjective (patchingDifference R R₁ R₂ L M) := by
  have hs : Function.Surjective (squareDifference (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)) :=
    h.surjective
  have := patchingDifference_comp_prodLeft (R := R) (R₁ := R₁) (R₂ := R₂) (L := L) (M := M)
  have hc := (LinearMap.rTensor_surjective M hs)
  intro y
  obtain ⟨x, rfl⟩ := hc y
  exact ⟨TensorProduct.prodLeft R R R₁ R₂ M x, by simpa using congr($this x)⟩

omit [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] in
/-- Tensoring an exact square with a flat module gives an injective diagonal map. -/
theorem injective_patchingDiagonal [Module.Flat R M] :
    Function.Injective (patchingDiagonal R R₁ R₂ M) :=
  injective_patchingDiagonal_of_injective_rTensor M <|
    Module.Flat.rTensor_preserves_injective_linearMap _ h.injective

/-- When the overlap `L` of an exact square is flat over `R`, for instance for the Zariski square
`exactSquare_of_isCoprime`, the diagonal map of every module is injective. -/
theorem injective_patchingDiagonal_of_flat_overlap [Module.Flat R L] :
    Function.Injective (patchingDiagonal R R₁ R₂ M) :=
  injective_patchingDiagonal_of_injective_rTensor M <|
    (LinearMap.lTensor_inj_iff_rTensor_inj M squareDiagonal).mp <|
      LinearMap.lTensor_injective_of_exact_of_flat
        (squareDifference (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)) h.surjective
        (squareDiagonal (R := R) (R₁ := R₁) (R₂ := R₂)) h.injective h.exact M

/-- The patching sequence of every module is exact in the middle, by right exactness of tensor
products: a pair of elements of the two scalar extensions comes from `M` if and only if the two
pieces agree in the scalar extension to the overlap. Flatness of `M` or of the overlap is only
needed for injectivity on the left (`ExactSquare.injective_patchingDiagonal`,
`ExactSquare.injective_patchingDiagonal_of_flat_overlap`). -/
theorem exact_patchingDiagonal_patchingDifference :
    Function.Exact (patchingDiagonal R R₁ R₂ M) (patchingDifference R R₁ R₂ L M) := by
  have he : Function.Exact (squareDiagonal (R := R) (R₁ := R₁) (R₂ := R₂))
      (squareDifference (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)) := h.exact
  have hs : Function.Surjective (squareDifference (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)) :=
    h.surjective
  exact (Function.Exact.iff_of_ladder_linearEquiv patchingDiagonal_comp_lid
    patchingDifference_comp_prodLeft).mpr (rTensor_exact M he hs)

end ExactSquare

end TauCeti
