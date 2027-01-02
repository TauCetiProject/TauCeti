/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Kernel
public import TauCeti.RingTheory.Localization.Away.MayerVietoris
public import TauCeti.RingTheory.LocalRing.Pullback
public import TauCeti.RingTheory.Pullback
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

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

* `TauCeti.exactSquare_self`: the identity square of a ring is exact.
* `TauCeti.ExactSquare.symm`: the two sides of an exact square can be exchanged.
* `TauCeti.ExactSquare.lift`, `TauCeti.ExactSquare.ringHom_ext`: an exact square is cartesian. Its
  corner `R` is the ring `RingHom.pullback` (`TauCeti.ExactSquare.pullbackLift_bijective`,
  `TauCeti.ExactSquare.equivPullback`). Conversely, a cartesian square whose difference map is
  surjective is exact (`TauCeti.exactSquare_of_pullbackLift_bijective`,
  `TauCeti.exactSquare_pullback`).
* `TauCeti.ExactSquare.quotientMap_bijective`: in an exact square `R → R₁`, `R₂ → L`, the map
  `R → R₁` is an isomorphism modulo every `s ∈ R` that becomes invertible in `R₂`.
* `TauCeti.ExactSquare.powerSeries`: the square of power series rings of an exact square is exact.
* `TauCeti.exactSquare_of_isCoprime`: for coprime `f g : R`, the Zariski square
  `R → R[1/f]`, `R[1/g] → R[1/(fg)]` is exact. This is the sheaf condition of the structure
  sheaf for the cover of `Spec R` by `D(f)` and `D(g)`.
* `TauCeti.exactSquare_of_isLocalization`: for a submonoid `M` of `R` such that `R → R₁` is an
  isomorphism modulo every `s ∈ M` and bijective on `M`-torsion, the square `R → R₁`,
  `M⁻¹R → M⁻¹R₁` is exact. `TauCeti.injective_algebraMap_prod_iff_injOn_torsion'` is the criterion
  for exactness on the left, `TauCeti.exists_algebraMap_eq_of_surjOn_torsion'` is exactness in the
  middle, and `TauCeti.exists_algebraMap_add_algebraMap_eq` is a version of right exactness for
  ideals.
* `TauCeti.ExactSquare.surjective_patchingDifference`: the patching sequence of any module is
  exact on the right.
* `TauCeti.ExactSquare.exact_patchingDiagonal_patchingDifference`: the patching sequence of any
  module is exact in the middle, again by right exactness of tensor products.
* `TauCeti.exact_patchingDiagonal_patchingDifference_of_flat`: for a flat module this needs only
  exactness of `R → R₁ × R₂ → L`, without surjectivity onto `L`.
* `TauCeti.existsUnique_one_tmul_eq_and_one_tmul_eq`: elements of a flat module are patched over
  every fibre-product square of commutative rings.
* `TauCeti.ExactSquare.surjOn_torsion'`: when `R₂` is a localization away from `f`, the map
  `M → R₁ ⊗[R] M` is surjective on `f`-power torsion.
* `TauCeti.ExactSquare.injective_patchingDiagonal`: for a flat module `M` the diagonal is also
  injective, so tensoring an exact square with `M` gives the short exact sequence
  `0 → M → (R₁ ⊗[R] M) × (R₂ ⊗[R] M) → L ⊗[R] M → 0`.
* `TauCeti.ExactSquare.injective_patchingDiagonal_of_flat_overlap`: when the overlap `L` is flat
  over `R`, the diagonal is injective for every module `M`.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 1.3.7 ([arXiv:1301.0792](https://arxiv.org/abs/1301.0792)).
* [The Stacks Project, Tag 0BNI](https://stacks.math.columbia.edu/tag/0BNI), glueing pairs.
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

/-- In an exact square, a pair `(a, b)` comes from `R` if and only if `a` and `b` have the same
image in `L`. -/
theorem ExactSquare.exists_algebraMap_eq_iff (h : ExactSquare R R₁ R₂ L) (a : R₁) (b : R₂) :
    (∃ r : R, algebraMap R R₁ r = a ∧ algebraMap R R₂ r = b) ↔
      algebraMap R₁ L a = algebraMap R₂ L b := by
  rw [← sub_eq_zero, h.exact (a, b)]
  simp [Prod.ext_iff]

/-- The two sides of an exact square can be exchanged. -/
protected theorem ExactSquare.symm (h : ExactSquare R R₁ R₂ L) : ExactSquare R R₂ R₁ L where
  injective := Prod.swap_injective.comp h.injective
  exact x := by
    simp only [Set.mem_range, Prod.ext_iff, sub_eq_zero]
    rw [eq_comm, ← h.exists_algebraMap_eq_iff x.2 x.1]
    simp only [and_comm]
  surjective y := by
    obtain ⟨x, hx⟩ := h.surjective (-y)
    exact ⟨x.swap, by simpa using congr_arg Neg.neg hx⟩

variable (R) in
/-- The identity square of a commutative ring is exact. -/
theorem exactSquare_self : ExactSquare R R R R where
  injective _ _ h := congr_arg Prod.fst h
  exact x := by
    obtain ⟨a, b⟩ := x
    simp [sub_eq_zero, Prod.ext_iff, eq_comm]
  surjective y := ⟨(y, 0), by simp⟩

section Lift

/-- An exact square is cartesian: the map from `R` to the pullback of `R₁` and `R₂` over `L` is
bijective. -/
theorem ExactSquare.pullbackLift_bijective (h : ExactSquare R R₁ R₂ L) :
    Function.Bijective ((algebraMap R₁ L).pullbackLift (algebraMap R₂ L)
      (algebraMap R R₁) (algebraMap R R₂) (RingHom.ext h.algebraMap_eq)) := by
  refine ⟨fun _ _ hxy ↦ h.injective (by simpa using congr(($hxy : R₁ × R₂))), fun x ↦ ?_⟩
  obtain ⟨r, hr₁, hr₂⟩ := (h.exists_algebraMap_eq_iff _ _).2 (RingHom.mem_pullback.1 x.property)
  exact ⟨r, Subtype.ext (by simp [hr₁, hr₂])⟩

/-- A commutative square is exact if the map from `R` to the pullback of `R₁` and `R₂` over `L` is
bijective and every element of `L` is a difference of images of elements of `R₁` and `R₂`. The
converse is `ExactSquare.pullbackLift_bijective`. -/
theorem exactSquare_of_pullbackLift_bijective
    {hc : (algebraMap R₁ L).comp (algebraMap R R₁) = (algebraMap R₂ L).comp (algebraMap R R₂)}
    (hb : Function.Bijective ((algebraMap R₁ L).pullbackLift (algebraMap R₂ L) _ _ hc))
    (hs : Function.Surjective fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2) :
    ExactSquare R R₁ R₂ L where
  injective x y hxy := hb.1 (Subtype.ext (by simpa using hxy))
  exact x := by
    rw [sub_eq_zero]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hb.2 ⟨x, RingHom.mem_pullback.2 hx⟩
      exact ⟨r, by simpa using congr(($hr : R₁ × R₂))⟩
    · rintro ⟨r, rfl⟩
      simpa using congr($hc r)
  surjective := hs

/-- The pullback `R₁ ×_L R₂` of two ring homomorphisms, with its two projections, is the corner of
an exact square if every element of `L` is a difference of images of elements of `R₁` and `R₂`. -/
theorem exactSquare_pullback {R₁ R₂ L : Type*} [CommRing R₁] [CommRing R₂] [CommRing L]
    {f : R₁ →+* L} {g : R₂ →+* L} (hs : Function.Surjective fun x : R₁ × R₂ ↦ f x.1 - g x.2) :
    letI := (f.pullbackFst g).toAlgebra
    letI := (f.pullbackSnd g).toAlgebra
    letI := f.toAlgebra
    letI := g.toAlgebra
    ExactSquare (f.pullback g) R₁ R₂ L := by
  let _ := (f.pullbackFst g).toAlgebra
  let _ := (f.pullbackSnd g).toAlgebra
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  refine exactSquare_of_pullbackLift_bijective
    (hc := by simpa only [RingHom.algebraMap_toAlgebra] using f.pullback_comm_sq g) ?_
    (by simpa only [RingHom.algebraMap_toAlgebra] using hs)
  simpa only [RingHom.algebraMap_toAlgebra, RingHom.pullbackLift_pullbackFst_pullbackSnd,
    RingHom.coe_id] using Function.bijective_id

/-- The corner `R` of an exact square is the pullback of `R₁` and `R₂` over `L`. -/
noncomputable def ExactSquare.equivPullback (h : ExactSquare R R₁ R₂ L) :
    R ≃+* (algebraMap R₁ L).pullback (algebraMap R₂ L) :=
  .ofBijective _ h.pullbackLift_bijective

@[simp]
theorem ExactSquare.coe_equivPullback_apply (h : ExactSquare R R₁ R₂ L) (r : R) :
    (h.equivPullback r : R₁ × R₂) = (algebraMap R R₁ r, algebraMap R R₂ r) := by
  simp [equivPullback]

@[simp]
theorem ExactSquare.algebraMap_equivPullback_symm_left (h : ExactSquare R R₁ R₂ L)
    (x : (algebraMap R₁ L).pullback (algebraMap R₂ L)) :
    algebraMap R R₁ (h.equivPullback.symm x) = (x : R₁ × R₂).1 := by
  have := congr(Prod.fst $(h.coe_equivPullback_apply (h.equivPullback.symm x)))
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

@[simp]
theorem ExactSquare.algebraMap_equivPullback_symm_right (h : ExactSquare R R₁ R₂ L)
    (x : (algebraMap R₁ L).pullback (algebraMap R₂ L)) :
    algebraMap R R₂ (h.equivPullback.symm x) = (x : R₁ × R₂).2 := by
  have := congr(Prod.snd $(h.coe_equivPullback_apply (h.equivPullback.symm x)))
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm

variable {S : Type*} [NonAssocSemiring S]

/-- Homomorphisms to `R₁` and `R₂` which agree in `L` lift to the corner `R` of an exact square. -/
noncomputable def ExactSquare.lift (h : ExactSquare R R₁ R₂ L) (f : S →+* R₁) (g : S →+* R₂)
    (hfg : (algebraMap R₁ L).comp f = (algebraMap R₂ L).comp g) : S →+* R :=
  (h.equivPullback.symm : _ →+* R).comp ((algebraMap R₁ L).pullbackLift (algebraMap R₂ L) f g hfg)

@[simp]
theorem ExactSquare.algebraMap_lift_left (h : ExactSquare R R₁ R₂ L) {f : S →+* R₁} {g : S →+* R₂}
    (hfg : (algebraMap R₁ L).comp f = (algebraMap R₂ L).comp g) (x : S) :
    algebraMap R R₁ (h.lift f g hfg x) = f x := by
  simp [lift]

@[simp]
theorem ExactSquare.algebraMap_lift_right (h : ExactSquare R R₁ R₂ L) {f : S →+* R₁}
    {g : S →+* R₂} (hfg : (algebraMap R₁ L).comp f = (algebraMap R₂ L).comp g) (x : S) :
    algebraMap R R₂ (h.lift f g hfg x) = g x := by
  simp [lift]

/-- Homomorphisms to the corner `R` of an exact square are determined by their composites with the
maps to `R₁` and `R₂`. -/
theorem ExactSquare.ringHom_ext (h : ExactSquare R R₁ R₂ L) {f g : S →+* R}
    (h₁ : (algebraMap R R₁).comp f = (algebraMap R R₁).comp g)
    (h₂ : (algebraMap R R₂).comp f = (algebraMap R R₂).comp g) : f = g :=
  RingHom.ext fun x ↦ h.injective (Prod.ext congr($h₁ x) congr($h₂ x))

end Lift

section Quotient

/-- In an exact square `R → R₁`, `R₂ → L`, if `s ∈ R` becomes invertible in `R₂`, then every element
of `R₁` is congruent modulo the image of `s` to the image of an element of `R`. -/
theorem ExactSquare.exists_sub_algebraMap_mem_span (h : ExactSquare R R₁ R₂ L) {s : R}
    (hs : IsUnit (algebraMap R R₂ s)) (y : R₁) :
    ∃ x : R, y - algebraMap R R₁ x ∈ Ideal.span {algebraMap R R₁ s} := by
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  -- write `y / s = a - b` in `L`; then the pair `(y - s a, -s b)` is compatible
  obtain ⟨⟨a, b⟩, hab⟩ := h.surjective (algebraMap R₂ L t * algebraMap R₁ L y)
  obtain ⟨x, hx, -⟩ := (h.exists_algebraMap_eq_iff (y - algebraMap R R₁ s * a)
    (-(algebraMap R R₂ s * b))).mpr (by
      have htL := congr(algebraMap R₂ L $ht)
      simp only [map_sub, map_mul, map_neg, map_one, h.algebraMap_eq] at hab htL ⊢
      linear_combination -algebraMap R₂ L (algebraMap R R₂ s) * hab - algebraMap R₁ L y * htL)
  exact ⟨x, Ideal.mem_span_singleton'.mpr ⟨a, by rw [hx]; ring⟩⟩

/-- In an exact square `R → R₁`, `R₂ → L`, if `s ∈ R` becomes invertible in `R₂`, then an element of
`R` whose image in `R₁` is divisible by the image of `s` is divisible by `s`. -/
theorem ExactSquare.comap_span_singleton_algebraMap (h : ExactSquare R R₁ R₂ L) {s : R}
    (hs : IsUnit (algebraMap R R₂ s)) :
    (Ideal.span {algebraMap R R₁ s}).comap (algebraMap R R₁) = Ideal.span {s} := by
  refine le_antisymm (fun x hx ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton_self _))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hx)
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  -- the pair `(y, x / s)` is compatible
  obtain ⟨z, hz, hz'⟩ := (h.exists_algebraMap_eq_iff y (t * algebraMap R R₂ x)).mpr (by
    have htL := congr(algebraMap R₂ L $ht)
    have hyL := congr(algebraMap R₁ L $hy)
    simp only [map_mul, map_one, h.algebraMap_eq] at htL hyL ⊢
    linear_combination algebraMap R₂ L t * hyL - algebraMap R₁ L y * htL)
  refine Ideal.mem_span_singleton'.mpr ⟨z, h.injective (Prod.ext ?_ ?_)⟩
  · simp only [map_mul, hz, hy]
  · simp only [map_mul, hz']
    linear_combination algebraMap R R₂ x * ht

/-- In an exact square `R → R₁`, `R₂ → L`, if `s ∈ R` becomes invertible in `R₂`, then `R → R₁` is
an isomorphism modulo `s`. -/
theorem ExactSquare.quotientMap_bijective (h : ExactSquare R R₁ R₂ L) {s : R}
    (hs : IsUnit (algebraMap R R₂ s)) :
    Function.Bijective (Ideal.quotientMap ((Ideal.span {s}).map (algebraMap R R₁))
      (algebraMap R R₁) Ideal.le_comap_map) :=
  Ideal.quotientMap_bijective_iff.mpr (by
    simpa [Ideal.map_span] using
      ⟨h.exists_sub_algebraMap_mem_span hs, h.comap_span_singleton_algebraMap hs⟩)

end Quotient

section PowerSeries

open PowerSeries

/-- The square of power series rings of an exact square is exact. -/
theorem ExactSquare.powerSeries (h : ExactSquare R R₁ R₂ L) :
    ExactSquare R⟦X⟧ R₁⟦X⟧ R₂⟦X⟧ L⟦X⟧ where
  injective f g hfg := by
    simp only [Prod.mk.injEq, algebraMap_apply''] at hfg
    ext n
    obtain ⟨h₁, h₂⟩ := hfg
    refine h.injective (Prod.ext ?_ ?_)
    · simpa using congr(coeff n $h₁)
    · simpa using congr(coeff n $h₂)
  exact := fun ⟨f, g⟩ ↦ by
    simp only [algebraMap_apply'', sub_eq_zero, Set.mem_range, Prod.mk.injEq]
    refine ⟨fun hfg ↦ ?_, ?_⟩
    · choose r hr₁ hr₂ using fun n ↦ (h.exists_algebraMap_eq_iff (coeff n f) (coeff n g)).2
        (by simpa using congr(coeff n $hfg))
      exact ⟨.mk r, by ext; simp [hr₁], by ext; simp [hr₂]⟩
    · rintro ⟨r, rfl, rfl⟩
      ext n
      simp [h.algebraMap_eq]
  surjective y := by
    choose x hx using fun n ↦ h.surjective (coeff n y)
    exact ⟨(.mk fun n ↦ (x n).1, .mk fun n ↦ (x n).2), by
      ext n; simpa [algebraMap_apply''] using hx n⟩

end PowerSeries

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

section Submonoid

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]

omit [Algebra R₁ L] [Algebra R₂ L] [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] in
variable (R₁ R₂) in
/-- For the localization `R₂` of `R` at a submonoid `M`, the diagonal `R → R₁ × R₂` is injective
exactly when `R → R₁` is injective on the `M`-torsion of `R` (Stacks, Lemma 15.93.6, for the powers
of one element). -/
theorem injective_algebraMap_prod_iff_injOn_torsion' (M : Submonoid R) [IsLocalization M R₂] :
    Function.Injective (fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r)) ↔
      Set.InjOn (algebraMap R R₁) (Submodule.torsion' R R M) := by
  have hz := IsLocalization.map_eq_zero_iff M R₂
  refine ⟨fun hi x hx y hy hxy ↦ hi ?_, fun hi x y hxy ↦ ?_⟩
  · simp [hxy, (hz x).mpr hx, (hz y).mpr hy]
  · simp only [Prod.mk.injEq] at hxy
    rw [← sub_eq_zero]
    refine hi ((hz _).mp ?_) (zero_mem _) (by simp [hxy.1])
    simp [hxy.2]

/-- **Right exactness on ideals** for the localization of `R → R₁` at a submonoid `M` of `R`. Let
`I` and `I'` be ideals of `R` and `R₁` such that `I' ⊆ I + s I'` for every `s ∈ M`. Then every
element of the localization of `I'` is the sum of an element of `I'` and one of the localization
of `I`. For `I = R` and `I' = R₁` this is the surjectivity in `TauCeti.ExactSquare`. -/
theorem exists_algebraMap_add_algebraMap_eq (M : Submonoid R) [IsLocalization M R₂]
    [IsLocalization (Algebra.algebraMapSubmonoid R₁ M) L] {I : Ideal R} {I' : Ideal R₁}
    (h : ∀ s ∈ M, ∀ y ∈ I', ∃ x ∈ I, ∃ z ∈ I', algebraMap R R₁ x + algebraMap R R₁ s * z = y)
    {z : L} (hz : z ∈ I'.map (algebraMap R₁ L)) :
    ∃ a ∈ I', ∃ b ∈ I.map (algebraMap R R₂), algebraMap R₁ L a + algebraMap R₂ L b = z := by
  obtain ⟨⟨⟨y, hy⟩, ⟨_, s, hs, rfl⟩⟩, hzs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Algebra.algebraMapSubmonoid R₁ M) L).1 hz
  obtain ⟨x, hx, a, ha, rfl⟩ := h s hs y hy
  refine ⟨a, ha, IsLocalization.mk' R₂ x ⟨s, hs⟩,
    (IsLocalization.mem_map_algebraMap_iff M R₂).2 ⟨(⟨x, hx⟩, ⟨s, hs⟩), by simp⟩, ?_⟩
  have hb := congr(algebraMap R₂ L $(IsLocalization.mk'_spec R₂ x ⟨s, hs⟩))
  refine (IsLocalization.map_units L
    (⟨_, s, hs, rfl⟩ : Algebra.algebraMapSubmonoid R₁ M)).mul_left_inj.1 ?_
  simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply] at hb hzs ⊢
  linear_combination hb - hzs

/-- **Middle exactness** for the localization of `R → R₁` at a submonoid `M` of `R` (Stacks, Lemma
15.93.6, for the powers of one element). Suppose that `R ⧸ (s) → R₁ ⧸ (s)` is injective for all
`s ∈ M` and that every `M`-torsion element of `R₁` is the image of one of `R`. Then a pair of
elements of `R₁` and `M⁻¹R` with the same image in `M⁻¹R₁` comes from `R`. -/
theorem exists_algebraMap_eq_of_surjOn_torsion' (M : Submonoid R) [IsLocalization M R₂]
    [IsLocalization (Algebra.algebraMapSubmonoid R₁ M) L]
    (hi : ∀ s ∈ M, ∀ x, algebraMap R R₁ s ∣ algebraMap R R₁ x → s ∣ x)
    (ht : Set.SurjOn (algebraMap R R₁) (Submodule.torsion' R R M)
      (Submodule.torsion' R₁ R₁ (Algebra.algebraMapSubmonoid R₁ M)))
    {a : R₁} {b : R₂} (hab : algebraMap R₁ L a = algebraMap R₂ L b) :
    ∃ r : R, algebraMap R R₁ r = a ∧ algebraMap R R₂ r = b := by
  -- We correct the numerator of `b` by a torsion element to make it divisible by the denominator,
  -- and the quotient by a second torsion element.
  -- Write `b = x / s`; then `s a - x` is torsion in `R₁`.
  obtain ⟨⟨x, s, hs⟩, hx⟩ := IsLocalization.surj M b
  have hxL : algebraMap R₂ L b * algebraMap R L s = algebraMap R L x := by
    simpa [← IsScalarTower.algebraMap_apply] using congr(algebraMap R₂ L $hx)
  have hv : algebraMap R R₁ s * a - algebraMap R R₁ x ∈
      Submodule.torsion' R₁ R₁ (Algebra.algebraMapSubmonoid R₁ M) := by
    refine (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid R₁ M) L _).mp ?_
    simp only [map_sub, map_mul, hab, ← IsScalarTower.algebraMap_apply]
    linear_combination hxL
  -- Correct `x` by a torsion element `t` to make it divisible by `s`: `x + t = s c`.
  obtain ⟨t, ht₀, htv⟩ := ht hv
  obtain ⟨c, hc⟩ := hi s hs (x + t) ⟨a, by rw [map_add, htv]; ring⟩
  -- Then `a - c` is torsion in `R₁`; lift it to a torsion element `u` of `R`.
  have hc₁ := congr(algebraMap R R₁ $hc)
  simp only [map_add, map_mul, htv] at hc₁
  have hw : a - algebraMap R R₁ c ∈
      Submodule.torsion' R₁ R₁ (Algebra.algebraMapSubmonoid R₁ M) :=
    ⟨⟨_, s, hs, rfl⟩, by
      rw [Submonoid.smul_def, smul_eq_mul]
      linear_combination hc₁⟩
  obtain ⟨u, hu, huw⟩ := ht hw
  -- The numerators of `c + u` and `b` differ by the torsion element `t + s u`.
  have h0 : algebraMap R R₂ (t + s * u) = 0 :=
    (IsLocalization.map_eq_zero_iff M R₂ _).mpr (add_mem ht₀ (Submodule.smul_mem _ s hu))
  have hc₂ := congr(algebraMap R R₂ $hc)
  refine ⟨c + u, by rw [map_add, huw, add_sub_cancel], ?_⟩
  refine (IsLocalization.map_units R₂ ⟨s, hs⟩).mul_left_inj.mp ?_
  simp only [map_add, map_mul] at h0 hc₂ hx ⊢
  linear_combination h0 - hc₂ - hx

/-- **The localization square at a submonoid.** Let `M` be a submonoid of `R` such that
`R ⧸ (s) → R₁ ⧸ (s)` is bijective for all `s ∈ M` and such that `R → R₁` restricts to a bijection
between the `M`-torsion of `R` and that of `R₁`. Then `R` is the pullback of `R₁` and `M⁻¹R` over
`M⁻¹R₁`, and the square is exact. The condition on the torsion holds if the elements of `M` are
nonzerodivisors on `R` and on `R₁`, because there is no torsion then. -/
theorem exactSquare_of_isLocalization (M : Submonoid R) [IsLocalization M R₂]
    [IsLocalization (Algebra.algebraMapSubmonoid R₁ M) L]
    (hs : ∀ s ∈ M, ∀ y, ∃ x z, algebraMap R R₁ x + algebraMap R R₁ s * z = y)
    (hi : ∀ s ∈ M, ∀ x, algebraMap R R₁ s ∣ algebraMap R R₁ x → s ∣ x)
    (ht : Set.BijOn (algebraMap R R₁) (Submodule.torsion' R R M)
      (Submodule.torsion' R₁ R₁ (Algebra.algebraMapSubmonoid R₁ M))) :
    ExactSquare R R₁ R₂ L where
  injective := (injective_algebraMap_prod_iff_injOn_torsion' R₁ R₂ M).mpr ht.injOn
  exact := fun ⟨a, b⟩ ↦ by
    simp only [sub_eq_zero, Set.mem_range, Prod.mk.injEq]
    refine ⟨exists_algebraMap_eq_of_surjOn_torsion' M hi ht.surjOn, ?_⟩
    rintro ⟨r, rfl, rfl⟩
    simp [← IsScalarTower.algebraMap_apply]
  surjective z := by
    obtain ⟨a, -, b, -, h⟩ := exists_algebraMap_add_algebraMap_eq (R₂ := R₂) M (I := ⊤) (I' := ⊤)
      (by simpa using hs) (z := z) (by simp [Ideal.map_top])
    exact ⟨(a, -b), by simpa using h⟩

end Submonoid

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

/-- For a flat module the patching sequence is exact in the middle as soon as the square is: no
surjectivity onto the overlap is needed. For arbitrary modules over an exact square see
`TauCeti.ExactSquare.exact_patchingDiagonal_patchingDifference`. -/
theorem exact_patchingDiagonal_patchingDifference_of_flat [Module.Flat R M]
    (h : Function.Exact (fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r))
      fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2) :
    Function.Exact (patchingDiagonal R R₁ R₂ M) (patchingDifference R R₁ R₂ L M) := by
  have he : Function.Exact (squareDiagonal (R := R) (R₁ := R₁) (R₂ := R₂))
      (squareDifference (R := R) (R₁ := R₁) (R₂ := R₂) (L := L)) := h
  exact (Function.Exact.iff_of_ladder_linearEquiv patchingDiagonal_comp_lid
    patchingDifference_comp_prodLeft).mpr (Module.Flat.rTensor_exact M he)

/-- **Patching elements of a flat module.** Over a fibre-product square, in which every pair
`(a, b)` with the same image in `L` comes from exactly one element of `R`, a pair of elements of
the two scalar extensions of a flat module `M` with the same image in `L ⊗[R] M` comes from
exactly one element of `M`. -/
theorem existsUnique_one_tmul_eq_and_one_tmul_eq [Module.Flat R M]
    (h : ∀ (a : R₁) (b : R₂), algebraMap R₁ L a = algebraMap R₂ L b →
      ∃! r : R, algebraMap R R₁ r = a ∧ algebraMap R R₂ r = b)
    {x : R₁ ⊗[R] M} {y : R₂ ⊗[R] M}
    (hxy : (IsScalarTower.toAlgHom R R₁ L).toLinearMap.rTensor M x =
      (IsScalarTower.toAlgHom R R₂ L).toLinearMap.rTensor M y) :
    ∃! m : M, (1 : R₁) ⊗ₜ[R] m = x ∧ (1 : R₂) ⊗ₜ[R] m = y := by
  have hcomm (r : R) :
      algebraMap R₁ L (algebraMap R R₁ r) = algebraMap R₂ L (algebraMap R R₂ r) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hinj : Function.Injective fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r) :=
    fun r s hrs ↦ (h _ _ (hcomm s)).unique (Prod.ext_iff.mp hrs) ⟨rfl, rfl⟩
  have hex : Function.Exact (fun r : R ↦ (algebraMap R R₁ r, algebraMap R R₂ r))
      fun x : R₁ × R₂ ↦ algebraMap R₁ L x.1 - algebraMap R₂ L x.2 := fun ab ↦ by
    refine ⟨fun hab ↦ ?_, ?_⟩
    · obtain ⟨r, hr, -⟩ := h ab.1 ab.2 (sub_eq_zero.mp hab)
      exact ⟨r, Prod.ext hr.1 hr.2⟩
    · rintro ⟨r, rfl⟩
      exact sub_eq_zero.mpr (hcomm r)
  obtain ⟨m, hm⟩ := (exact_patchingDiagonal_patchingDifference_of_flat hex (x, y)).mp
    ((patchingDifference_apply _).trans (sub_eq_zero.mpr hxy))
  refine ⟨m, Prod.ext_iff.mp ((patchingDiagonal_apply m).symm.trans hm), fun m' hm' ↦ ?_⟩
  exact injective_patchingDiagonal_of_injective_rTensor M
    (Module.Flat.rTensor_preserves_injective_linearMap _ hinj)
    (((patchingDiagonal_apply m').trans (Prod.ext hm'.1 hm'.2)).trans hm.symm)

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

section Localization

variable {R R' R₂ L : Type*} [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R' L] [Algebra R₂ L]
  {f : R} [IsLocalization.Away f R₂] (M : Type*) [AddCommGroup M] [Module R M]

/-- Over an exact square `R → R'`, `R_f → L`, every `f`-power torsion element `t` of
`R' ⊗[R] M` is `1 ⊗ m` for an `f`-power torsion element `m` of `M` (Stacks, Tag 0BNW).
For a glueing pair the overlap `L` is a localization `R'_f`. -/
theorem ExactSquare.surjOn_torsion' (h : ExactSquare R R' R₂ L) :
    Set.SurjOn (TensorProduct.mk R R' M 1) (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  let : Algebra R L := ((algebraMap R' L).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R₂ L := IsScalarTower.of_algebraMap_eq h.algebraMap_eq
  rintro t ⟨⟨_, n, rfl⟩, ht⟩
  rw [Submonoid.smul_def] at ht
  have hu : IsUnit (algebraMap R L (f ^ n)) := by
    rw [IsScalarTower.algebraMap_apply R R₂ L, map_pow]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := R₂) f).pow n).map (algebraMap R₂ L)
  have h0 : patchingDifference R R' R₂ L M (t, 0) = 0 := by
    rw [patchingDifference_apply, map_zero, sub_zero, ← hu.smul_eq_zero, algebraMap_smul,
      ← LinearMap.map_smul, ht, map_zero]
  obtain ⟨m, hm⟩ := (h.exact_patchingDiagonal_patchingDifference M (t, 0)).mp h0
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hm
  refine ⟨m, ?_, hm.1⟩
  rw [← IsLocalizedModule.ker_eq_torsion' (Submonoid.powers f) (TensorProduct.mk R R₂ M 1)]
  exact hm.2

end Localization

end TauCeti
