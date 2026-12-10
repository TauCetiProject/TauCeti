/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import Mathlib.GroupTheory.Congruence.Basic
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# The relative norm on ideal class groups

For a finite extension `S / R` of Dedekind domains, Mathlib's relative ideal norm
`Ideal.relNorm R : Ideal S →*₀ Ideal R` is multiplicative and sends principal ideals to
principal ideals (`Ideal.relNorm_singleton`), so it descends to a group homomorphism
`ClassGroup.relNorm : ClassGroup S →* ClassGroup R` on ideal class groups.

The descent is along `ClassGroup.mk0 : (Ideal S)⁰ →* ClassGroup S`, which is surjective. Since
`(Ideal S)⁰` is a monoid rather than a group, `MonoidHom.liftOfSurjective` does not apply; the
descent instead goes through the monoid congruence `Con.ker` and
`Con.quotientKerEquivOfSurjective`.

## Main definitions

* `Ideal.relNorm0 : (Ideal S)⁰ →* (Ideal R)⁰`: the relative ideal norm on nonzero ideals.
* `ClassGroup.relNorm R : ClassGroup S →* ClassGroup R`.

## Main results

* `ClassGroup.relNorm_mk0`: `relNorm R (mk0 I) = mk0 (relNorm0 R I)`, the defining computation on
  an integral representative.
* `ClassGroup.relNorm_mk`: on the class of an invertible fractional ideal `I`, the relative norm
  is the class of the relative norm `FractionalIdeal.relNorm R K I` of fractional ideals.
* `ClassGroup.relNorm_extendedHom`: **extend then norm is the `finrank`-th power**,
  `relNorm R (extendedHom R S c) = c ^ Module.finrank R S`, with
  `ClassGroup.relNorm_comp_extendedHom` the same statement as an identity of monoid homomorphisms.
  The extension direction is Mathlib's `ClassGroup.extendedHom`; the composite itself is the
  source's `ClassGroup.relNorm_comp_map`, respelt against it.

## Provenance

Ported from the AINTLIB `HasseWeil` project (Apache-2.0), revision `513e83879e2f`, file
`HasseWeil/Pic0/ClassGroupNorm.lean`, declarations `relNorm0`, `mk0CompRelNorm0`,
`mk0CompRelNorm0_apply`, `mk0CompRelNorm0_eq_of_mk0_eq`, `ClassGroup.relNorm`,
`ClassGroup.relNorm_mk0`, `ClassGroup.relNorm_mk0'`, `ClassGroup.relNorm_comp_map` and
`ClassGroup.relNorm_comp_map_eq`.

Deviations from the source. It descends by `Function.surjInv` on `ClassGroup.mk0_surjective`, with
`Function.surjInv_eq` rewrites discharging `map_one'` and `map_mul'`; the congruence route used
here needs no choice plumbing in the proofs. It assumes `IsDomain` and `IsIntegrallyClosed`
alongside `IsDedekindDomain` for both rings, which are implied. Its intermediate
`mk0CompRelNorm0` and that lemma's `_apply` are inlined, the well-definedness fact being stated
directly about `mk0 ∘ relNorm0`. Finally its `relNorm_mk0'`, a restatement of `relNorm_mk0` with
the membership proof spelled out inline, is not ported.

**The source's extension direction is not ported at all.** Its `map0`, `mk0CompMap0`,
`ClassGroup.map`, `ClassGroup.map_mk0`, `ClassGroup.map_one` and `ClassGroup.map_mul` are Mathlib's
`ClassGroup.extendedIdeal`, `ClassGroup.extendedHom` and `ClassGroup.extendedHom_mk0`
(`Mathlib/RingTheory/ClassGroup/ExtendedHom.lean`). Its `Ideal.relNorm_map_algebraMap` is likewise
not ported: it converts `Ideal.relNorm_algebraMap`'s exponent from
`Module.finrank (FractionRing R) (FractionRing S)` to `Module.finrank R S`, and Mathlib's
`Ideal.relNorm_algebraMap` already concludes in the latter form.

**The composite is ported, not original.** `relNorm_extendedHom` and `relNorm_comp_extendedHom` are
the source's `ClassGroup.relNorm_comp_map` and `ClassGroup.relNorm_comp_map_eq`, respelt so that the
extension direction is Mathlib's `ClassGroup.extendedHom` rather than the source's own
`ClassGroup.map`. What is new here is only that respelling and the shape of the proof: the source
reaches the ideal level inline, by `congrArg ClassGroup.mk0`, `Subtype.ext` and a `change`, landing
on its own `Ideal.relNorm_map_algebraMap`; this file names that step as
`Ideal.relNorm0_extendedIdeal` and lands on Mathlib's `Ideal.relNorm_algebraMap` directly, no
exponent conversion being needed. The composite is nonetheless new *relative to Mathlib*, since it
needs `ClassGroup.relNorm`, which Mathlib does not carry.
-/

public section

open scoped nonZeroDivisors

variable {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

variable (R) in
/-- The relative ideal norm restricted to nonzero ideals, using that it reflects `⊥`
(`Ideal.relNorm_eq_bot_iff`). -/
noncomputable def Ideal.relNorm0 : (Ideal S)⁰ →* (Ideal R)⁰ :=
  ((Ideal.relNorm R).toMonoidHom.domRestrict (Ideal S)⁰).codRestrict (Ideal R)⁰ fun I =>
    mem_nonZeroDivisors_iff_ne_zero.mpr <|
      Ideal.relNorm_eq_bot_iff.not.mpr <| mem_nonZeroDivisors_iff_ne_zero.mp I.property

@[simp]
theorem Ideal.coe_relNorm0 (I : (Ideal S)⁰) :
    (Ideal.relNorm0 R I : Ideal R) = Ideal.relNorm R (I : Ideal S) :=
  (rfl)

/-- **Norm of an extended ideal is the `finrank`-th power**, on nonzero ideals: the
`(Ideal R)⁰`-level form of Mathlib's `Ideal.relNorm_algebraMap`, against Mathlib's
`ClassGroup.extendedIdeal`. -/
@[simp]
theorem Ideal.relNorm0_extendedIdeal (I : (Ideal R)⁰) :
    Ideal.relNorm0 R (ClassGroup.extendedIdeal R S I) = I ^ Module.finrank R S :=
  Subtype.ext <| by simpa using Ideal.relNorm_algebraMap S (I : Ideal R)

namespace ClassGroup

/-- **Well-definedness of the class-group relative norm**: integral ideals with the same class have
relative norms with the same class.

By `ClassGroup.mk0_eq_mk0_iff` the hypothesis says `span {x} * I = span {y} * J` for nonzero
`x y : S`; applying `Ideal.relNorm` and using `Ideal.relNorm_singleton` turns this into the same
relation between the norms, with the elements `Algebra.intNorm R S x` and
`Algebra.intNorm R S y`, which are nonzero because `Ideal.relNorm` reflects `⊥`. -/
private theorem mk0_relNorm0_eq_of_mk0_eq {I J : (Ideal S)⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (Ideal.relNorm0 R I) = ClassGroup.mk0 (Ideal.relNorm0 R J) := by
  have hn {x : S} (hx : x ≠ 0) : Algebra.intNorm R S x ≠ 0 := by
    simpa only [Ideal.relNorm_singleton, Ideal.span_singleton_eq_bot] using
      Ideal.relNorm_eq_bot_iff (R := R).not.mpr (Ideal.span_singleton_eq_bot.not.mpr hx)
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
  refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨_, _, hn hx, hn hy, ?_⟩
  rw [Ideal.coe_relNorm0, Ideal.coe_relNorm0, ← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton,
    ← map_mul, ← map_mul, hxy]

variable (R) in
/-- The **relative norm on class groups**, induced by `Ideal.relNorm`.

Every class has an integral representative, since `ClassGroup.mk0` is surjective, and the class of
the norm does not depend on the representative; `ClassGroup.relNorm_mk0` is the resulting
computation. -/
noncomputable def relNorm : ClassGroup S →* ClassGroup R :=
  ((Con.ker (ClassGroup.mk0 (R := S))).lift ((ClassGroup.mk0 (R := R)).comp (Ideal.relNorm0 R))
      fun _ _ h => Con.ker_apply.mpr <| mk0_relNorm0_eq_of_mk0_eq <| Con.ker_apply.mp h).comp
    (Con.quotientKerEquivOfSurjective _ ClassGroup.mk0_surjective).symm.toMonoidHom

/-- The relative norm of the class represented by a nonzero ideal `I` is the class represented by
`I`'s relative norm. This is the computation rule for `ClassGroup.relNorm`. -/
@[simp]
theorem relNorm_mk0 (I : (Ideal S)⁰) :
    relNorm R (ClassGroup.mk0 I) = ClassGroup.mk0 (Ideal.relNorm0 R I) := by
  -- `Con.quotientKerEquivOfSurjective` acts on classes by `Con.kerLift`, so this is `kerLift_mk`
  have h : (Con.quotientKerEquivOfSurjective _ ClassGroup.mk0_surjective).symm
      (ClassGroup.mk0 (R := S) I) = (I : (Con.ker (ClassGroup.mk0 (R := S))).Quotient) :=
    (MulEquiv.symm_apply_eq _).mpr (Con.kerLift_mk (f := ClassGroup.mk0) I).symm
  rw [relNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, Con.lift_coe,
    MonoidHom.comp_apply]

/-- The relative norm of the class of an invertible fractional ideal `I` is the class of the
relative norm `FractionalIdeal.relNorm R K I` of fractional ideals. This is the computation rule
for `ClassGroup.relNorm` on a fractional representative, in any fraction fields `K` and `L` of `R`
and `S`. -/
theorem relNorm_mk {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    [Algebra S L] [IsFractionRing S L] (I : (FractionalIdeal S⁰ L)ˣ) :
    relNorm R (ClassGroup.mk L I) =
      ClassGroup.mk K (Units.map (FractionalIdeal.relNorm R K (B := S) (L := L) : _ →* _) I) := by
  -- The principal multiple `(I.den) I = I.num` of `I` is integral, and so is the principal
  -- multiple `(N(I.den)) N(I) = N(I.num)` of its relative norm.
  have hd : (I.val.den : S) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hn : I.val.num ∈ (Ideal S)⁰ := mem_nonZeroDivisors_of_ne_zero <| by
    rw [Ne, Submodule.zero_eq_bot, ← FractionalIdeal.coeIdeal_eq_zero (K := L),
      ← FractionalIdeal.den_mul_self_eq_num', mul_eq_zero, not_or,
      FractionalIdeal.spanSingleton_eq_zero_iff, IsFractionRing.to_map_eq_zero_iff]
    exact ⟨hd, I.ne_zero⟩
  have hNd : algebraMap R K (Algebra.intNorm R S I.val.den) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff, ← Ideal.span_singleton_eq_bot,
      ← Ideal.relNorm_singleton, Ideal.relNorm_eq_bot_iff, Ideal.span_singleton_eq_bot]
    exact hd
  have hL : toPrincipalIdeal S L (Units.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      I.val.den.prop)) * I = FractionalIdeal.mk0 L ⟨_, hn⟩ :=
    Units.ext <| by
      simp [coe_toPrincipalIdeal, FractionalIdeal.den_mul_self_eq_num']
  have hK : toPrincipalIdeal R K (Units.mk0 _ hNd) *
      Units.map (FractionalIdeal.relNorm R K (B := S) (L := L) : _ →* _) I =
        FractionalIdeal.mk0 K (Ideal.relNorm0 R ⟨_, hn⟩) :=
    Units.ext <| by
      simp only [Units.val_mul, coe_toPrincipalIdeal, Units.coe_map, FractionalIdeal.coe_mk0,
        Ideal.coe_relNorm0, MonoidHom.coe_ofClass, Units.val_mk0]
      rw [FractionalIdeal.relNorm_eq_div hd
          (FractionalIdeal.den_mul_self_eq_num' S⁰ L I), Ideal.relNorm_singleton,
        FractionalIdeal.coeIdeal_span_singleton, mul_div_cancel₀]
      rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
  have hmk : ClassGroup.mk L I = ClassGroup.mk L (FractionalIdeal.mk0 L ⟨_, hn⟩) := by
    rw [← hL, map_mul, ClassGroup.mk_toPrincipalIdeal, one_mul]
  rw [hmk, ClassGroup.mk_mk0, relNorm_mk0, ← ClassGroup.mk_mk0 K, ← hK, map_mul,
    ClassGroup.mk_toPrincipalIdeal, one_mul]

/-- **Extending a class and taking its relative norm raises it to the `finrank`-th power.**

The extension direction is Mathlib's `ClassGroup.extendedHom`; the arithmetic is Mathlib's
`Ideal.relNorm_algebraMap`, which needs no separability, Galois or perfect-field hypothesis, so
neither does this. The composite is the source's `ClassGroup.relNorm_comp_map`; see the
module's Provenance. -/
@[simp]
theorem relNorm_extendedHom (c : ClassGroup R) :
    relNorm R (ClassGroup.extendedHom R S c) = c ^ Module.finrank R S := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.extendedHom_mk0, relNorm_mk0, Ideal.relNorm0_extendedIdeal, map_pow]

/-- `ClassGroup.relNorm_extendedHom` as an identity of monoid homomorphisms: the composite
`relNorm ∘ extendedHom` is the `finrank`-th power map on `ClassGroup R`. -/
theorem relNorm_comp_extendedHom :
    (relNorm R).comp (ClassGroup.extendedHom R S) = powMonoidHom (Module.finrank R S) := by
  ext c
  rw [MonoidHom.comp_apply, powMonoidHom_apply, relNorm_extendedHom]

end ClassGroup
