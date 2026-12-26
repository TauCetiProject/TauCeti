/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.RingHom.VCover

import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.TensorProduct.CommonOverfield
import TauCeti.RingTheory.Ideal.MinimalPrime.Pi
import TauCeti.RingTheory.IntegralClosure.Quotient
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Point
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# v-descent of functions on perfect rings

Let `f : A →+* B` be a v-cover of rings. The elements `b` of `B` which are constant on the fibres of
`Spec B → Spec A`, in the sense that `g₁ b = g₂ b` for any two homomorphisms `g₁, g₂` from `B` to a
field which agree on `A`, form a subring `RingHom.fieldEqualizer f` of `B` containing the image of
`A`. If a prime `p` is zero in `A`, this subring is a `p`-radical extension of `A`
(`RingHom.IsVCover.isPRadical_toFieldEqualizer`). It is therefore equal to `A` if `A` is perfect and
`B` is reduced. So functions on perfect rings satisfy descent along v-covers: if `A → ∏ Bᵢ` is a
v-cover, for finitely many reduced rings `Bᵢ`, a family `xᵢ ∈ Bᵢ` comes from a unique element of `A`
as soon as its members agree at all field-valued points of the overlaps
(`RingHom.IsVCover.existsUnique_forall_apply_eq`). No flatness is assumed.

The proof tests an element `b` of the subring on valuation rings. Let `g` be a homomorphism from `B`
to a field `K` with valuation ring `V`, sending `A` into `V`. A lift of `A → V` along `f` gives a
second homomorphism from `B` to an overfield, with values in an extension `W` of `V`, which agrees
with `g` on `A` and hence at `b`. So `g b` lies in `V`, and `b` is integral over `A`. For the same
reason the specializations of `Spec` of the subring lift to `B`, which makes `A → fieldEqualizer f`
injective on field-valued points.

## Main declarations

* `RingHom.fieldEqualizer`, `RingHom.toFieldEqualizer`: the subring of elements which are constant
  on fibres, and the homomorphism from `A` to it.
* `RingHom.IsVCover.isPRadical_toFieldEqualizer`: for a v-cover with `p = 0`, this homomorphism is
  `p`-radical.
* `RingHom.IsVCover.existsUnique_forall_apply_eq`: descent of elements along a finite v-covering
  family of reduced rings over a perfect ring.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1, where it is shown that the structure presheaf is a v-sheaf on perfect
  schemes, with vanishing higher cohomology on affines. The argument here is a direct one for the
  sheaf property.
-/

public section

universe u w

open IsLocalRing

namespace RingHom

variable {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B}

/-- The elements `b` of `B` with `g₁ b = g₂ b` for any two homomorphisms `g₁, g₂` from `B` to a
field which agree on `A`: the functions on `Spec B` which are constant on the geometric fibres over
`Spec A`. The fields live in the universe of `A` and `B`. -/
def fieldEqualizer (f : A →+* B) : Subring B where
  carrier := {b | ∀ (K : Type u) [Field K] (g₁ g₂ : B →+* K), g₁.comp f = g₂.comp f → g₁ b = g₂ b}
  mul_mem' hx hy K _ g₁ g₂ h := by simp only [map_mul, hx K g₁ g₂ h, hy K g₁ g₂ h]
  add_mem' hx hy K _ g₁ g₂ h := by simp only [map_add, hx K g₁ g₂ h, hy K g₁ g₂ h]
  neg_mem' hx K _ g₁ g₂ h := by simp only [map_neg, hx K g₁ g₂ h]
  one_mem' K _ g₁ g₂ _ := by simp only [map_one]
  zero_mem' K _ g₁ g₂ _ := by simp only [map_zero]

theorem mem_fieldEqualizer_iff {b : B} :
    b ∈ fieldEqualizer f ↔
      ∀ (K : Type u) [Field K] (g₁ g₂ : B →+* K), g₁.comp f = g₂.comp f → g₁ b = g₂ b :=
  Iff.rfl

/-- The homomorphism from `A` to the subring `fieldEqualizer f` of `B` induced by `f`. -/
def toFieldEqualizer (f : A →+* B) : A →+* fieldEqualizer f :=
  f.codRestrict _ fun a _ _ _ _ h ↦ RingHom.congr_fun h a

@[simp]
theorem coe_toFieldEqualizer_apply (f : A →+* B) (a : A) : (f.toFieldEqualizer a : B) = f a :=
  (rfl)

namespace IsVCover

/-- Let `V` be a valuation ring of a field `K` and `g : B →+* K` a homomorphism sending `A` into
`V`. There are an extension `W` of `V` and a homomorphism `ψ : B →+* W` which agree with `g` on
`fieldEqualizer f`. In particular `g` sends `fieldEqualizer f` into `V`. -/
theorem exists_lift_forall_mem_fieldEqualizer (hf : f.IsVCover) {K : Type u} [Field K]
    (V : ValuationSubring K) (g : B →+* K) (hg : ∀ a, g (f a) ∈ V) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsLocalRing W) (e : V →+* W) (ψ : B →+* W),
      IsLocalHom e ∧ ∀ b ∈ fieldEqualizer f, ∃ h : g b ∈ V, ψ b = e ⟨g b, h⟩ := by
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ :=
    (isVCover_iff f).1 hf V ((g.comp f).codRestrict V hg)
  refine ⟨W, inferInstance, inferInstance, e, ψ, inferInstance, fun b hb ↦ ?_⟩
  -- Compare `B → K → Frac W` with `B → W → Frac W`
  obtain ⟨i, hi⟩ : ∃ i : K →+* FractionRing W, ∀ v : V, i v = algebraMap W _ (e v) :=
    have hinj : Function.Injective ((algebraMap W (FractionRing W)).comp e) :=
      (IsFractionRing.injective W (FractionRing W)).comp he
    ⟨IsFractionRing.lift hinj, IsFractionRing.lift_algebraMap hinj⟩
  have key : i (g b) = algebraMap W _ (ψ b) :=
    hb _ (i.comp g) ((algebraMap W _).comp ψ) <| RingHom.ext fun a ↦
      (hi ⟨_, hg a⟩).trans (congrArg _ (RingHom.congr_fun hψ a).symm)
  have hV : g b ∈ V := by
    refine (V.mem_or_inv_mem (g b)).elim _root_.id fun hinv ↦ ?_
    rcases eq_or_ne (g b) 0 with h0 | h0
    · exact h0 ▸ V.zero_mem
    -- `(g b)⁻¹ ∈ V` becomes a unit in `W`, with inverse `ψ b`
    have hmul : e ⟨(g b)⁻¹, hinv⟩ * ψ b = 1 := by
      apply IsFractionRing.injective W (FractionRing W)
      rw [map_mul, ← hi, ← key, ← map_mul, inv_mul_cancel₀ h0, map_one, map_one]
    obtain ⟨v, hv⟩ := (isUnit_of_map_unit e _ (.of_mul_eq_one _ hmul)).exists_right_inv
    rw [← inv_inv (g b), ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv)]
    exact v.property
  exact ⟨hV, IsFractionRing.injective W (FractionRing W) (key.symm.trans (hi ⟨_, hV⟩))⟩

/-- The elements of `B` which are constant on the fibres of a v-cover `A →+* B` are integral over
`A`. -/
theorem isIntegralElem_of_mem_fieldEqualizer (hf : f.IsVCover) {b : B} (hb : b ∈ fieldEqualizer f) :
    f.IsIntegralElem b := by
  algebraize [f]
  refine TauCeti.isIntegral_of_forall_isMinimalPrime (A := A) fun J hJ ↦ ?_
  have := hJ.isPrime
  refine (isIntegral_algebraMap_iff (B := FractionRing (B ⧸ J))).1 ?_
  refine _root_.ValuationSubring.isIntegral_iff_forall_algebraMap_mem.2 fun V hV ↦ ?_
  obtain ⟨_, _, _, _, _, _, h⟩ := hf.exists_lift_forall_mem_fieldEqualizer V
    ((algebraMap (B ⧸ J) _).comp (Ideal.Quotient.mk J)) hV
  exact (h b hb).1

/-- Every homomorphism from `fieldEqualizer f` to a field extends to `B`, after enlarging the
field. -/
theorem exists_comp_subtype_eq (hf : f.IsVCover) {K : Type u} [Field K]
    (g : fieldEqualizer f →+* K) :
    ∃ (L : Type u) (_ : Field L) (j : K →+* L) (h : B →+* L),
      h.comp (fieldEqualizer f).subtype = j.comp g := by
  let D := fieldEqualizer f
  -- `g` factors through the residue field at a prime `Q`, which contains a minimal prime of `D`,
  -- and the latter lifts to a prime `P` of `B`
  obtain ⟨⟨Q, _⟩, l, rfl⟩ := g.exists_comp_algebraMap_residueField_eq
  obtain ⟨P₀, hP₀, hPQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
  obtain ⟨P, _, rfl⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := D.subtype) Subtype.val_injective P₀ hP₀
  -- A valuation subring `V` of the residue field at `P` dominating the localization of `D` at `Q`
  let χ : Localization.AtPrime Q →+* P.ResidueField :=
    IsLocalization.lift (M := Q.primeCompl) (g := (algebraMap B P.ResidueField).comp D.subtype)
      fun d ↦ isUnit_iff_ne_zero.2 fun h ↦
        d.property (hPQ (Ideal.algebraMap_residueField_eq_zero (I := P).1 h))
  have hχ (d : D) : χ (algebraMap D _ d) = algebraMap B P.ResidueField d :=
    IsLocalization.lift_eq _ d
  obtain ⟨V, hV, _⟩ := IsLocalRing.exists_factor_valuationRing χ
  let c : Localization.AtPrime Q →+* V := χ.codRestrict V hV
  have : IsLocalHom c := ‹_›
  obtain ⟨W, _, _, e, ψ, _, h⟩ := hf.exists_lift_forall_mem_fieldEqualizer V (algebraMap B _)
    fun a ↦ hχ (f.toFieldEqualizer a) ▸ hV _
  -- The lift `ψ : B → W` agrees on `D` with `D → V → W`
  have hψ (d : D) : ψ d = e (c (algebraMap D _ d)) :=
    (h d d.property).2.trans (congrArg e (Subtype.ext (hχ d).symm))
  -- Embed `K` and the residue field of `W` into a common extension of the residue field at `Q`
  obtain ⟨L, _, j₁, j₂, hj⟩ :=
    RingHom.exists_comp_eq_comp l (IsLocalRing.ResidueField.map (e.comp c))
  refine ⟨L, inferInstance, j₁, j₂.comp ((IsLocalRing.residue W).comp ψ), RingHom.ext fun d ↦ ?_⟩
  refine .trans ?_ (RingHom.congr_fun hj (algebraMap D Q.ResidueField d)).symm
  exact congrArg (fun w ↦ j₂ (IsLocalRing.residue W w)) (hψ d)

/-- **The functions constant on the fibres of a v-cover.** Let `f : A →+* B` be a v-cover and `p` a
prime with `p = 0` in `A`. Then `fieldEqualizer f` is a `p`-radical extension of `A`: every element
of `B` which is constant on the fibres has a `p ^ n`-th power in the image of `A`, and the kernel of
`f` consists of nilpotent elements. -/
theorem isPRadical_toFieldEqualizer (hf : f.IsVCover) (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) :
    IsPRadical f.toFieldEqualizer p := by
  refine .of_surjective_comap_of_injective_comp _ p hA (fun b ↦ ?_) ?_ fun K _ g₁ g₂ h ↦ ?_
  · exact (RingHom.IsIntegralElem.map_iff (g := (fieldEqualizer f).subtype)
      Subtype.val_injective).1 (hf.isIntegralElem_of_mem_fieldEqualizer b.property)
  · exact .of_comp (g := PrimeSpectrum.comap (fieldEqualizer f).subtype) hf.comap_surjective
  · obtain ⟨L₁, _, j₁, h₁, H₁⟩ := hf.exists_comp_subtype_eq g₁
    obtain ⟨L₂, _, j₂, h₂, H₂⟩ := hf.exists_comp_subtype_eq g₂
    obtain ⟨L, _, k₁, k₂, hk⟩ := RingHom.exists_comp_eq_comp j₁ j₂
    refine RingHom.ext fun d ↦ (k₁.comp j₁).injective ?_
    calc k₁ (j₁ (g₁ d)) = k₁ (h₁ d) := congrArg k₁ (RingHom.congr_fun H₁ d).symm
      _ = k₂ (h₂ d) := d.property L (k₁.comp h₁) (k₂.comp h₂) <| RingHom.ext fun a ↦ by
        have h₁a : h₁ (f a) = j₁ (g₁ (f.toFieldEqualizer a)) :=
          RingHom.congr_fun H₁ (f.toFieldEqualizer a)
        have h₂a : h₂ (f a) = j₂ (g₂ (f.toFieldEqualizer a)) :=
          RingHom.congr_fun H₂ (f.toFieldEqualizer a)
        have ha : g₁ (f.toFieldEqualizer a) = g₂ (f.toFieldEqualizer a) := RingHom.congr_fun h a
        simpa [h₁a, h₂a, ha] using RingHom.congr_fun hk (g₂ (f.toFieldEqualizer a))
      _ = k₂ (j₂ (g₂ d)) := congrArg k₂ (RingHom.congr_fun H₂ d)
      _ = k₁ (j₁ (g₂ d)) := (RingHom.congr_fun hk (g₂ d)).symm

/-- **v-descent of functions on perfect rings.** Let `A` be a perfect ring in which `p = 0` and
`f i : A →+* B i` finitely many homomorphisms to reduced rings with `A →+* ∏ i, B i` a v-cover. A
family `x i ∈ B i` comes from a unique element of `A` if `g₁ (x i) = g₂ (x j)` for all homomorphisms
`g₁ : B i →+* K` and `g₂ : B j →+* K` to a field which agree on `A`. -/
theorem existsUnique_forall_apply_eq {A : Type max u w} [CommRing A] {ι : Type w} [_root_.Finite ι]
    {B : ι → Type max u w} [∀ i, CommRing (B i)] [∀ i, IsReduced (B i)] {f : ∀ i, A →+* B i}
    (hf : (RingHom.pi f).IsVCover) (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) [PerfectRing A p]
    {x : ∀ i, B i} (hx : ∀ (i j : ι) (K : Type max u w) [Field K] (g₁ : B i →+* K) (g₂ : B j →+* K),
      g₁.comp (f i) = g₂.comp (f j) → g₁ (x i) = g₂ (x j)) :
    ∃! a, ∀ i, f i a = x i := by
  have := hf.isPRadical_toFieldEqualizer p hA
  have hmem : x ∈ fieldEqualizer (RingHom.pi f) := by
    intro K _ g₁ g₂ h
    obtain ⟨i, g₁, rfl⟩ := g₁.exists_comp_evalRingHom_eq
    obtain ⟨j, g₂, rfl⟩ := g₂.exists_comp_evalRingHom_eq
    exact hx i j K g₁ g₂ h
  have : IsReduced (fieldEqualizer (RingHom.pi f)) :=
    isReduced_of_injective (fieldEqualizer (RingHom.pi f)).subtype Subtype.val_injective
  have hbij := IsPRadical.bijective_of_perfectRing (RingHom.pi f).toFieldEqualizer p hA
  simpa only [Subtype.ext_iff, coe_toFieldEqualizer_apply, funext_iff, RingHom.pi_apply] using
    hbij.existsUnique ⟨x, hmem⟩

end IsVCover

end RingHom
