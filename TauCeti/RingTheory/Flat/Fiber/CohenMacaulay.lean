/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.SurjectiveOnStalks
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.LocalRing

import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Flat.Fiber.FinitePresentation
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.QuasiFinite.Fiber
import TauCeti.RingTheory.SurjectiveOnStalks

/-!
# Slicing a flat finitely presented algebra at a Cohen–Macaulay point of its fibre

Let `B` be a flat finitely presented `A`-algebra and `q` a prime of `B` over the prime `p` of `A`,
at which the local ring `F = B_q ⧸ p B_q` of the fibre is Cohen–Macaulay of dimension `d`.
Geometrically, `x = q` is a point of `X = Spec B` at which the flat, locally finitely presented
morphism `X → S = Spec A` is Cohen–Macaulay. This file cuts `X` down, near `x`, by `d` equations
to a flat finitely presented `S`-scheme whose fibre has dimension zero at `x`. When `x` is
moreover a closed point of its fibre, the result is quasi-finite over `S` at `x`: this is Stacks,
Lemma 37.23.5 (0570), on affine pieces. It is the step by which an fppf covering is refined by one
with locally quasi-finite members (Stacks, Lemmas 37.23.6 (0571) and 37.23.7 (0572)).

The equations come one at a time. As `F` is Cohen–Macaulay of positive dimension, its maximal
ideal contains a nonzerodivisor (`IsLocalRing.exists_isSMulRegular_of_depth_ne_zero`), the image
of some `b ∈ q`. By the slicing lemma (Stacks, Lemma 37.23.1 (056Y),
`Ideal.exists_notMem_isSMulRegular_and_flat_quotient`), `B' = B_g ⧸ (b)` is flat over `A` for some
`g ∉ q`, and its fibre local ring at the image of `q` is `F ⧸ (b)`
(`Ideal.exists_algHom_ringEquiv_quotient_span_singleton`), Cohen–Macaulay of dimension `d - 1`
(Stacks, Lemma 10.104.2 (02JN), `Module.isCohenMacaulay_quotSMulTop_iff`). After `d` steps the
fibre local ring has dimension zero
(`Ideal.exists_algHom_ringKrullDim_localization_atPrime_quotient_map_eq_zero`). Each map
`B → B_g ⧸ (b)` is surjective on stalks, so a prime of the final algebra over `p` that is
comparable with the image of `q` is the image of a prime of `B` comparable with `q`
(`RingHom.SurjectiveOnStalks.eq_of_le_of_comap_eq`). So the image of a closed point of the fibre
is closed in the new fibre, and generic there because the fibre local ring has dimension zero.
That makes it isolated in its fibre, hence a quasi-finite point
(`Ideal.exists_algHom_quasiFiniteAt`, through `Algebra.QuasiFiniteAt.of_forall_eq_of_under_eq`).

The results record the algebra map `B → C` and the prime of `C` over `q`, rather than the
presentation of `C` as a quotient of a localization of `B`: these are what the refinement of fppf
coverings uses, an `S`-morphism `Spec C → X` with `x` in its image. That `C` is cut out by a
regular sequence near `x`, the regular-immersion clause of Stacks 0570, is not stated.

## Main results

* `Ideal.exists_algHom_ringEquiv_quotient_span_singleton`: one slice, by a nonzerodivisor of
  the maximal ideal of the fibre local ring.
* `Ideal.exists_algHom_ringKrullDim_localization_atPrime_quotient_map_eq_zero`: slicing a
  Cohen–Macaulay fibre local ring down to dimension zero.
* `Ideal.exists_algHom_quasiFiniteAt`: at a closed point of the fibre, the slice is quasi-finite
  (Stacks 0570, on affine pieces).

## References

* [Stacks Project, Lemma 37.23.1](https://stacks.math.columbia.edu/tag/056Y)
* [Stacks Project, Lemma 37.23.5](https://stacks.math.columbia.edu/tag/0570)
* [Stacks Project, Lemma 10.104.2](https://stacks.math.columbia.edu/tag/02JN)
* A. Grothendieck, *Éléments de géométrie algébrique IV*, quatrième partie, Proposition 17.16.1.
-/

public section

universe u v

open IsLocalRing
open scoped Pointwise

namespace Ideal

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The map `B_g ⧸ (b) → B_q ⧸ (b / s)` for `g ∉ q`. -/
private noncomputable def sliceMap (q : Ideal B) [q.IsPrime] {g : B} (hg : g ∉ q) (b : B)
    (s : q.primeCompl) :
    Localization.Away g ⧸ span {algebraMap B (Localization.Away g) b} →+*
      Localization.AtPrime q ⧸ span {IsLocalization.mk' (Localization.AtPrime q) b s} :=
  Quotient.lift _ ((Quotient.mk _).comp (IsLocalization.Away.lift g
    ((IsLocalization.AtPrime.isUnit_to_map_iff _ q g).mpr hg))) fun y hy ↦ by
      obtain ⟨c, rfl⟩ := mem_span_singleton'.mp hy
      simp only [RingHom.comp_apply, map_mul, IsLocalization.Away.lift_eq]
      exact mul_eq_zero_of_right _ (Quotient.eq_zero_iff_mem.mpr (mem_span_singleton'.mpr
        ⟨algebraMap B _ s, by rw [mul_comm, IsLocalization.mk'_spec]⟩))

private theorem sliceMap_algebraMap (q : Ideal B) [q.IsPrime] {g : B} (hg : g ∉ q) (b : B)
    (s : q.primeCompl) (y : B) :
    sliceMap q hg b s (Quotient.mk _ (algebraMap B _ y)) = Quotient.mk _ (algebraMap B _ y) := by
  rw [sliceMap, Quotient.lift_mk, RingHom.comp_apply, IsLocalization.Away.lift_eq]

/-- An element of `B_g ⧸ (b)` killed in `B_q ⧸ (b / s)` is killed by an element outside `q`. -/
private theorem exists_notMem_mul_eq_zero_of_sliceMap_eq_zero (q : Ideal B) [q.IsPrime] {g : B}
    (hg : g ∉ q) (b : B) (s : q.primeCompl) (y : Localization.Away g ⧸
      span {algebraMap B (Localization.Away g) b}) (hy : sliceMap q hg b s y = 0) :
    ∃ c ∉ q, Quotient.mk _ (algebraMap B _ c) * y = 0 := by
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨n, a, hwa⟩ := IsLocalization.Away.surj g w
  have ha : algebraMap B (Localization.AtPrime q) a ∈
      span {IsLocalization.mk' (Localization.AtPrime q) b s} := by
    rw [← Quotient.eq_zero_iff_mem, ← sliceMap_algebraMap q hg b s, ← hwa, map_mul, map_mul]
    exact mul_eq_zero_of_left hy _
  obtain ⟨d, hd⟩ := mem_span_singleton'.mp ha
  obtain ⟨e, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl d
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul,
    IsLocalization.eq_iff_exists q.primeCompl] at hd
  obtain ⟨u, hu⟩ := hd
  refine ⟨↑(u * t * s), (u * t * s).property, ?_⟩
  -- After multiplying by the unit `g ^ n`, the element becomes `u e b ∈ (b)`.
  have hute : ((u * t * s : q.primeCompl) : B) * a = u * e * b := by
    push_cast at hu ⊢
    linear_combination hu.symm
  rw [← map_mul, Quotient.eq_zero_iff_mem, ← mul_unit_mem_iff_mem _
    ((IsLocalization.Away.algebraMap_isUnit g).pow n), mul_assoc, hwa, ← map_mul, hute, map_mul]
  exact mul_mem_left _ _ (mem_span_singleton_self _)

/-- Let `R ⧸ J` be a quotient of an `A`-algebra `R` which is the localization of an
`A`-algebra `B'` at a prime `Q`, compatibly with the maps from `A`. Then for every ideal `p` of
`A`, the ring `B'_Q ⧸ p B'_Q` is `(R ⧸ p R) ⧸ J`. -/
private theorem nonempty_ringEquiv_quotient_of_isLocalization {B' R : Type*} [CommRing B']
    [Algebra A B'] [CommRing R] [Algebra A R] (p : Ideal A) (J : Ideal R) [Algebra B' (R ⧸ J)]
    (Q : Ideal B')
    [Q.IsPrime] [IsLocalization.AtPrime (R ⧸ J) Q]
    (hA : ∀ a : A, algebraMap B' (R ⧸ J) (algebraMap A B' a) = algebraMap A (R ⧸ J) a) :
    Nonempty ((Localization.AtPrime Q ⧸ p.map (algebraMap A (Localization.AtPrime Q)))
      ≃+* (R ⧸ p.map (algebraMap A R)) ⧸ J.map (Quotient.mk _)) := by
  let e₁ := IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (R ⧸ J)
  have he₁ (a : A) : e₁ (algebraMap A (Localization.AtPrime Q) a) = algebraMap A (R ⧸ J) a := by
    rw [IsScalarTower.algebraMap_apply A B' (Localization.AtPrime Q), AlgEquiv.commutes, hA]
  refine ⟨(quotientEquiv _ (p.map (algebraMap A (R ⧸ J))) e₁.toRingEquiv ?_).trans <|
    (quotEquivOfEq ?_).trans (DoubleQuot.quotQuotEquivComm J _)⟩
  · rw [map_map]
    congr 1
    ext a
    exact (he₁ a).symm
  · rw [map_map]
    rfl

/-- **One slice.** Let `B` be a flat finitely presented `A`-algebra, `q` a prime of `B` over `p`,
and `x` an element of the maximal ideal of `B_q` which is a nonzerodivisor on the local ring
`B_q ⧸ p B_q` of the fibre. Then there is a flat finitely presented `A`-algebra `B'`, with an
`A`-algebra map `B → B'` surjective on stalks and a prime `Q` of `B'` over `q`, whose fibre local
ring `B'_Q ⧸ p B'_Q` is isomorphic to `(B_q ⧸ p B_q) ⧸ (x)`. -/
theorem exists_algHom_ringEquiv_quotient_span_singleton [Module.Flat A B]
    [Algebra.FinitePresentation A B] (q : Ideal B) [q.IsPrime] {x : Localization.AtPrime q}
    (hx : x ∈ maximalIdeal (Localization.AtPrime q))
    (hreg : IsSMulRegular
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q))) x) :
    ∃ (B' : Type v) (_ : CommRing B') (_ : Algebra A B') (φ : B →ₐ[A] B') (Q : Ideal B')
      (_ : Q.IsPrime), Q.comap φ.toRingHom = q ∧ φ.toRingHom.SurjectiveOnStalks ∧
      Module.Flat A B' ∧ Algebra.FinitePresentation A B' ∧
      Nonempty ((Localization.AtPrime Q ⧸ (Q.under A).map (algebraMap A (Localization.AtPrime Q)))
        ≃+* (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q))) ⧸
          span {Quotient.mk _ x}) := by
  -- Write `x = b / s` with `b ∈ q`; then `b` is regular on the fibre as `x` is, and
  -- `B' = B_g ⧸ (b)` is flat over `A` for some `g ∉ q` (Stacks 056Y).
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
  rw [IsLocalization.mk'_eq_mul_mk'_one, mul_comm] at hreg
  obtain ⟨g, hg, -, hflat⟩ := exists_notMem_isSMulRegular_and_flat_quotient q b hreg.of_mul
  set T := Localization.AtPrime q ⧸ span {IsLocalization.mk' (Localization.AtPrime q) b s}
  have : Nontrivial T := Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal _).ne_top ((span_singleton_le_iff_mem _).mpr hx))
  have : IsLocalRing T := .of_surjective' _ Quotient.mk_surjective
  set ψ := sliceMap q hg b s
  let φ : B →ₐ[A] Localization.Away g ⧸ span {algebraMap B (Localization.Away g) b} :=
    (Quotient.mkₐ A _).comp (IsScalarTower.toAlgHom A B (Localization.Away g))
  have hψφ (y : B) : ψ (φ y) = Quotient.mk _ (algebraMap B _ y) := sliceMap_algebraMap q hg b s y
  set Q := (maximalIdeal T).comap ψ
  have hQ : Q.comap φ.toRingHom = q := by
    have : ψ.comp φ.toRingHom = (Quotient.mk _).comp (algebraMap B (Localization.AtPrime q)) :=
      RingHom.ext hψφ
    rw [comap_comap, this, ← comap_comap, eq_maximalIdeal (comap_isMaximal_of_surjective
      (K := maximalIdeal T) _ Quotient.mk_surjective)]
    exact Localization.AtPrime.under_maximalIdeal
  have hQmem (y : B) : φ y ∈ Q ↔ y ∈ q := by rw [← hQ]; rfl
  have := IsLocalization.Away.finitePresentation g (S := Localization.Away g)
  have := Algebra.FinitePresentation.trans A B (Localization.Away g)
  -- `B_q ⧸ (x)` is the localization of `B_g ⧸ (b)` at `Q`.
  let : Algebra (Localization.Away g ⧸ span {algebraMap B (Localization.Away g) b}) T :=
    ψ.toAlgebra
  have : IsLocalization.AtPrime T Q :=
    { map_units y := notMem_maximalIdeal.mp y.property
      surj z := by
        obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
        obtain ⟨c, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
        refine ⟨⟨φ c, ⟨φ t, fun h ↦ t.property ((hQmem _).mp h)⟩⟩, ?_⟩
        simp only [RingHom.algebraMap_toAlgebra, hψφ, ← map_mul, IsLocalization.mk'_spec]
      exists_of_eq {y₁ y₂} h := by
        obtain ⟨c, hc, hcy⟩ := exists_notMem_mul_eq_zero_of_sliceMap_eq_zero q hg b s (y₁ - y₂)
          (by rw [map_sub, sub_eq_zero]; exact h)
        exact ⟨⟨φ c, fun h ↦ hc ((hQmem _).mp h)⟩, by rw [← sub_eq_zero, ← mul_sub]; exact hcy⟩ }
  have hQA : Q.under A = q.under A := by
    rw [under, ← φ.comp_algebraMap, ← comap_comap]
    exact congrArg _ hQ
  obtain ⟨e⟩ := nonempty_ringEquiv_quotient_of_isLocalization (q.under A)
      (span {IsLocalization.mk' (Localization.AtPrime q) b s}) Q fun a ↦ by
    rw [RingHom.algebraMap_toAlgebra, ← φ.commutes, hψφ, ← IsScalarTower.algebraMap_apply]
    rfl
  refine ⟨_, inferInstance, inferInstance, φ, Q, inferInstance, hQ,
    (RingHom.surjectiveOnStalks_of_surjective Quotient.mk_surjective).comp
      (RingHom.surjectiveOnStalks_of_isLocalization (M := .powers g) _), hflat,
    .quotient (Submodule.fg_span_singleton _),
    ⟨(quotEquivOfEq (by rw [hQA])).trans (e.trans (quotEquivOfEq ?_))⟩⟩
  rw [map_span, Set.image_singleton]

/-- **Slicing at a Cohen–Macaulay point of the fibre.** Let `B` be a flat finitely presented
`A`-algebra and `q` a prime of `B` over `p` at which the local ring `B_q ⧸ p B_q` of the fibre is
Cohen–Macaulay. Then there is a flat finitely presented `A`-algebra `C`, with an `A`-algebra map
`B → C` surjective on stalks and a prime `Q` of `C` over `q`, whose fibre local ring
`C_Q ⧸ p C_Q` has dimension zero. -/
theorem exists_algHom_ringKrullDim_localization_atPrime_quotient_map_eq_zero [Module.Flat A B]
    [Algebra.FinitePresentation A B] (q : Ideal B) [q.IsPrime]
    (hq : Module.IsCohenMacaulay
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))) :
    ∃ (C : Type v) (_ : CommRing C) (_ : Algebra A C) (φ : B →ₐ[A] C) (Q : Ideal C)
      (_ : Q.IsPrime), Q.comap φ.toRingHom = q ∧ φ.toRingHom.SurjectiveOnStalks ∧
      Module.Flat A C ∧ Algebra.FinitePresentation A C ∧
      ringKrullDim
        (Localization.AtPrime Q ⧸ (Q.under A).map (algebraMap A (Localization.AtPrime Q))) = 0 := by
  obtain ⟨n, hn⟩ := Module.exists_supportDim_eq_natCast
    (R := Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
    (M := Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
  rw [Module.supportDim_self_eq_ringKrullDim] at hn
  induction n generalizing B with
  | zero =>
    exact ⟨B, _, _, AlgHom.id A B, q, ‹_›, comap_id q,
      RingHom.surjectiveOnStalks_of_surjective Function.surjective_id, ‹_›, ‹_›, hn⟩
  | succ n ih =>
    set F := Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q))
    -- The fibre has positive depth, so its maximal ideal contains a nonzerodivisor `x`.
    have hdepth : IsLocalRing.depth (ModuleCat.of F F) ≠ 0 := fun h ↦ by
      have := hq.depth_eq
      rw [h, Module.supportDim_self_eq_ringKrullDim, hn] at this
      exact absurd this (by norm_cast)
    obtain ⟨y, hym, hyreg⟩ := exists_isSMulRegular_of_depth_ne_zero hdepth
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    have hx : x ∈ maximalIdeal (Localization.AtPrime q) := fun h ↦ hym (h.map _)
    have hsmul (c : F) : x • c = Quotient.mk ((q.under A).map (algebraMap A _)) x • c := by
      obtain ⟨c, rfl⟩ := Quotient.mk_surjective c
      rfl
    have hreg : IsSMulRegular F x := fun a b hab ↦ hyreg (by simpa only [hsmul] using hab)
    obtain ⟨B', _, _, φ, Q, _, hQ, hφ, _, _, ⟨e⟩⟩ :=
      exists_algHom_ringEquiv_quotient_span_singleton q hx hreg
    set y := Quotient.mk ((q.under A).map (algebraMap A (Localization.AtPrime q))) x
    -- `F ⧸ (y)` is Cohen–Macaulay of dimension `n`.
    have hle : span {y} ≤ maximalIdeal F := (span_singleton_le_iff_mem _).mpr hym
    have : Nontrivial (F ⧸ span {y}) :=
      Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
    have : IsLocalRing (F ⧸ span {y}) := .of_surjective' _ Quotient.mk_surjective
    have hCM : Module.IsCohenMacaulay (F ⧸ span {y}) (F ⧸ span {y}) := by
      have h := (Module.isCohenMacaulay_quotSMulTop_iff hyreg hym).2 hq
      have hspan : y • (⊤ : Ideal F) = span {y} := by
        simp [← Submodule.ideal_span_singleton_smul]
      rw [(Submodule.quotEquivOfEq _ _ hspan).isCohenMacaulay_iff] at h
      exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective Quotient.mk_surjective).1 h
    have hdim : ringKrullDim (F ⧸ span {y}) = n := by
      have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hyreg hym
      rw [hn] at h
      exact ENat.WithBot.add_one_cancel.1 (by exact_mod_cast h)
    obtain ⟨C, _, _, φ', Q', _, hQ', hφ', hflat, hfp, hdim'⟩ :=
      ih Q (e.isCohenMacaulay_self_iff.2 hCM) ((ringKrullDim_eq_of_ringEquiv e).trans hdim)
    refine ⟨C, _, _, φ'.comp φ, Q', ‹_›, ?_, hφ'.comp hφ, hflat, hfp, hdim'⟩
    rw [← hQ, ← hQ']
    rfl

/-- **Slicing at a Cohen–Macaulay closed point of the fibre** (Stacks, Lemma 37.23.5 (0570), on
affine pieces). Let `B` be a flat finitely presented `A`-algebra and `q` a prime of `B` over `p`
which is a closed point of its fibre, and at which the local ring `B_q ⧸ p B_q` of the fibre is
Cohen–Macaulay. Then there is a flat finitely presented `A`-algebra `C`, with an `A`-algebra map
`B → C` surjective on stalks and a prime `Q` of `C` over `q`, such that `C` is quasi-finite over
`A` at `Q`. -/
@[stacks 0570 "affine form, without the regular immersion"]
theorem exists_algHom_quasiFiniteAt [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q : Ideal B) [q.IsPrime]
    (hq : Module.IsCohenMacaulay
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
      (Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q))))
    (hclosed : ∀ q' : Ideal B, q'.IsPrime → q ≤ q' → q'.under A = q.under A → q' = q) :
    ∃ (C : Type v) (_ : CommRing C) (_ : Algebra A C) (φ : B →ₐ[A] C) (Q : Ideal C)
      (_ : Q.IsPrime), Q.comap φ.toRingHom = q ∧ φ.toRingHom.SurjectiveOnStalks ∧
      Module.Flat A C ∧ Algebra.FinitePresentation A C ∧ Algebra.QuasiFiniteAt A Q := by
  obtain ⟨C, _, _, φ, Q, _, hQ, hφ, hflat, hfp, hdim⟩ :=
    exists_algHom_ringKrullDim_localization_atPrime_quotient_map_eq_zero q hq
  have hunder (P : Ideal C) : (P.comap φ.toRingHom).under A = P.under A := by
    rw [under, comap_comap, AlgHom.toRingHom_eq_coe, φ.comp_algebraMap]
  refine ⟨C, _, _, φ, Q, ‹_›, hQ, hφ, hflat, hfp,
    .of_forall_eq_of_under_eq Q (fun Q' _ hle h ↦ ?_) fun Q' _ hle h ↦
      eq_of_le_of_under_eq_of_ringKrullDim_eq_zero Q hdim hle h⟩
  -- A prime of `C` above `Q` over `p` lies above `q` over `p`, so it lies over `q` itself.
  have hle' : q ≤ Q'.comap φ.toRingHom := hQ ▸ comap_mono hle
  have h' := hclosed _ (comap_isPrime _ _) hle' (by rw [hunder, h, ← hunder, hQ])
  exact (hφ.eq_of_le_of_comap_eq hle (hQ.trans h'.symm)).symm

end Ideal
