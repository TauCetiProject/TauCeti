/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.WittVector

import TauCeti.RingTheory.AdicCompletion.ModPrime
import TauCeti.RingTheory.DeltaRing.Torsion
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.PerfectQuotient

/-!
# Perfect `p`-complete `δ`-rings are rings of Witt vectors

The reduction `A ⧸ (p)` of a perfect `δ`-ring `A` is a perfect ring, since the Frobenius lift of `A`
reduces to the `p`-th power map, and `p` is a nonzerodivisor in `A`. If `A` is moreover
`p`-adically complete, then `A` is isomorphic to `W(A ⧸ (p))`, compatibly with reduction and with
the Frobenius lifts (`TauCeti.DeltaRing.IsPerfect.exists_ringEquiv_wittVector`).

Conversely let `A` be any `p`-torsion-free, `p`-adically complete ring with `A ⧸ (p)` perfect. Then
`A` has exactly one `δ`-structure, and it is perfect (`TauCeti.DeltaRing.existsUnique_isPerfect`,
`TauCeti.DeltaRing.subsingleton_of_surjective_pow_quotient`).
Equivalently, it admits a unique Frobenius lift
(`TauCeti.DeltaRing.existsUnique_isFrobeniusLift`). Every ring homomorphism from a perfect
`δ`-ring to a `p`-adically separated `δ`-ring is a `δ`-map
(`TauCeti.DeltaRing.IsPerfect.isDeltaMap`). So a perfect `p`-adically complete `δ`-ring is the same
as a `p`-torsion-free, `p`-adically complete ring with perfect reduction, with the same
homomorphisms (Bhatt and Scholze, Corollary 2.31).

Completeness cannot be omitted in the reconstruction: `ℚ` with the identity Frobenius lift is a
perfect `δ`-ring and `ℚ ⧸ (p) = 0`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.26 and Corollary 2.31.
-/

public section

namespace TauCeti.DeltaRing

open Ideal

variable {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B]

/-- **The reduction `A ⧸ (p)` of a perfect `δ`-ring is a perfect ring**: the `p`-th power map of
`A ⧸ (p)` is bijective. -/
theorem IsPerfect.perfectRing_quotient [DeltaRing p A] (h : IsPerfect p A) :
    PerfectRing (A ⧸ span {(p : A)}) p := by
  -- the `p`-th power map of `A ⧸ (p)` is the reduction of the automorphism `φ` of `A`
  let e := quotientEquiv (span {(p : A)}) (span {(p : A)}) h.frobeniusEquiv <| by
    rw [map_span, Set.image_singleton, map_natCast]
  refine ⟨(funext fun x ↦ ?_ : ⇑e = fun x ↦ x ^ p) ▸ e.bijective⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientEquiv_mk, h.frobeniusEquiv_apply, (isFrobeniusLift_frobenius p A).mk_eq, map_pow]

/-- **Ring homomorphisms `A → B` of `δ`-rings are `δ`-maps** if every element of `A ⧸ (p)` is a
`p`-th power and `B` is `p`-adically separated. No torsion-freeness is assumed. -/
theorem isDeltaMap_of_surjective_pow_quotient [DeltaRing p A] [DeltaRing p B]
    [IsHausdorff (span {(p : B)}) B]
    (hA : Function.Surjective fun x : A ⧸ span {(p : A)} ↦ x ^ p) (f : A →+* B) :
    IsDeltaMap p f := by
  -- `f` commutes with the Frobenius lifts, as both composites are the `p`-th power map modulo `p`
  have hφ : f.comp (frobenius p A) = (frobenius p B).comp f := RingHom.eq_of_natCast_dvd_sub hA <|
    (isFrobeniusLift_frobenius p A).natCast_dvd_map_sub_map (isFrobeniusLift_frobenius p B) f
  -- so `D x = f (δ x) - δ (f x)` is killed by `p`, and hence additive with a Leibniz rule
  let D (x : A) : B := f (delta p x) - delta p (f x)
  have hp (x : A) : (p : B) * D x = 0 := by
    have h := congr($hφ x)
    simp only [RingHom.comp_apply, frobenius_apply, map_add, map_mul, map_pow, map_natCast] at h
    linear_combination h
  have hadd (x y : A) : D (x + y) = D x + D y := by
    simp only [D, delta_add, map_add, map_addCorrection]
    ring
  have hmul (x y : A) : D (x * y) = f x ^ p * D y + f y ^ p * D x := by
    have hx := hp x
    have hy := hp y
    simp only [D, delta_mul, map_add, map_mul, map_pow, map_natCast] at hx hy ⊢
    linear_combination f (delta p y) * hx + delta p (f x) * hy
  have hpow (x : A) (n : ℕ) : D (x ^ (n + 1)) = (n + 1) * f x ^ (p * n) * D x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hmul, ih, map_pow]
      push_cast
      ring
  -- so `D` vanishes on `p`-th powers and on multiples of `p`, which together span `A`
  refine ⟨fun x ↦ sub_eq_zero.1 (?_ : D x = 0)⟩
  obtain ⟨y, z, hz⟩ := (surjective_pow_modP_iff A).1 hA x
  have hDpow : D (y ^ p) = 0 := by
    have h := hpow y (p - 1)
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le, ← Nat.cast_add_one,
      Nat.sub_add_cancel (Fact.out : p.Prime).one_le] at h
    linear_combination h + f y ^ (p * (p - 1)) * hp y
  have hDmul : D (p * z) = 0 := by
    have hDp : D (p : A) = 0 := by simp [D, delta_natCast_self]
    obtain ⟨c, hc⟩ := dvd_pow_self (p : B) (Fact.out : p.Prime).ne_zero
    rw [hmul, hDp, map_natCast, hc]
    linear_combination c * hp z
  rw [sub_eq_iff_eq_add.1 hz, hadd, hDmul, hDpow, add_zero]

/-- **Ring homomorphisms out of a perfect `δ`-ring are `δ`-maps**, into any `p`-adically separated
`δ`-ring, for instance a perfect `p`-adically complete one (Bhatt and Scholze, Corollary 2.31). -/
theorem IsPerfect.isDeltaMap [DeltaRing p A] [DeltaRing p B] [IsHausdorff (span {(p : B)}) B]
    (h : IsPerfect p A) (f : A →+* B) : IsDeltaMap p f :=
  isDeltaMap_of_surjective_pow_quotient h.perfectRing_quotient.bijective_frobenius.surjective f

/-- A `p`-adically separated ring `A` in which every element of `A ⧸ (p)` is a `p`-th power has at
most one `δ`-structure. -/
theorem subsingleton_of_surjective_pow_quotient [IsHausdorff (span {(p : A)}) A]
    (hA : Function.Surjective fun x : A ⧸ span {(p : A)} ↦ x ^ p) :
    Subsingleton (DeltaRing p A) where
  allEq d d' := by
    -- the identity of `A` is a `δ`-map from `d` to `d'`
    have h := @isDeltaMap_of_surjective_pow_quotient p _ A A _ _ d d' _ hA (RingHom.id A)
    exact DeltaRing.ext (funext fun x ↦ @IsDeltaMap.map_delta p A _ A _ d d' _ h x)

/-- **A `p`-torsion-free, `p`-adically complete ring `A` with `A ⧸ (p)` perfect has exactly one
`δ`-structure, and it is perfect** (Bhatt and Scholze, Corollary 2.31). That there is no other
`δ`-structure, perfect or not, is `TauCeti.DeltaRing.subsingleton_of_surjective_pow_quotient`. -/
theorem existsUnique_isPerfect [PerfectRing (A ⧸ span {(p : A)}) p]
    [IsAdicComplete (span {(p : A)}) A] (hA : IsRegular (p : A)) :
    ∃! d : DeltaRing p A, @IsPerfect p A _ _ d := by
  have := subsingleton_of_surjective_pow_quotient (PerfectRing.bijective_frobenius
    (R := A ⧸ span {(p : A)}) (p := p)).surjective
  refine existsUnique_of_exists_of_unique ?_ fun _ _ _ _ ↦ Subsingleton.elim _ _
  cases subsingleton_or_nontrivial A
  · refine ⟨default, ?_⟩
    rw [@isPerfect_iff]
    exact Function.bijective_of_subsingleton _
  · have := IsHausdorff.charP_quotient_span_natCast (p := p) (A := A) inferInstance
    let e := WittVector.equivOfQuotientEquiv hA (RingEquiv.refl _)
    let φ : A →+* A := ((e : WittVector p (A ⧸ span {(p : A)}) →+* A).comp
      WittVector.frobenius).comp (e.symm : A →+* WittVector p (A ⧸ span {(p : A)}))
    have hφ : IsFrobeniusLift p φ := ⟨fun x ↦ by
      simpa [φ] using
        map_dvd e ((WittVector.isFrobeniusLift_frobenius p _).dvd_sub_pow (e.symm x))⟩
    refine ⟨ofFrobeniusLift hA φ hφ, ?_⟩
    rw [@isPerfect_iff, frobenius_ofFrobeniusLift]
    exact (e.bijective.comp (WittVector.frobenius_bijective p _)).comp e.symm.bijective

/-- A strict `p`-ring has a unique endomorphism lifting Frobenius modulo `p`. -/
theorem existsUnique_isFrobeniusLift [PerfectRing (A ⧸ span {(p : A)}) p]
    [IsAdicComplete (span {(p : A)}) A] (hA : IsRegular (p : A)) :
    ∃! φ : A →+* A, IsFrobeniusLift p φ := by
  obtain ⟨d, _⟩ := (existsUnique_isPerfect hA).exists
  have := subsingleton_of_surjective_pow_quotient (PerfectRing.bijective_frobenius
    (R := A ⧸ span {(p : A)}) (p := p)).surjective
  let e := equivFrobeniusLift hA
  refine ⟨(e d).val, (e d).property, fun φ hφ ↦ ?_⟩
  exact congrArg Subtype.val (e.symm.injective (Subsingleton.elim _ _) :
    (⟨φ, hφ⟩ : {ψ : A →+* A // IsFrobeniusLift p ψ}) = e d)

/-- **A perfect `p`-adically complete `δ`-ring `A` is the ring of Witt vectors of `A ⧸ (p)`**
(Bhatt and Scholze, Corollary 2.31), by an isomorphism whose zeroth coordinate is the reduction
`A → A ⧸ (p)` and which carries the Frobenius lift of `A` to the Witt vector Frobenius. -/
theorem IsPerfect.exists_ringEquiv_wittVector [DeltaRing p A] [IsAdicComplete (span {(p : A)}) A]
    (h : IsPerfect p A) :
    ∃ e : A ≃+* WittVector p (A ⧸ span {(p : A)}),
      (∀ x, WittVector.constantCoeff (e x) = Ideal.Quotient.mk _ x) ∧
        ∀ x, e (frobenius p A x) = WittVector.frobenius (e x) := by
  cases subsingleton_or_nontrivial A
  · have := (Ideal.Quotient.mk (span {(p : A)})).codomain_trivial
    let := uniqueOfSubsingleton (0 : A)
    let := uniqueOfSubsingleton (0 : WittVector p (A ⧸ span {(p : A)}))
    exact ⟨RingEquiv.ofUnique, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  · have := IsHausdorff.charP_quotient_span_natCast (p := p) (A := A) inferInstance
    have := h.perfectRing_quotient
    let e := (WittVector.equivOfQuotientEquiv h.isRegular_natCast (RingEquiv.refl _)).symm
    refine ⟨e, fun x ↦ by simp [e, WittVector.constantCoeff_apply], fun x ↦ ?_⟩
    rw [← frobenius_wittVector]
    exact (h.isDeltaMap
      (e : A →+* WittVector p (A ⧸ span {(p : A)}))).map_frobenius x

end TauCeti.DeltaRing
