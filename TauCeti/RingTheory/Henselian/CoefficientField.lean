/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Zorn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Coefficient fields of Henselian local rings of residue characteristic zero

Let `R` be a Henselian local ring whose residue field `κ` has characteristic zero. Then reduction
`R → κ` has a ring homomorphism section (`TauCeti.exists_residueFieldSection_of_charZero`): the
residue field lifts to a *coefficient field* of `R`. No completeness and no Noetherian hypothesis
is needed, so this applies for instance to Henselian valuation rings of arbitrary rank with
residue field of characteristic zero, where a coefficient field reduces questions about forms with
unit coefficients to forms with coefficients in a subfield isomorphic to the residue field. For
complete local rings containing a field the corresponding statement is Cohen's theorem
`TauCeti.exists_residueFieldSection`.

The proof is the classical one. Among the subrings of `R` meeting the maximal ideal only in `0`,
Zorn's lemma gives a maximal one `S`. It is a field, because its nonzero elements are units of `R`,
so its fraction field maps into `R`; and it maps isomorphically onto its image in `κ`. If that
image missed some residue class `y ∈ κ`, then either `y` is transcendental over it, and any lift
`x` of `y` generates with `S` a rational function field inside `R`; or `y` is algebraic, and
since `κ` has characteristic zero its minimal polynomial is separable, so Hensel's lemma lifts `y`
to a root `x ∈ R` of the corresponding polynomial over `S`, and `S[x]` is a field inside `R`.
Either way `S` was not maximal.

Both hypotheses are needed. The Henselian local ring `ℤ_p` has residue field `𝔽_p` but no section,
since a section would force `p = 0` in `ℤ_p`. The local ring `ℚ[X]` localized at `(X² + 1)` has
residue field `ℚ(i)`, but no element whose square is `-1`, as it lies in `ℚ(X)`; so it has no
section either.

## Main results

* `TauCeti.exists_residueFieldSection_of_charZero`: a Henselian local ring of residue
  characteristic zero has a coefficient field.

## References

* I. S. Cohen, *On the structure and ideal theory of complete local rings*, Trans. Amer. Math.
  Soc. 59 (1946), 54–106, Theorem 9.
* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227, proof of Proposition 3.2(3), Case 2.
-/

public section

namespace TauCeti

open IsLocalRing Polynomial

variable {R : Type*} [CommRing R]

/-- Every element of the range of a ring homomorphism from a field into a local ring with zero
residue is zero. -/
private theorem eq_zero_of_mem_range_of_residue_eq_zero [IsLocalRing R] {L : Type*} [Field L]
    (φ : L →+* R) {y : R} (hy : y ∈ φ.range) (h : residue R y = 0) : y = 0 := by
  obtain ⟨z, rfl⟩ := hy
  rw [← RingHom.comp_apply, map_eq_zero_iff _ ((residue R).comp φ).injective] at h
  rw [h, map_zero]

/-- If a field `L'` maps to `R` through `ψ` extending `φ` along `j`, and the range of `ψ` contains
an element outside the range of `φ`, then the range of `φ` is strictly smaller. -/
private theorem range_lt_range {L L' : Type*} [Field L] [Field L'] {φ : L →+* R} {ψ : L' →+* R}
    {j : L →+* L'} (hj : ψ.comp j = φ) {a : R} (ha : a ∈ ψ.range) (hna : a ∉ φ.range) :
    φ.range < ψ.range := by
  refine lt_iff_le_and_exists_mem_notMem.mpr ⟨?_, a, ha, hna⟩
  rintro _ ⟨c, rfl⟩
  exact ⟨j c, by rw [← hj, RingHom.comp_apply]⟩

variable [HenselianLocalRing R] [CharZero (ResidueField R)]

/-- The extension step: if a field `L` maps to `R` and the image of `L` in the residue field is
not everything, then the range of `L` is strictly contained in a subring of `R` that meets the
maximal ideal only in `0`. -/
private theorem exists_range_lt {L : Type*} [Field L] (φ : L →+* R)
    (hφ : ¬Function.Surjective ((residue R).comp φ)) :
    ∃ T : Subring R, (∀ y ∈ T, residue R y = 0 → y = 0) ∧ φ.range < T := by
  -- The larger subring is the range of a rational function field over `L` or of a simple algebraic
  -- extension of `L`, according to whether a residue class outside the image of `L` is
  -- transcendental or algebraic over `L`.
  obtain ⟨x, hx⟩ := not_forall.mp hφ
  let : Algebra L (ResidueField R) := ((residue R).comp φ).toAlgebra
  -- Evaluating a polynomial over `L` at a lift of `x` and then reducing is evaluating at `x`.
  have heval (a : R) (ha : residue R a = x) (p : L[X]) :
      residue R (p.eval₂ φ a) = aeval x p := by
    rw [hom_eval₂, ha, aeval_def, RingHom.algebraMap_toAlgebra]
  obtain ⟨a₀, ha₀⟩ := residue_surjective x
  -- A lift of `x` lies outside the range of `φ`, since `x` lies outside the range of `L`.
  have hout (a : R) (ha : residue R a = x) : a ∉ φ.range := by
    rintro ⟨c, rfl⟩
    exact hx ⟨c, ha⟩
  by_cases halg : IsAlgebraic L x
  · -- `x` is algebraic: lift it to a root of its minimal polynomial by Hensel's lemma.
    have hint : IsIntegral L x := halg.isIntegral
    have : CharZero L := ((residue R).comp φ).charZero
    let f := minpoly L x
    have hirr : Irreducible f := minpoly.irreducible hint
    have : Fact (Irreducible f) := ⟨hirr⟩
    -- Over the residue field, reducing `f.map φ` gives back `f`, evaluated through the algebra map.
    have hred (p : L[X]) : aeval x (p.map φ) = aeval x p := by
      rw [aeval_def, eval₂_map, ResidueField.algebraMap_eq, aeval_def,
        RingHom.algebraMap_toAlgebra]
    -- Hensel's lemma in its residue-field form lifts the simple root `x` of `f` to `R`.
    have hensel := ((HenselianLocalRing.TFAE R).out 1 2).mp ‹_›
    obtain ⟨a, hfa, ha⟩ := hensel (f.map φ) ((minpoly.monic hint).map φ) x
      (by rw [hred, minpoly.aeval])
      (by
        rw [derivative_map, hred]
        exact hirr.separable.aeval_derivative_ne_zero (minpoly.aeval L x))
    have hfa' : f.eval₂ φ a = 0 := by rwa [IsRoot, eval_map] at hfa
    let ψ : AdjoinRoot f →+* R := AdjoinRoot.lift φ a hfa'
    refine ⟨ψ.range, fun y hy ↦ eq_zero_of_mem_range_of_residue_eq_zero ψ hy,
      range_lt_range (j := AdjoinRoot.of f) (RingHom.ext fun c ↦ AdjoinRoot.lift_of hfa')
        ⟨AdjoinRoot.root f, AdjoinRoot.lift_root hfa'⟩ (hout a ha)⟩
  · -- `x` is transcendental: a lift of it generates a rational function field over `L`.
    have hunit : ∀ p ∈ nonZeroDivisors L[X], IsUnit (eval₂RingHom φ a₀ p) := by
      intro p hp
      rw [coe_eval₂RingHom, ← residue_ne_zero_iff_isUnit, heval a₀ ha₀]
      exact fun h ↦ halg ⟨p, nonZeroDivisors.ne_zero hp, h⟩
    let ψ : FractionRing L[X] →+* R :=
      IsLocalization.lift (M := nonZeroDivisors L[X]) (g := eval₂RingHom φ a₀) fun p ↦
        hunit p p.property
    have hψ (p : L[X]) : ψ (algebraMap L[X] (FractionRing L[X]) p) = p.eval₂ φ a₀ :=
      IsLocalization.lift_eq _ p
    refine ⟨ψ.range, fun y hy ↦ eq_zero_of_mem_range_of_residue_eq_zero ψ hy,
      range_lt_range (j := (algebraMap L[X] (FractionRing L[X])).comp C)
        (RingHom.ext fun c ↦ by simp [hψ]) ⟨algebraMap L[X] _ X, by simp [hψ]⟩ (hout a₀ ha₀)⟩

/-- **Coefficient fields of Henselian local rings of residue characteristic zero.** If `R` is a
Henselian local ring whose residue field has characteristic zero, then reduction
`R → ResidueField R` has a ring homomorphism section. The image of such a section is a subring of
`R` that is a field mapping isomorphically onto the residue field, a coefficient field of `R`. -/
theorem exists_residueFieldSection_of_charZero :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  let P : Subring R → Prop := fun S ↦ ∀ y ∈ S, residue R y = 0 → y = 0
  -- The integers meet the maximal ideal only in `0`, as the residue field has characteristic zero.
  have hbot : P ⊥ := by
    rintro y hy h
    obtain ⟨n, rfl⟩ := Subring.mem_bot.mp hy
    rw [map_intCast, Int.cast_eq_zero] at h
    rw [h, Int.cast_zero]
  obtain ⟨S, -, hS⟩ := zorn_le_nonempty₀ {S | P S} (fun c hcP hc T hT ↦
    ⟨sSup c, fun y hy ↦ by
      obtain ⟨U, hU, hyU⟩ := (Subring.mem_sSup_of_directedOn ⟨T, hT⟩ hc.directedOn).mp hy
      exact hcP hU y hyU, fun _ ↦ le_sSup⟩) ⊥ hbot
  -- The maximal subring `S` embeds into the residue field, so it is a domain whose nonzero
  -- elements are units of `R`; its fraction field therefore maps to `R`.
  have hinj : Function.Injective ((residue R).comp S.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun y hy ↦ Subtype.ext (hS.1 y y.property hy)
  have : IsDomain S := Function.Injective.isDomain _ hinj
  let φ : FractionRing S →+* R := IsLocalization.lift (M := nonZeroDivisors S) (g := S.subtype)
    fun y ↦ (residue_ne_zero_iff_isUnit _).mp fun h ↦
      nonZeroDivisors.coe_ne_zero y (Subtype.ext (hS.1 _ (y : S).property h))
  -- By maximality the range of `φ` is `S`, so no field maps to `R` with larger range.
  have hSφ : S ≤ φ.range :=
    fun y hy ↦ ⟨algebraMap S (FractionRing S) ⟨y, hy⟩, IsLocalization.lift_eq _ _⟩
  have hsurj : Function.Surjective ((residue R).comp φ) := by
    by_contra h
    obtain ⟨T, hT, hlt⟩ := exists_range_lt φ h
    exact hlt.not_ge ((hS.2 hT (hSφ.trans hlt.le)).trans hSφ)
  let e := RingEquiv.ofBijective _ ⟨((residue R).comp φ).injective, hsurj⟩
  exact ⟨φ.comp e.symm.toRingHom, fun a ↦ e.apply_symm_apply a⟩

end TauCeti
