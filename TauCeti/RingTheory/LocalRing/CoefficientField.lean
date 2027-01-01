/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import TauCeti.Algebra.Module.SpanRank
public import TauCeti.RingTheory.Smooth.Field
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic

/-!
# Coefficient fields of local rings

Let `R` be a local ring which is complete for the adic topology of its maximal ideal `𝔪`, and let
`k → R` be a ring homomorphism such that the residue field `R ⧸ 𝔪` is formally étale over `k`; the
main case is a field `k` over which `R ⧸ 𝔪` is algebraic and separable
(`Algebra.FormallyEtale.of_isSeparable`). Then reduction `R → R ⧸ 𝔪` has a unique `k`-algebra
section: the residue field lifts to a *coefficient field* of `R` containing the image of `k`.

Existence is Hensel's lemma in the guise of formal smoothness: the identity of `R ⧸ 𝔪` lifts along
the `𝔪`-adically complete ring `R` (`Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete`).
Uniqueness only needs formal unramifiedness and the Krull intersection `⋂ 𝔪 ^ n = 0`.

Without separability the section need not exist over `k`: in `𝔽_p(s)[[T]]`, viewed as an
`𝔽_p(u)`-algebra through `u ↦ s ^ p + T`, a section would send `s` to a `p`-th root of `s ^ p + T`,
and there is none, since every `p`-th power in `𝔽_p(s)[[T]]` is a power series in `T ^ p`.

Over a perfect field `k` every residue field is formally smooth
(`TauCeti.formallySmooth_of_perfectField`), so a `k`-algebra section always exists, although it
need no longer be unique. Applied to the prime field, this is Cohen's theorem that a complete local
ring containing a field has a coefficient field (`TauCeti.exists_residueFieldSection`). Such a
coefficient field need not contain the image of the given field.

In the theory of algebraic function fields this is the device that turns the completion of the
function field at a place with residue field `F_P` into a field of Laurent series over `F_P`, and
so gives `F_P`-valued expansion coefficients and residues at places that are not rational.

Any coefficient field, together with finitely many generators of `𝔪`, presents `R` as a quotient
of a power series ring over its residue field: this is
`MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete` with `I := 𝔪`. Together with Cohen's
theorem it gives the **Cohen structure theorem** for complete local rings containing a field
(`TauCeti.exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal`).
The number of variables can be taken to be the minimal number of generators of `𝔪`
(`TauCeti.exists_surjective_mvPowerSeries_spanFinrank`). A ring of prime characteristic `p`
contains the field `𝔽_p`, so this applies to every complete Noetherian local ring of
characteristic `p`. No regularity is involved: for instance `k[ε]/(ε²)` is the quotient
`k⟦X⟧/(X²)`.

Whatever its origin, a coefficient field of a local ring `R` that is integrally closed in a field
`K`, such as a valuation subring of `K`, is relatively algebraically closed in `K`
(`TauCeti.isIntegrallyClosedIn_fieldRange_algebraMap_comp`). An element of `K` algebraic over the
coefficient field is integral over `R`, hence lies in `R`; its residue is then a root of the
minimal polynomial transported to the residue field, so that minimal polynomial has a root in the
coefficient field and, being irreducible, has degree one. In particular the coefficient field
contains the constant field of `K`. For Henselian local rings of residue characteristic zero,
coefficient fields exist by `TauCeti.exists_residueFieldSection_of_charZero`.

## Main definitions

* `TauCeti.residueFieldSection`: the coefficient field, as a `k`-algebra map
  `ResidueField R →ₐ[k] R`.

## Main results

* `TauCeti.residue_residueFieldSection`: it is a section of reduction.
* `TauCeti.eq_residueFieldSection`: it is the only `k`-algebra section of reduction.
* `TauCeti.exists_residueFieldSection`: **Cohen's theorem**, a complete local ring containing a
  field has a coefficient field.
* `TauCeti.exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal`: the **Cohen structure
  theorem**, such a ring is a quotient of a power series ring over its residue field, with the
  variables sent to any given finite generating family of `𝔪`.
* `TauCeti.exists_surjective_mvPowerSeries_spanFinrank`: the same with `spanFinrank 𝔪` variables.
* `TauCeti.isIntegrallyClosedIn_fieldRange_algebraMap_comp`: in a local ring integrally closed in a
  field `K`, the image in `K` of any coefficient field is relatively algebraically closed in `K`.
* `TauCeti.algebraicClosure_bot_le_fieldRange_algebraMap_comp`: it contains the constant field of
  `K`.

## References

* I. S. Cohen, *On the structure and ideal theory of complete local rings*, Trans. Amer. Math.
  Soc. 59 (1946), 54–106.
* J.-P. Serre, *Local Fields*, GTM 67, Springer, 1979, Chapter II, §4.
* [Stacks Project, Tag 032A](https://stacks.math.columbia.edu/tag/032A), the Cohen structure
  theorem.
* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  Ann. of Math. (2) **198** (2023), no. 3, 1203–1227, proof of Proposition 3.2(3), Case 2, for
  the relative algebraic closedness of coefficient fields of valuation rings.
-/

public section

namespace TauCeti

open IsLocalRing

section FormallySmooth

variable (k R : Type*) [CommRing k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [IsAdicComplete (maximalIdeal R) R]

/-- The **coefficient field** of a complete local `k`-algebra `R` whose residue field is formally
smooth over `k` (for instance a field separable over a field `k`): a `k`-algebra section
`ResidueField R →ₐ[k] R` of reduction (`TauCeti.residue_residueFieldSection`). When the residue
field is moreover formally unramified over `k` it is the only one
(`TauCeti.eq_residueFieldSection`). -/
noncomputable def residueFieldSection [Algebra.FormallySmooth k (ResidueField R)] :
    ResidueField R →ₐ[k] R :=
  (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (ResidueField R))).choose

/-- The coefficient field is a section of reduction. -/
@[simp]
theorem residue_residueFieldSection [Algebra.FormallySmooth k (ResidueField R)]
    (a : ResidueField R) : residue R (residueFieldSection k R a) = a :=
  -- `residue R` is the quotient map by `𝔪`, which `Ideal.Quotient.mkₐ k` bundles over `k`.
  AlgHom.congr_fun (Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (AlgHom.id k (ResidueField R))).choose_spec a

/-- The coefficient field is the only `k`-algebra section of reduction when the residue field is
formally étale over `k`. Uniqueness uses only the Krull intersection `⋂ 𝔪 ^ n = 0`. -/
theorem eq_residueFieldSection [Algebra.FormallySmooth k (ResidueField R)]
    [Algebra.FormallyUnramified k (ResidueField R)]
    {s : ResidueField R →ₐ[k] R} (hs : ∀ a, residue R (s a) = a) :
    s = residueFieldSection k R := by
  have hI : ⨅ n : ℕ, maximalIdeal R ^ n = ⊥ := by
    simpa only [smul_eq_mul, Ideal.mul_top] using
      (IsAdicComplete.toIsHausdorff (I := maximalIdeal R) (M := R)).iInf_pow_smul
  -- As above, `residue R` is the quotient map `Ideal.Quotient.mk (maximalIdeal R)`.
  exact Algebra.FormallyUnramified.ext_of_iInf _ hI fun a ↦
    (hs a).trans (residue_residueFieldSection k R a).symm

end FormallySmooth

variable (k R : Type*) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
  [IsAdicComplete (maximalIdeal R) R]

include k in
/-- **Cohen's theorem: a complete local ring containing a field has a coefficient field.** If the
complete local ring `R` is an algebra over some field `k`, then reduction `R → ResidueField R` has
a ring homomorphism section. When `k` is perfect, `TauCeti.residueFieldSection k R` is even a
`k`-algebra section. In general a `k`-algebra section need not exist. -/
theorem exists_residueFieldSection :
    ∃ s : ResidueField R →+* R, ∀ a, residue R (s a) = a := by
  obtain _ | ⟨p, hp, hpk⟩ := CharP.exists' k
  · -- in characteristic zero `k` is perfect
    exact ⟨residueFieldSection k R, residue_residueFieldSection k R⟩
  · -- in characteristic `p`, use the perfect prime field `𝔽_p`
    let : Algebra (ZMod p) R := ((algebraMap k R).comp (ZMod.castHom dvd_rfl k)).toAlgebra
    exact ⟨residueFieldSection (ZMod p) R, residue_residueFieldSection (ZMod p) R⟩

open MvPowerSeries in
include k in
/-- **Cohen structure theorem for complete local rings containing a field.** Let `R` be a
complete local ring containing a field, and let a finite family `x` generate its maximal ideal.
Then `R` has a coefficient field `s`, and there is a surjective ring homomorphism from the power
series ring over the residue field onto `R` that is `s` on constants and sends each variable
`X i` to `x i`. Such a surjection exists for every coefficient field
(`MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete`). -/
theorem exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal {σ : Type*} [Finite σ]
    (x : σ → R) (hx : Ideal.span (Set.range x) = maximalIdeal R) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧
      ∃ φ : MvPowerSeries σ (ResidueField R) →+* R,
        Function.Surjective φ ∧ φ.comp C = s ∧ ∀ i, φ (X i) = x i :=
  -- `ResidueField R` is `R ⧸ 𝔪` and `residue R` is `Ideal.Quotient.mk 𝔪`, so `hs a` shows that
  -- `Ideal.Quotient.mk 𝔪 ∘ s` reaches the class `a`.
  (exists_residueFieldSection k R).imp fun s hs ↦
    ⟨hs, exists_surjective_ringHom_of_isAdicComplete s (fun a ↦ ⟨a, hs a⟩) x hx⟩

open MvPowerSeries in
include k in
/-- **Cohen structure theorem with the minimal number of variables.** A complete local ring
containing a field whose maximal ideal `𝔪` is finitely generated has a coefficient field `s` and
is a quotient of the power series ring over its residue field in `spanFinrank 𝔪` variables, by a
surjection which is `s` on constants and sends the variables to generators of `𝔪`. -/
theorem exists_surjective_mvPowerSeries_spanFinrank (hfg : (maximalIdeal R).FG) :
    ∃ s : ResidueField R →+* R, (∀ a, residue R (s a) = a) ∧
      ∃ φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R,
        Function.Surjective φ ∧ φ.comp C = s ∧
          Ideal.span (Set.range fun i ↦ φ (X i)) = maximalIdeal R := by
  obtain ⟨x, hx⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg _).mp le_rfl
  obtain ⟨s, hs, φ, hφ, hC, hX⟩ :=
    exists_surjective_mvPowerSeries_of_span_eq_maximalIdeal k R x hx
  exact ⟨s, hs, φ, hφ, hC, by rwa [funext hX]⟩

section IntegrallyClosed

open Polynomial

variable {R K : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
  [IsIntegrallyClosedIn R K]

/-- **Coefficient fields are relatively algebraically closed.** Let `R` be a local ring that is
integrally closed in a field `K`, for instance a valuation subring of `K`, and let `s` be a section
of reduction `R → ResidueField R`. Then the image of the coefficient field in `K` is relatively
algebraically closed in `K`: every element of `K` algebraic over it lies in it. -/
theorem isIntegrallyClosedIn_fieldRange_algebraMap_comp {s : ResidueField R →+* R}
    (hs : ∀ a, residue R (s a) = a) :
    IsIntegrallyClosedIn ((algebraMap R K).comp s).fieldRange K := by
  set E := ((algebraMap R K).comp s).fieldRange
  let e : ResidueField R ≃+* E := ((algebraMap R K).comp s).rangeRestrictFieldEquiv
  have he : (algebraMap E K).comp e.toRingHom = (algebraMap R K).comp s :=
    RingHom.ext fun a ↦ RingHom.rangeRestrictFieldEquiv_apply_coe _ a
  have hinj := (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R K›).1
  refine isIntegrallyClosedIn_iff.mpr ⟨Subtype.val_injective, fun {x} hx ↦ ?_⟩
  -- Transport the minimal polynomial of `x` over `E` to the residue field, and lift it to `R`.
  let q : (ResidueField R)[X] := (minpoly E x).map e.symm.toRingHom
  have hq : minpoly E x = q.map e.toRingHom := by
    simp [q, Polynomial.map_map]
  have hQ : aeval x (q.map s) = 0 := by
    rw [aeval_def, eval₂_map, ← he, ← eval₂_map, ← hq, ← aeval_def, minpoly.aeval]
  -- So `x` is integral over `R`, hence comes from some `r ∈ R`.
  obtain ⟨r, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    ⟨q.map s, ((minpoly.monic hx).map _).map _, hQ⟩
  -- The residue of `r` is a root of `q`, so the minimal polynomial of `x` has a root in `E`.
  rw [aeval_algebraMap_apply, ← map_zero (algebraMap R K)] at hQ
  have hroot : (q.map s).eval r = 0 := hinj hQ
  have hres : q.eval (residue R r) = 0 := by
    have h := congrArg (residue R) hroot
    rwa [map_zero, eval_map, hom_eval₂, show (residue R).comp s = RingHom.id _ from RingHom.ext hs,
      eval₂_id] at h
  have hdeg := degree_eq_one_of_irreducible_of_root (minpoly.irreducible hx)
    (x := e.toRingHom (residue R r)) (by rw [IsRoot, hq, eval_map, eval₂_at_apply, hres, map_zero])
  exact minpoly.degree_eq_one_iff.mp hdeg

/-- The image of a coefficient field of a local ring `R` integrally closed in a field `K` contains
the constant field of `K`, the relative algebraic closure of its prime field. -/
theorem algebraicClosure_bot_le_fieldRange_algebraMap_comp {s : ResidueField R →+* R}
    (hs : ∀ a, residue R (s a) = a) :
    (algebraicClosure (⊥ : Subfield K) K).toSubfield ≤ ((algebraMap R K).comp s).fieldRange :=
  Subfield.algebraicClosure_toSubfield_le bot_le
    (isIntegrallyClosedIn_fieldRange_algebraMap_comp hs)

end IntegrallyClosed

end TauCeti
