/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.PeriodTruncation.Approximate
public import TauCeti.RingTheory.Valuation.PeriodTruncation.Descent
public import TauCeti.RingTheory.Valuation.PeriodTruncation.Representation
public import TauCeti.RingTheory.Valuation.PeriodTruncation.Lift
public import TauCeti.RingTheory.Valuation.Henselian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Approximate integral embeddings recover the kernel field

Let `K` be a field with a henselian discrete valuation `v` and `0 < v p < 1`, for instance
`K = Frac W(k)` with `k` perfect of characteristic `p`, and let `F` be an algebraic closure of
`K`. Let `M` be a finite generating filtered Frobenius module killed by `p` and supported in
`[0, r]`, with `r < p - 1`. The group `Gal(F / K)` acts on the period solutions `J(M, F)`, the
filtered Frobenius morphisms from `M` into the truncation `A(F)`, and the kernel of this action
cuts out a finite extension `L / K`.

Fontaine's property `(P_m)` holds for `L / K` and every real `m > 1 + r / (p - 1)`: if `E / K` is
algebraic and there is an `𝒪_K`-algebra homomorphism `𝒪_L → 𝒪_E ⧸ {x | v₀ x ≥ m}`, where `v₀` is
normalised by `v₀ p = 1`, then there is a `K`-embedding `L → E`
(`Valuation.nonempty_algHom_fixedField_ker_homRepresentation`). The embedding need not lift the
given homomorphism. Property `(P_m)` for all such `m` bounds the ramification of `L / K`.

The homomorphism carries the solutions of Fontaine's equations over `L` injectively to solutions
over `E` (`Valuation.exists_embedding_exactPeriodSolutions`). All solutions over `F` are
defined over `L`, and there are finitely many, so they are all defined over `E`
(`Valuation.exactPeriodSolutions_mem_fieldRange_of_approximate`).

## Main results

* `Valuation.exists_embedding_exactPeriodSolutions`: an approximate integral map induces an
  embedding of exact solution sets.
* `Valuation.exactPeriodSolutions_mem_fieldRange_of_approximate`: for an approximate integral map
  out of a finite extension containing all solutions, the target contains all solutions.
* `Valuation.nonempty_algHom_fixedField_ker_homRepresentation`: the field cut out by the Galois
  representation on period solutions embeds in the target of any approximate integral map.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §3.7, Lemma 4.
-/

public section

open CategoryTheory TauCeti Matrix IntermediateField

universe u

namespace Valuation

section Approximate

variable {E E' : Type*} {Γ₀ Γ₀' : Type*} [Field E] [Field E']
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₀']
  {v : Valuation E Γ₀} {v' : Valuation E' Γ₀'} {p r : ℕ} [Fact p.Prime]
  {ι : Type*} [Fintype ι] {w : ι → ℕ}

open PeriodTruncation in
/-- **Approximate maps embed exact solutions.** If `η : 𝒪_E → 𝒪_{E'} ⧸ I` is an approximate map
and the matrices `L` and `L'` correspond under the induced map of truncations, then the exact
solutions over `E` embed into those over `E'`, compatibly with the induced map of truncations on
coordinates. The source must be a discrete valuation ring and
the target henselian. -/
theorem exists_embedding_exactPeriodSolutions [DecidableEq ι] [IsDiscreteValuationRing v.integer]
    [HenselianLocalRing v'.integer] (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
    (hp0' : (p : E') ≠ 0) (hp1' : v' (p : E') < 1) (hr : r + 1 < p) (hw : ∀ t, w t ≤ r)
    {I : Ideal v'.integer} (hI : I ≤ Ideal.span {(p : v'.integer)} * v'.periodIdeal p r)
    (η : v.integer →+* v'.integer ⧸ I) {L : Matrix ι ι v.integer} {L' : Matrix ι ι v'.integer}
    (hL : IsUnit L) (hLL' : ∀ s t, Ideal.Quotient.mk (v'.periodIdeal p r) (L' s t) =
      approximateMap hp0 hp1 hp0' hp1' hI η (Ideal.Quotient.mk _ (L s t))) :
    ∃ e : v.exactPeriodSolutions p w L ↪ v'.exactPeriodSolutions p w L',
      ∀ x t, Ideal.Quotient.mk (v'.periodIdeal p r) ((e x).val t) =
        approximateMap hp0 hp1 hp0' hp1' hI η (Ideal.Quotient.mk _ (x.val t)) := by
  let g := approximateMap hp0 hp1 hp0' hp1' hI η
  have hL' : IsUnit L' := by
    have := Ideal.Quotient.nontrivial_iff.mpr (periodIdeal_ne_top (v := v') (r := r) hp0')
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk (v'.periodIdeal p r))
      Ideal.Quotient.mk_surjective
    rw [← Matrix.isUnit_map_iff (Ideal.Quotient.mk (v'.periodIdeal p r))]
    convert hL.map (g.comp (Ideal.Quotient.mk (v.periodIdeal p r))).mapMatrix using 1
    ext s t
    exact hLL' s t
  have key (x : v.exactPeriodSolutions p w L) : ∃ y : v'.exactPeriodSolutions p w L',
      ∀ t, Ideal.Quotient.mk (v'.periodIdeal p r) (y.val t) =
        g (Ideal.Quotient.mk _ (x.val t)) := by
    choose x' hx' using fun t => Ideal.Quotient.mk_surjective (I := v'.periodIdeal p r)
      (g (Ideal.Quotient.mk _ (x.val t)))
    suffices happ : ∀ t, ∃ z : v'.integer, x' t ^ p = (-(p : v'.integer)) ^ w t * z ∧
        z - (L'ᵀ *ᵥ x') t ∈ v'.periodIdeal p r by
      obtain ⟨y, hy, -⟩ := existsUnique_exactPeriodSolutions_mk_eq hp0' hp1' (by omega) hw hL' x'
        happ
      exact ⟨y, fun t => (hy t).trans (hx' t)⟩
    intro t
    obtain ⟨h, heq⟩ := (periodFrobenius_mk_eq_mk_iff hp0 hp1 hr (hw t) (x.val t)
      ((Lᵀ *ᵥ x.val) t)).2 ⟨_, mem_exactPeriodSolutions_iff_mulVec.1 x.property t, by simp⟩
    have hφ := approximateMap_periodFrobenius hp0 hp1 hp0' hp1' hI η hr ⟨_, h⟩
    rw [heq] at hφ
    refine (periodFrobenius_mk_eq_mk_iff hp0' hp1' hr (hw t) _ _).1 ?_
    have hsum : Ideal.Quotient.mk (v'.periodIdeal p r) ((L'ᵀ *ᵥ x') t) =
        g (Ideal.Quotient.mk _ ((Lᵀ *ᵥ x.val) t)) := by
      simp only [mulVec_apply_eq_sum, transpose_apply, map_sum, map_mul, hx', hLL', g]
    simp only [hx', hsum]
    exact ⟨periodFiltration_le_comap_approximateMap hp0 hp1 hp0' hp1' hI η hr _ h, hφ.symm⟩
  choose y hy using key
  refine ⟨⟨y, fun a b hab => Subtype.ext <|
    eq_of_mem_exactPeriodSolutions hp0 hp1 (by omega) hw hL a.property b.property fun t => ?_⟩, hy⟩
  rw [← Ideal.Quotient.eq]
  apply approximateMap_injective hp0 hp1 hp0' hp1' hI η
  exact (hy a t).symm.trans ((congrArg (fun z => Ideal.Quotient.mk _ (z.val t)) hab).trans (hy b t))

end Approximate

section Extension

variable {K P E F Γ ΓP ΓE ΓF : Type*} [Field K] [Field P] [Field E] [Field F]
  [Algebra K P] [Algebra K E] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero ΓP]
  [LinearOrderedCommGroupWithZero ΓE] [LinearOrderedCommGroupWithZero ΓF]
  {v : Valuation K Γ} {t : Valuation P ΓP} {u : Valuation E ΓE} {w : Valuation F ΓF}
  [v.HasExtension t] [v.HasExtension u] [v.HasExtension w]
  {p r : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {wt : ι → ℕ}

section Exact

variable [DecidableEq ι] [HenselianLocalRing v.integer] [IsDiscreteValuationRing v.integer]
  [Algebra.IsAlgebraic K E] (hp0 : (p : K) ≠ 0) (hp1 : v (p : K) < 1) (hr : r + 1 < p)
  (hw : ∀ t, wt t ≤ r) {L : Matrix ι ι v.integer} (hL : IsUnit L)

include hp0 hp1 hr hw hL in
/-- **Approximate integral maps capture all exact solutions.** Let `P / K` be a finite extension
inside `F` containing the coordinates of all exact solutions over `F`, for an invertible matrix
over the henselian discrete valuation ring of `K`. If there is an approximate integral map from
`P` to an algebraic extension `E / K`, then under every `K`-embedding `E → F` the image of `E`
contains all these coordinates. -/
theorem exactPeriodSolutions_mem_fieldRange_of_approximate [FiniteDimensional K P]
    (j : P →ₐ[K] F) (f : E →ₐ[K] F)
    (hj : ∀ (x : w.exactPeriodSolutions p wt (L.map (algebraMap v.integer w.integer))) s,
      (x.val s : F) ∈ j.fieldRange)
    {I : Ideal u.integer} (hI : I ≤ Ideal.span {(p : u.integer)} * u.periodIdeal p r)
    (η : t.integer →ₐ[v.integer] u.integer ⧸ I)
    (x : w.exactPeriodSolutions p wt (L.map (algebraMap v.integer w.integer))) (s : ι) :
    (x.val s : F) ∈ f.fieldRange := by
  have : HenselianLocalRing v.valuationSubring := ‹HenselianLocalRing v.integer›
  have hpP : (p : P) ≠ 0 := by simpa using (algebraMap K P).injective.ne hp0
  have hpE : (p : E) ≠ 0 := by simpa using (algebraMap K E).injective.ne hp0
  have hpF : (p : F) ≠ 0 := by simpa using (algebraMap K F).injective.ne hp0
  have htp : t (p : P) < 1 := by simpa using (HasExtension.val_map_lt_one_iff v t (p : K)).2 hp1
  have hup : u (p : E) < 1 := by simpa using (HasExtension.val_map_lt_one_iff v u (p : K)).2 hp1
  have : IsDiscreteValuationRing t.integer := by
    have : IsDiscreteValuationRing (t.valuationSubring.comap (algebraMap K P)) := by
      rw [HasExtension.comap_valuationSubring_eq v t]
      exact ‹IsDiscreteValuationRing v.integer›
    exact ValuationSubring.isDiscreteValuationRing_of_isDiscreteValuationRing_comap K
      (A := t.valuationSubring)
  have : HenselianLocalRing u.integer := ValuationSubring.henselianLocalRing_of_comap_eq
    (B := u.valuationSubring) (A := v.valuationSubring) (HasExtension.comap_valuationSubring_eq v u)
  have hjw (a : P) : j a ∈ w.integer ↔ a ∈ t.integer :=
    (HasExtension.isEquiv_comap_algHom v t w j).le_one_iff_le_one
  have hfw (a : E) : f a ∈ w.integer ↔ a ∈ u.integer :=
    (HasExtension.isEquiv_comap_algHom v u w f).le_one_iff_le_one
  have hLj (s t') : j ((L.map (algebraMap v.integer t.integer) s t' : t.integer) : P) =
      ((L.map (algebraMap v.integer w.integer) s t' : w.integer) : F) := j.commutes _
  have hLf (s t') : f ((L.map (algebraMap v.integer u.integer) s t' : u.integer) : E) =
      ((L.map (algebraMap v.integer w.integer) s t' : w.integer) : F) := f.commutes _
  obtain ⟨e, -⟩ := exists_embedding_exactPeriodSolutions (w := wt) hpP htp hpE hup hr
    hw hI η.toRingHom (L := L.map (algebraMap v.integer t.integer))
    (L' := L.map (algebraMap v.integer u.integer))
    (hL.map (algebraMap v.integer t.integer).mapMatrix) fun s t' =>
      (PeriodTruncation.approximateMap_mk hpP htp hpE hup hI η.toRingHom
        (η.commutes (L s t')).symm).symm
  let φ := f.toRingHom.mapExactPeriodSolutions (p := p) (w := wt) (fun a => (hfw a).2) hLf
  let ψ := j.toRingHom.mapExactPeriodSolutions (p := p) (w := wt) (fun a => (hjw a).2) hLj
  have hψ : Function.Surjective ψ := fun y =>
    (RingHom.mem_range_mapExactPeriodSolutions j.toRingHom hLj hjw y).2 (hj y)
  have := finite_exactPeriodSolutions (v := w) (w := wt)
    (L := L.map (algebraMap v.integer w.integer)) hpF (Fact.out : p.Prime).two_le
    (hL.map (algebraMap v.integer w.integer).mapMatrix)
  -- The composite `exact(F) ≃ exact(P) ↪ exact(E) ↪ exact(F)` is an injection of a finite set.
  have hinj : Function.Injective (φ ∘ e ∘ Function.surjInv hψ) :=
    φ.injective.comp (e.injective.comp (Function.injective_surjInv hψ))
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1 hinj).of_comp x
  exact (RingHom.mem_range_mapExactPeriodSolutions f.toRingHom hLf hfw x).1 ⟨y, hy⟩ s

end Exact

end Extension

section Representation

variable {K E : Type*} {F : Type u} {Γ ΓP ΓE ΓF : Type*} [Field K] [Field E]
  [Field F] [Algebra K E] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero ΓP]
  [LinearOrderedCommGroupWithZero ΓE] [LinearOrderedCommGroupWithZero ΓF]
  {v : Valuation K Γ} {u : Valuation E ΓE} (w : Valuation F ΓF)
  [v.HasExtension u] [v.HasExtension w] [HenselianLocalRing v.integer]
  {p r : ℕ} [Fact p.Prime] {Λ : Type*} [CommRing Λ] [Algebra Λ v.integer] [Algebra Λ w.integer]
  [IsScalarTower Λ v.integer w.integer] {σ : Λ →+* Λ}

omit [HenselianLocalRing v.integer] in
variable (v) in
include v in
/-- A `K`-automorphism fixes the image of a ring acting through the integers of `K`. -/
theorem algEquiv_algebraMap_integer (g : F ≃ₐ[K] F) (c : Λ) :
    g (algebraMap Λ w.integer c) = algebraMap Λ w.integer c := by
  rw [IsScalarTower.algebraMap_apply Λ v.integer w.integer]
  exact g.commutes _

variable (v) in
include v in
/-- Every `K`-automorphism of an algebraic extension preserves a valuation extending a henselian
valuation of `K`, up to equivalence. -/
theorem isEquiv_comap_algEquiv [Algebra.IsAlgebraic K F] (g : F ≃ₐ[K] F) :
    (w.comap (g : F →+* F)).IsEquiv w :=
  have : HenselianLocalRing v.valuationSubring := ‹HenselianLocalRing v.integer›
  HasExtension.isEquiv_comap_algHom v w w g.toAlgHom

open PeriodTruncation in
/-- **Approximate integral embeddings recover the kernel field.** Let `K` be henselian for a
discrete valuation with `0 < v p < 1`, and let `F` be an algebraic closure of `K`. Let `M` be a
finite generating filtered Frobenius module over `Λ`, such as `W(k)`, killed by `p` and supported
in `[0, r]` with `r < p - 1`. Let `L` be the subfield of `F` fixed by the kernel of the Galois
representation on the period solutions `J(M, F)`.

If `E / K` is algebraic and there is an `𝒪_K`-algebra homomorphism `𝒪_L → 𝒪_E ⧸ I`, where every
`x ∈ I` satisfies `v₀ x > 1 + r / (p - 1)`, then `L` embeds in `E` over `K`. For real
`m > 1 + r / (p - 1)` this applies to `I = {x | v₀ x ≥ m}`, by
`Valuation.leIdeal_rpow_le_span_natCast_mul_periodIdeal`. -/
theorem nonempty_algHom_fixedField_ker_homRepresentation [IsAlgClosure K F]
    [IsDiscreteValuationRing v.integer] [Algebra.IsAlgebraic K E]
    (hσ : DeltaRing.IsFrobeniusLift p σ) (hpF : (p : F) ≠ 0) (hwp : w (p : F) < 1)
    (hr : r + 1 < p) (hΛp : (Ideal.span {(p : Λ)}).IsMaximal)
    (M : FilteredFrobeniusModule.{u} σ (p : Λ)) [Module.Finite Λ M] (hM : M.IsGenerating)
    (hpM : ∀ m : M, (p : Λ) • m = 0) (hsupp : M.IsSupportedIn 0 r)
    {t : Valuation (fixedField (homRepresentation hσ hpF hwp hr (isEquiv_comap_algEquiv v w)
      (algEquiv_algebraMap_integer v w) M).ker) ΓP} [v.HasExtension t]
    {I : Ideal u.integer} (hI : I ≤ Ideal.span {(p : u.integer)} * u.periodIdeal p r)
    (η : t.integer →ₐ[v.integer] u.integer ⧸ I) :
    Nonempty (fixedField (homRepresentation hσ hpF hwp hr (isEquiv_comap_algEquiv v w)
      (algEquiv_algebraMap_integer v w) M).ker →ₐ[K] E) := by
  have := IsAlgClosure.isAlgClosed K (K := F)
  have hp0 : (p : K) ≠ 0 := by rintro h; simp [← map_natCast (algebraMap K F), h] at hpF
  have hp1 : v (p : K) < 1 := by
    simpa [hwp] using HasExtension.val_map_lt_one_iff v w (p : K)
  have : CharZero K := charZero_of_map_natCast_lt_one (v := v) hp1 hp0
  have : IsGalois K F := ⟨⟩
  have : HenselianLocalRing w.integer := ValuationSubring.henselianLocalRing_of_comap_eq
    (B := w.valuationSubring) (A := v.valuationSubring) (HasExtension.comap_valuationSubring_eq v w)
  obtain ⟨n, wt, L₀, e, Φ, hwt, hL₀, he, hΦ, hΦe⟩ :=
    exists_exactPeriodSolutions_bijective hσ hpF hwp hr hΛp hM hpM hsupp
  -- The matrix has entries in `Λ`, so its image in the integers of `w` comes from those of `v`.
  let L := L₀.map (algebraMap Λ v.integer)
  generalize hN : L₀.map (algebraMap Λ w.integer) = N at *
  obtain rfl : N = L.map (algebraMap v.integer w.integer) := by
    rw [← hN]
    ext s t
    simp [L, ← IsScalarTower.algebraMap_apply Λ v.integer w.integer]
  have hL : IsUnit L := (Matrix.isUnit_map_iff (algebraMap v.integer w.integer) L).1 hL₀
  have hP := (congrArg fixedField (ker_homRepresentation_eq hσ hpF hwp hr
    (isEquiv_comap_algEquiv v w) (algEquiv_algebraMap_integer v w)
    (fun g s t => g.commutes (L s t : K)) he hΦ hΦe)).trans
      (fixedField_ker_exactPeriodSolutionsPerm _ _)
  have := finite_exactPeriodSolutions (w := wt) hpF (Fact.out : p.Prime).two_le hL₀
  have : FiniteDimensional K (fixedField (homRepresentation hσ hpF hwp hr
      (isEquiv_comap_algEquiv v w) (algEquiv_algebraMap_integer v w) M).ker) := by
    rw [hP]
    exact finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let f : E →ₐ[K] F := IsAlgClosed.lift
  have hle : fixedField (homRepresentation hσ hpF hwp hr (isEquiv_comap_algEquiv v w)
      (algEquiv_algebraMap_integer v w) M).ker ≤ f.fieldRange := by
    conv_lhs => rw [hP]
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨⟨x, s⟩, rfl⟩
    refine exactPeriodSolutions_mem_fieldRange_of_approximate (t := t) hp0 hp1 hr hwt hL
      (val _) f (fun y s' => ?_) hI η x s
    rw [fieldRange_val, hP]
    exact subset_adjoin K _ ⟨(y, s'), rfl⟩
  exact ⟨f.equivFieldRange.symm.toAlgHom.comp (inclusion hle)⟩

end Representation

end Valuation
