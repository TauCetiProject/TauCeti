/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.CompleteEnvelope
public import TauCeti.RingTheory.DeltaRing.QDividedPower.DenominatorSeries
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.DeltaRing.QDividedPower.PowerSeries
import TauCeti.RingTheory.DeltaRing.Subring
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# Denominators of the map from a `q`-divided power envelope to a rationalised one

Let `P` be a `δ`-ring for a prime `p`, with an element `q` and an ideal `J`. The universal
`δ`-algebra `C` over `P` that is derived `(p, [p]_q)`-complete, has no `[p]_q`-torsion, and in which
`[p]_q` divides `φ (J)` is `TauCeti.CompleteEnvelope p ((p) ⊔ ([p]_q)) [p]_q (φ (J) P)`. On it the
`q`-divided powers `γ_q x = φ x / [p]_q - δ x` of the elements `x ∈ J` are defined, and it is
generated, as such an algebra, by these.

Let `D` be a `δ`-ring whose image in a `ℚ`-algebra `K` is derived `p`-complete, for example the
`p`-completed divided power envelope of `P / (q - 1)` if that has no `p`-torsion, with `K = D ⊗ ℚ`.
Give `K⟦X⟧` a `δ`-structure with `δ (1 + X) = 0` for which `D → K⟦X⟧` is a `δ`-map, for example
`TauCeti.DeltaRing.powerSeriesOneAddX` when `K` is a `δ`-ring over `D`. Consider a `δ`-map
`P → K⟦X⟧` with `q ↦ 1 + X`, taking values in the ring `B`
(`TauCeti.QCrys.denominatorSeriesSubalgebra`) of power series with controlled denominators,
for instance in `D⟦X⟧`. If the constant coefficient `a` of the image of every element of `J`
satisfies `a ^ p / p ∈ D`, the map extends uniquely to a `δ`-map `C → B`
(`TauCeti.QCrys.existsUnique_completeEnvelope_algHom`). This rests on `B` being derived
`(p, [p]_q)`-complete: as a `D`-module it is a product of copies of the image of `D`, and
`[p]_q / p` is a unit in it.

By `TauCeti.QCrys.exists_natCast_pow_mul_eq_add_of_mem_denominatorSeriesSubalgebra`, the image of
`C` in `K⟦X⟧ / X ^ n` therefore lies in `p ^ (-N) D⟦X⟧ / X ^ n` for the number
`N = TauCeti.QCrys.denominatorExponent p (n + 1 - p)`, which depends only on `p` and `n`.

## Main results

* `TauCeti.QCrys.isDerivedComplete_denominatorSeriesSubalgebra`,
  `TauCeti.QCrys.isDerivedComplete_sup_denominatorSeriesSubalgebra`: `B` is derived `p`-complete,
  and derived `(p, [p]_q)`-complete.
* `TauCeti.QCrys.existsUnique_completeEnvelope_algHom`: the extension to `C`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix A, Remark A.7.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 16.10, for `q`-divided power envelopes.
-/

public section

open PowerSeries

namespace TauCeti.QCrys

open DeltaRing

variable {p : ℕ} [hp : Fact p.Prime] {D K : Type*} [CommRing D] [CommRing K] [Algebra D K]
  [Algebra ℚ K]

variable (p D K) in
/-- The `D`-module `B` is a product of copies of the image of `D` in `K`: the sequence `(dₙ)`
corresponds to the power series `∑ p ^ (-e_{n + 2 - p}) dₙ X ^ n`. -/
private noncomputable def denominatorSeriesSubalgebraEquiv :
    (ℕ → LinearMap.range (Algebra.linearMap D K)) ≃ₗ[D] denominatorSeriesSubalgebra p D K :=
  have hpow (n : ℕ) : (p : ℚ) ^ denominatorExponent p (n + 2 - p) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hsmul (n : ℕ) (z : K) : (p : K) ^ denominatorExponent p (n + 2 - p) * z =
      (p : ℚ) ^ denominatorExponent p (n + 2 - p) • z := by simp [Algebra.smul_def]
  let e : (ℕ → LinearMap.range (Algebra.linearMap D K)) →ₗ[D] K⟦X⟧ :=
    { toFun := fun d ↦ mk fun n ↦ ((p : ℚ) ^ denominatorExponent p (n + 2 - p))⁻¹ • (d n : K)
      map_add' := fun d d' ↦ by ext; simp
      map_smul' := fun a d ↦ by
        ext
        simp [Algebra.smul_def, PowerSeries.algebraMap_apply, mul_left_comm] }
  have he (d : ℕ → LinearMap.range (Algebra.linearMap D K)) :
      e d ∈ Subalgebra.toSubmodule (denominatorSeriesSubalgebra p D K) :=
    (Subalgebra.mem_toSubmodule _).2 <| mem_denominatorSeriesSubalgebra_iff.2 fun n ↦ by
      obtain ⟨a, ha⟩ := (d n).property
      exact ⟨a, by simpa [e, hsmul, hpow] using ha⟩
  .trans (.ofBijective (e.codRestrict _ he)
    ⟨fun d d' h ↦ funext fun n ↦ Subtype.ext <|
      smul_right_injective K (inv_ne_zero (hpow n)) <| by
        simpa [e] using congrArg (coeff n) (congrArg Subtype.val h), fun f ↦ by
      choose d hd using mem_denominatorSeriesSubalgebra_iff.1
        ((Subalgebra.mem_toSubmodule _).1 f.property)
      refine ⟨fun n ↦ ⟨algebraMap D K (d n), d n, rfl⟩, Subtype.ext <| PowerSeries.ext fun n ↦ ?_⟩
      simp [e, hd, hsmul, hpow]⟩) (Subalgebra.toSubmoduleEquiv _)

/-- If the image of `D` in `K` is derived complete for an ideal `I` of `D`, so is the
`D`-module `B`. When `D → K` is injective the hypothesis says that `D` is derived `I`-complete
(`TauCeti.IsDerivedComplete.of_linearEquiv` for `LinearEquiv.ofInjective`). -/
theorem isDerivedComplete_denominatorSeriesSubalgebra {I : Ideal D}
    (hc : IsDerivedComplete I (LinearMap.range (Algebra.linearMap D K))) :
    IsDerivedComplete I (denominatorSeriesSubalgebra p D K) :=
  (IsDerivedComplete.pi fun _ ↦ hc).of_linearEquiv (denominatorSeriesSubalgebraEquiv p D K)

/-- If the image of `D` in `K` is derived `p`-complete, then `B` is derived `(p, [p]_q)`-complete as
a module over any ring `P` with an element `q` acting as `1 + X`: in `B`, the element `[p]_q` is a
multiple of `p`. -/
theorem isDerivedComplete_sup_denominatorSeriesSubalgebra
    (hc : IsDerivedComplete (Ideal.span {(p : D)}) (LinearMap.range (Algebra.linearMap D K)))
    {P : Type*} [CommRing P] [Algebra P (denominatorSeriesSubalgebra p D K)] {q : P}
    (hq : (algebraMap P (denominatorSeriesSubalgebra p D K) q : K⟦X⟧) = 1 + X) :
    IsDerivedComplete (Ideal.span {(p : P)} ⊔ Ideal.span {qInteger q p})
      (denominatorSeriesSubalgebra p D K) := by
  have hpB : IsDerivedComplete (Ideal.span {(p : denominatorSeriesSubalgebra p D K)})
      (denominatorSeriesSubalgebra p D K) := by
    have h := isDerivedComplete_denominatorSeriesSubalgebra (p := p) hc
    rwa [← isDerivedComplete_map_iff (S := denominatorSeriesSubalgebra p D K), Ideal.map_span,
      Set.image_singleton, map_natCast] at h
  rw [← isDerivedComplete_span_natCast_sup_map_iff (S := denominatorSeriesSubalgebra p D K)]
  refine hpB.of_le (sup_le le_rfl ?_)
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
  refine ⟨⟨_, inv_smul_qInteger_mem_denominatorSeriesSubalgebra⟩, Subtype.ext ?_⟩
  have hqB : (algebraMap P (denominatorSeriesSubalgebra p D K) (qInteger q p) : K⟦X⟧) =
      qInteger (1 + X) p := by
    rw [← hq, map_qInteger, ← Subalgebra.val_apply, map_qInteger, Subalgebra.val_apply]
  rw [hqB, MulMemClass.coe_mul, mul_smul_comm]
  simpa using (inv_natCast_smul_natCast_mul hp.out.ne_zero _).symm

section Envelope

variable [DeltaRing p D] [DeltaRing p K⟦X⟧] {P : Type*} [CommRing P] [DeltaRing p P]
  [Algebra P K⟦X⟧] {q : P} {J : Ideal P}

/-- **The `q`-divided power envelope has bounded denominators.** Let `D` be a `δ`-ring whose
image in the `ℚ`-algebra `K` is derived `p`-complete. Give `K⟦X⟧` a `δ`-structure with
`δ (1 + X) = 0` for which `D → K⟦X⟧` is a `δ`-map, for example
`TauCeti.DeltaRing.powerSeriesOneAddX` when `K` is a `δ`-ring over `D`. Let `P → K⟦X⟧` be a `δ`-map
with `q ↦ 1 + X` and image in `B`. Suppose that `a ^ p / p ∈ D` for the constant coefficient `a`
of the image of every element of `J`. Then there is a unique `δ`-map over `P` with image in `B` from
the universal derived `(p, [p]_q)`-complete `δ`-algebra over `P` without `[p]_q`-torsion in which
`[p]_q` divides `φ (J)`. -/
theorem existsUnique_completeEnvelope_algHom (hE : IsDeltaMap p (algebraMap D K⟦X⟧))
    (hX : delta p (1 + X : K⟦X⟧) = 0)
    (hc : IsDerivedComplete (Ideal.span {(p : D)}) (LinearMap.range (Algebra.linearMap D K)))
    (hP : IsDeltaMap p (algebraMap P K⟦X⟧)) (hq : algebraMap P K⟦X⟧ q = 1 + X)
    (hB : ∀ x, algebraMap P K⟦X⟧ x ∈ denominatorSeriesSubalgebra p D K)
    (hJ : ∀ j ∈ J, (p : ℚ)⁻¹ • constantCoeff (algebraMap P K⟦X⟧ j) ^ p ∈ (algebraMap D K).range) :
    ∃! g : CompleteEnvelope p (Ideal.span {(p : P)} ⊔ Ideal.span {qInteger q p}) (qInteger q p)
        (J.map (frobenius p P)) →ₐ[P] K⟦X⟧,
      IsDeltaMap p g.toRingHom ∧ ∀ x, g x ∈ denominatorSeriesSubalgebra p D K := by
  set B := denominatorSeriesSubalgebra p D K
  -- The `δ`-structure is that of `B.toSubring`, which has the same elements and operations as `B`.
  have hBδ : ∀ x ∈ B.toSubring, delta p x ∈ B.toSubring := fun x hx ↦
    delta_mem_denominatorSeriesSubalgebra hE hX hx
  let _ : DeltaRing p B := subring B.toSubring hBδ
  have hsub : IsDeltaMap p (B.val : B →+* K⟦X⟧) := isDeltaMap_subtype_subring B.toSubring hBδ
  let _ : Algebra P B := ((algebraMap P K⟦X⟧).codRestrict B hB).toAlgebra
  have hval (x : P) : ((algebraMap P B x : B) : K⟦X⟧) = algebraMap P K⟦X⟧ x := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.codRestrict_apply]
  have hPB : IsDeltaMap p (algebraMap P B) := hP.codRestrict B.toSubring hBδ hB
  have hu : IsUnit (qInteger (1 + X : K⟦X⟧) p) :=
    isUnit_qInteger_one_add_X_iff.2 (isUnit_natCast_of_ne_zero ℚ hp.out.ne_zero)
  have hqB : ((algebraMap P B (qInteger q p) : B) : K⟦X⟧) = qInteger (1 + X) p := by
    rw [hval, map_qInteger, hq]
  have hcB := isDerivedComplete_sup_denominatorSeriesSubalgebra hc ((hval q).trans hq)
  have htors (x : B) (hx : algebraMap P B (qInteger q p) * x = 0) : x = 0 := by
    refine Subtype.ext (hu.mul_right_eq_zero.1 ?_)
    rw [← hqB, ← MulMemClass.coe_mul, hx, ZeroMemClass.coe_zero]
  have hdvd (j : P) (hj : j ∈ J.map (frobenius p P)) :
      algebraMap P B (qInteger q p) ∣ algebraMap P B j := by
    suffices h : J.map (frobenius p P) ≤
        (Ideal.span {algebraMap P B (qInteger q p)}).comap (algebraMap P B) from
      Ideal.mem_span_singleton.1 (h hj)
    refine Ideal.map_le_iff_le_comap.2 fun j hj ↦ Ideal.mem_span_singleton.2
      ⟨⟨_, add_mem (gamma_mem_denominatorSeriesSubalgebra hE hX (hB j) (hJ j hj))
        (delta_mem_denominatorSeriesSubalgebra hE hX (hB j))⟩, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, hqB, hval, hP.map_frobenius, qInteger_one_add_X_mul_gamma_add_delta]
  let ι : B →ₐ[P] K⟦X⟧ := { (B.val : B →+* K⟦X⟧) with commutes' := hval }
  refine ⟨ι.comp (CompleteEnvelope.lift hcB htors hdvd hPB),
    ⟨hsub.comp (CompleteEnvelope.isDeltaMap_lift hcB htors hdvd hPB), fun x ↦ Subtype.property _⟩,
    fun g ⟨hg, hgB⟩ ↦ ?_⟩
  let g' : CompleteEnvelope p (Ideal.span {(p : P)} ⊔ Ideal.span {qInteger q p}) (qInteger q p)
      (J.map (frobenius p P)) →ₐ[P] B :=
    { g.toRingHom.codRestrict B hgB with commutes' := fun x ↦ Subtype.ext (g.commutes x) }
  have hg' : IsDeltaMap p g'.toRingHom := hg.codRestrict B.toSubring hBδ hgB
  have h := CompleteEnvelope.algHom_ext (g := g')
    (fun _ hf ↦ (hcB.bijective hf).injective) htors hg'
    (CompleteEnvelope.isDeltaMap_lift hcB htors hdvd hPB)
  exact AlgHom.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun h x)

end Envelope

end TauCeti.QCrys
