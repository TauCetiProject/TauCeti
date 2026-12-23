/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Surjective
public import TauCeti.RingTheory.Perfectoid.PadicTest.ZariskiDescent
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Restrict

/-!
# Zariski descent for the generic rings of Hodge–Tate pairs

The coefficients `(S, M) ↦ T = S[1/p]` on Hodge–Tate pairs have partitions along the rings `S`
(`TauCeti.PadicTest.HodgeTatePair.hasPartitions_genericAddCommGrp`): a pair `(S, T ^ r)` is cut
along an idempotent of `S` by cutting its test and keeping its rank. As on tests, they have
Zariski descent for the rings `T` (`TauCeti.PadicTest.HodgeTatePair.hasZariskiDescent_generic`).
The projection `B_{S,M} → T` is onto with kernel of square zero, so it reflects units, and the
coefficients also have Zariski descent for the rings `B_{S,M}` of `pairAlg`
(`TauCeti.PadicTest.HodgeTatePair.hasZariskiDescent_pairAlg`).

## Main results

* `TauCeti.PadicTest.HodgeTatePair.hasPartitions_genericAddCommGrp`: `(S, M) ↦ S[1/p]` has
  partitions along the rings `S`.
* `TauCeti.PadicTest.HodgeTatePair.hasZariskiDescent_generic`: Zariski descent for the rings
  `S[1/p]`.
* `TauCeti.PadicTest.HodgeTatePair.hasZariskiDescent_pairAlg`: Zariski descent for the rings
  `B_{S,M}`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: declaration
  `New.Variety.HodgeTatePair.hasPartitions_scalarCoeff`, whose cut pair and factorization are
  adapted here.
-/

public section

noncomputable section

universe t t' u

open CategoryTheory Abelian WittVector

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- If `l` sends `m` to a vector with first component `0`, then `l ≫ s` sends `m` where `s` sends
the second component. -/
theorem comp_modHom_of_fst_eq_zero {P Q W : HodgeTatePair p R} (l : P ⟶ Q) (s : Q ⟶ W)
    {m : P.FreeModule} (h : (l.modHom m).fst = 0) :
    (l ≫ s).modHom m = s.modHom (l.modHom m).snd := by
  rw [comp_modHom_apply, h, map_zero, zero_add]

variable (p R) in
/-- The generic rings `(S, M) ↦ S[1/p]` of Hodge–Tate pairs have partitions along the rings `S`: a
pair is cut along an idempotent by cutting its test and keeping its rank. -/
theorem hasPartitions_genericAddCommGrp :
    HasPartitions (forgetTest p R ⋙ ringFunctor) (genericAddCommGrp p R) where
  exists_quotient {P e} he h1 := by
    obtain ⟨d, f, hfe, hsurj, hker, huniv⟩ := P.test.exists_quotient e he h1
    obtain ⟨l, ⟨hlt, hl⟩, -⟩ :=
      existsUnique_hom (P := P) (Q := ⟨d, P.rank⟩) f fun i ↦ (0, Pi.single i 1)
    subst hlt
    have hls (Q : HodgeTatePair p R) (s : (⟨d, P.rank⟩ : HodgeTatePair p R) ⟶ Q)
        (i : Fin P.rank) : (l ≫ s).modHom (Pi.single i 1) = s.modHom (Pi.single i 1) := by
      rw [comp_modHom_of_fst_eq_zero l s (by rw [hl i]), hl i]
    refine ⟨⟨d, P.rank⟩, l, hfe, hsurj, hker, fun Q g hg ↦ ?_⟩
    obtain ⟨g₀, hg₀, hg₀u⟩ := huniv Q.test g.testHom hg
    -- A map out of the cut pair is given by a map of tests and the images of the basis.
    refine (existsUnique_congr fun s ↦ ⟨fun ⟨hs, hsv⟩ ↦ ?_, fun hs ↦ ⟨?_, fun i ↦ ?_⟩⟩).1
      (existsUnique_hom (P := ⟨d, P.rank⟩) (Q := Q) g₀ fun i ↦ g.modHom (Pi.single i 1))
    · refine (existsUnique_hom (P := P) (Q := Q) g.testHom
        fun i ↦ g.modHom (Pi.single i 1)).unique ⟨?_, fun i ↦ ?_⟩ ⟨rfl, fun _ ↦ rfl⟩
      · rw [comp_testHom, hs]
        exact hg₀
      · rw [hls Q s i]
        exact hsv i
    · refine hg₀u _ ?_
      rw [← hs, comp_testHom, PadicTest.comp_def]
    · rw [← hs, hls Q s i]
  bijective_prod π₁ π₂ hπ := bijective_prod_genericRing π₁.testHom π₂.testHom hπ

variable {k : Type u} [CommRing k]

/-- **Zariski descent for the generic rings of Hodge–Tate pairs.** The coefficients
`(S, M) ↦ S[1/p]`, raised to the universe of the category of pairs, have Zariski descent for the
rings `S[1/p]`. -/
theorem hasZariskiDescent_generic (ψ : k →+* Localization.Away (p : R))
    [HasExt.{t} (HodgeTatePair p R ⥤ AddCommGrpCat.{u + 1})]
    [∀ X : HodgeTatePair p R ⥤ Type (u + 1), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{u + 1})] :
    HasZariskiDescent.{t} ((forgetTest p R ⋙ genericAlgFunctor ψ) ⋙
        forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
      (genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  hasZariskiDescent_genericAlgFunctor.{t, t', u, u, u + 1, u} (forgetTest p R) ψ
    (hasPartitions_genericAddCommGrp p R).ulift

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (ρ : k →+* fontaineThickening R p 2)

/-- **Zariski descent on the rings `B_{S,M}`.** The coefficients `(S, M) ↦ S[1/p]`, raised to the
universe of the category of pairs, have Zariski descent for the rings `B_{S,M}` of `pairAlg`: the
projection `B_{S,M} → T` is onto with kernel of square zero, so it reflects units. -/
theorem hasZariskiDescent_pairAlg
    [HasExt.{t} (HodgeTatePair p R ⥤ AddCommGrpCat.{u + 1})]
    [∀ X : HodgeTatePair p R ⥤ Type (u + 1), HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{u + 1})] :
    HasZariskiDescent.{t} (pairAlg hker hτ ρ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
      (genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  let η := Functor.whiskerRight (pairAlgToGeneric hker hτ ρ)
    (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})
  have hη (P : HodgeTatePair p R) (x : P.pairRing) : (η.app P).hom x = P.pairRingToGeneric x :=
    pairAlgToGeneric_app_apply hker hτ ρ P x
  refine (hasZariskiDescent_generic.{t, t'} _).of_surjective η (fun P y ↦ ?_) fun P x hx ↦ ?_
  · obtain ⟨x, hx⟩ := P.pairRingToGeneric_surjective y
    exact ⟨x, (hη P x).trans hx⟩
  · exact (RingHom.isLocalHom_of_ker_sq_eq_bot P.pairRingToGeneric_surjective
      P.ker_pairRingToGeneric_sq_eq_bot).map_nonunit x ((congrArg IsUnit (hη P x)).mp hx)

end TauCeti.PadicTest.HodgeTatePair
