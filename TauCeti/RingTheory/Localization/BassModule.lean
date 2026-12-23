/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.Module.LocalizedModule.Sequential
public import TauCeti.RingTheory.Flat.Balanced.BassModule

/-!
# Bass modules of sequences of denominators

Over a commutative ring, the Bass module of a sequence of denominators is the localized ring
as a module, provided every denominator divides a finite product in every tail. The class of
an element at stage `n` is the fraction with that numerator and the first `n` terms as
denominator. In particular a constant sequence with value `r` presents the localization at `r`.
Written out, the presentation is the free resolution `0 → ⨁ₙ R → ⨁ₙ R → S⁻¹R → 0` with
`eₙ ↦ eₙ - a n • eₙ₊₁` and `eₙ ↦ 1 / (a 0 ⋯ a (n - 1))`
(`TauCeti.BassModule.exact_bassDiff_linearCombination_mk'`).

The equivalence compares the Bass colimit of right multiplications
(`TauCeti.BassModule.isColimitCocone`) with the colimit of scalar multiplications computing
localization (`LinearMap.localizationSequentialCoconeIsColimit`).
-/

public section

open CategoryTheory Limits Finset

namespace TauCeti.BassModule

universe u

variable {R : Type u} [CommRing R]

private noncomputable def diagramIsoSmulSequence (b : ℕ → R) :
    diagram b ≅ (ModuleCat.of R R).smulSequence b :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    (NatTrans.ofSequence (F := diagram b) (G := (ModuleCat.of R R).smulSequence b)
      (fun _ ↦ 𝟙 _) fun i ↦ by
        simp only [diagram, ModuleCat.smulSequence, Functor.ofSequence_map_homOfLE_succ,
          Category.comp_id, Category.id_comp]
        ext
        simp [mul_comm]).naturality f

variable {S : Submonoid R} (a : ℕ → S)
  (h : ∀ (i : ℕ) (s : S), ∃ j ≥ i, (s : R) ∣ ∏ k ∈ Ico i j, (a k : R))

private noncomputable def localizationIso :
    ModuleCat.of R (BassModule fun n ↦ (a n : R)) ≅ ModuleCat.of R (Localization S) :=
  IsColimit.coconePointsIsoOfNatIso (isColimitCocone _)
    ((Algebra.linearMap R (Localization S)).localizationSequentialCoconeIsColimit a h)
    (diagramIsoSmulSequence _)

variable (L : Type*) [CommRing L] [Algebra R L]

/-- A Bass module whose successive denominator products are cofinal in every tail is linearly
equivalent to the localization. -/
noncomputable def localizationEquiv [IsLocalization S L] :
    BassModule (fun n ↦ (a n : R)) ≃ₗ[R] L :=
  (localizationIso a h).toLinearEquiv.trans
    (IsLocalization.algEquiv S (Localization S) L).toLinearEquiv

/-- At stage `n`, the denominator is the product of the preceding terms. -/
@[simp]
theorem localizationEquiv_ι [IsLocalization S L] (n : ℕ) (x : R) :
    localizationEquiv a h L (ι (fun k ↦ (a k : R)) n x) =
      IsLocalization.mk' L x (∏ k ∈ range n, a k) := by
  have he := IsColimit.comp_coconePointsIsoOfNatIso_hom (isColimitCocone _)
    ((Algebra.linearMap R (Localization S)).localizationSequentialCoconeIsColimit a h)
    (diagramIsoSmulSequence _) n
  have hleg : (localizationIso a h).hom (ι (fun k ↦ (a k : R)) n x) =
      IsLocalization.mk' (Localization S) x (∏ k ∈ range n, a k) := by
    rw [cocone_ι_app] at he
    -- The comparison of diagrams is the identity on the copy of R at each stage.
    exact (congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R (Localization S) ↦ f x) he).trans
      (LinearMap.localizationSequentialCocone_algebraLinearMap_ι_app a n x)
  exact (congrArg (IsLocalization.algEquiv S (Localization S) L) hleg).trans
    (IsLocalization.algEquiv_mk' _ _)

/-- Through `localizationEquiv`, the quotient map onto the Bass module sends the basis vector `eₙ`
to the inverse of the product of the first `n` denominators. -/
theorem localizationEquiv_comp_mkQ [IsLocalization S L] :
    (localizationEquiv a h L).toLinearMap ∘ₗ (bassRelations fun n ↦ (a n : R)).mkQ =
      Finsupp.linearCombination R fun n ↦ IsLocalization.mk' L 1 (∏ k ∈ range n, a k) := by
  refine Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Submodule.mkQ_apply, ← ι_apply, LinearEquiv.coe_toLinearMap, localizationEquiv_ι,
    Finsupp.linearCombination_single, one_smul]

include h in
/-- The inverses of the products `a 0 ⋯ a (n - 1)` generate the localization as a module, if every
denominator divides a finite product in every tail of `a`. -/
theorem surjective_linearCombination_mk' [IsLocalization S L] :
    Function.Surjective
      (Finsupp.linearCombination R fun n ↦ IsLocalization.mk' L 1 (∏ k ∈ range n, a k)) := by
  rw [← localizationEquiv_comp_mkQ a h L, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective]
  exact Submodule.mkQ_surjective _

include h in
/-- The relations between the inverses of the products `a 0 ⋯ a (n - 1)` in the localization are
generated by `eₙ - a n • eₙ₊₁`, if every denominator divides a finite product in every tail of `a`.
With `TauCeti.bassDiff_injective` and
`TauCeti.BassModule.surjective_linearCombination_mk'`, this is a free resolution of the
localization of length one. -/
theorem exact_bassDiff_linearCombination_mk' [IsLocalization S L] :
    Function.Exact (bassDiff fun n ↦ (a n : R))
      (Finsupp.linearCombination R fun n ↦ IsLocalization.mk' L 1 (∏ k ∈ range n, a k)) := by
  rw [← localizationEquiv_comp_mkQ a h L, LinearEquiv.postcomp_exact_iff_exact,
    LinearMap.exact_iff, Submodule.ker_mkQ, bassRelations_def]

variable (r : R) [IsLocalization.Away r L]

/-- Bass's module for the constant sequence `r` is the localization away from `r`. -/
noncomputable def localizationAwayEquiv : BassModule (fun _ ↦ r) ≃ₗ[R] L :=
  localizationEquiv (fun _ ↦ (⟨r, Submonoid.mem_powers r⟩ : Submonoid.powers r)) (by
    rintro i ⟨_, n, rfl⟩
    exact ⟨i + n, Nat.le_add_right _ _, by simp⟩) L

/-- The constant-sequence equivalence sends `x` at stage `n` to `x / rⁿ`. -/
@[simp]
theorem localizationAwayEquiv_ι (n : ℕ) (x : R) :
    localizationAwayEquiv L r (ι (fun _ ↦ r) n x) =
      IsLocalization.mk' L x (⟨r ^ n, n, rfl⟩ : Submonoid.powers r) := by
  simp [localizationAwayEquiv]

end TauCeti.BassModule
