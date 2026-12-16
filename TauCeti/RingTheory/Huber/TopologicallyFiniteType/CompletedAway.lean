/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicRing.CompletedAway
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Flat

import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Saturated

/-!
# Completed localisations of algebras topologically of finite presentation

Let `O` be a complete valuation ring of rank one with pseudouniformiser `ϖ`
(`TauCeti.Huber.IsCompleteRankOneBase O ϖ`), not necessarily noetherian, and let `A` be an
`O`-algebra topologically of finite presentation. For `f ∈ A`, the *completed localisation*
`A⟨f⁻¹⟩` is the `ϖ`-adic completion of the localisation `A_f`. It is the ring of functions on the
open formal subscheme `D(f)` of `Spf A`, and the restriction maps of the structure sheaf of an
admissible formal scheme are the maps `A → A⟨f⁻¹⟩`.

This file shows that `A⟨f⁻¹⟩` is again topologically of finite presentation over `O`, and that it
is flat over `A` (Bosch–Lütkebohmert I, §1, Lemma 1.6 and the description of `A⟨f⁻¹⟩` before
Proposition 1.7). No noetherian hypothesis is made, and `A` may have `ϖ`-torsion.

## Main results

* `TauCeti.Huber.IsTopologicallyFinitePresentation.adicCompletion_localizationAway`: the
  `ϖ`-adic completion of `A_f` is topologically of finite presentation over `O`.
* `TauCeti.Huber.IsTopologicallyFinitePresentation.flat_adicCompletion_localizationAway`: it is
  flat over `A`.
* `TauCeti.Huber.IsTopologicallyFinitePresentation.completedAway_flat`: when `A` carries its
  `ϖ`-adic topology, the completed localisation `TauCeti.AdicRing.CompletedAway A f` is flat over
  `A`.

## Implementation notes

Write `A` as a quotient of `O⟨X₁, …, Xₙ⟩ = lim_m (O ⧸ ϖ^m)[X₁, …, Xₙ]` by a finitely generated ideal
`𝔞`, and choose `g ∈ O⟨X⟩` mapping to `f`. The algebra `C = O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)` is
topologically of finite presentation, hence `ϖ`-adically complete. Sending `Xᵢ` to the image of
`Xᵢ` and `Y` to `f⁻¹` gives a map `C → A⟨f⁻¹⟩`. Its inverse is the map out of the completion
`A⟨f⁻¹⟩` into the complete ring `C` extending `A_f → C`, which exists because `f = g` is a unit in
`C`. Both composites are identities because maps out of an adic completion into a separated ring
are determined on the uncompleted ring.

Flatness then follows from Bosch–Lütkebohmert's criterion
`TauCeti.Huber.IsTopologicallyFinitePresentation.flat_iff_forall_flat_quotient`: modulo `ϖ ^ m`,
the completion `A⟨f⁻¹⟩` is the localisation `A_f ⧸ ϖ ^ m A_f`, which is flat over `A ⧸ ϖ ^ m A`.

## References

* S. Bosch and W. Lütkebohmert, *Formal and rigid geometry. I. Rigid spaces*, Math. Ann. 295
  (1993), §1, Lemma 1.6 and the paragraph before Proposition 1.7, pp. 295–296.
-/

public section

open AdicCompletion

namespace TauCeti.Huber

variable {O : Type*} [CommRing O] (ϖ : O)

/-- The restricted power-series algebra `O⟨X₁, …, Xₙ⟩`, in its inverse-limit form
`lim_m (O ⧸ ϖ ^ m)[X₁, …, Xₙ]`. -/
private abbrev PolyCompletion (n : ℕ) : Type _ :=
  AdicCompletion ((Ideal.span {ϖ}).map (MvPolynomial.C (σ := Fin n) (R := O)))
    (MvPolynomial (Fin n) O)

/-- The variable `Xᵢ` of `O⟨X₁, …, Xₙ⟩`. -/
private noncomputable abbrev polyX {n : ℕ} (i : Fin n) : PolyCompletion ϖ n :=
  algebraMap (MvPolynomial (Fin n) O) (PolyCompletion ϖ n) (MvPolynomial.X i)

/-- An `O`-algebra homomorphism out of `O⟨X₁, …, Xₙ⟩` into a `ϖ`-adically separated `O`-algebra
is determined by its values on the variables. -/
private theorem polyCompletion_algHom_ext {T : Type*} [CommRing T] [Algebra O T]
    [IsHausdorff (Ideal.span {algebraMap O T ϖ}) T] {n : ℕ} {φ₁ φ₂ : PolyCompletion ϖ n →ₐ[O] T}
    (h : ∀ i, φ₁ (polyX ϖ i) = φ₂ (polyX ϖ i)) :
    φ₁ = φ₂ :=
  AdicCompletion.mvPolynomial_algHom_ext (Submodule.fg_span_singleton ϖ)
    (by rw [Ideal.map_span, Set.image_singleton]) h

variable {A : Type*} [CommRing A] [Algebra O A]

section Presentation

variable {n : ℕ}

/-- The inclusion `O⟨X₁, …, Xₙ⟩ → O⟨X₁, …, Xₙ, Y⟩`. -/
private noncomputable def renameCastSucc (n : ℕ) :
    PolyCompletion ϖ n →ₐ[O] PolyCompletion ϖ (n + 1) :=
  mapₐ (MvPolynomial.rename (R := O) Fin.castSucc) <| by
    simp [Ideal.map_span]

/-- The variable `Y` of `O⟨X₁, …, Xₙ, Y⟩`. -/
private noncomputable abbrev varY (n : ℕ) : PolyCompletion ϖ (n + 1) :=
  polyX ϖ (Fin.last n)

private theorem renameCastSucc_polyX (i : Fin n) :
    renameCastSucc ϖ n (polyX ϖ i) = polyX ϖ i.castSucc := by
  simp [renameCastSucc, AdicCompletion.algebraMap_apply]

/-- The ideal `(𝔞, g Y - 1)` of `O⟨X₁, …, Xₙ, Y⟩` presenting the completed localisation, where
`𝔞` is the kernel of `π`. -/
private noncomputable def presentationIdeal (π : PolyCompletion ϖ n →ₐ[O] A)
    (g : PolyCompletion ϖ n) : Ideal (PolyCompletion ϖ (n + 1)) :=
  (RingHom.ker (π : PolyCompletion ϖ n →+* A)).map
      (renameCastSucc ϖ n : PolyCompletion ϖ n →+* PolyCompletion ϖ (n + 1)) ⊔
    Ideal.span {renameCastSucc ϖ n g * varY ϖ n - 1}

private theorem fg_presentationIdeal {π : PolyCompletion ϖ n →ₐ[O] A}
    (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG)
    (g : PolyCompletion ϖ n) : (presentationIdeal ϖ π g).FG :=
  Submodule.FG.sup (Ideal.FG.map hker _) (Submodule.fg_span_singleton _)

/-- The `ϖ`-adic completion `A⟨f⁻¹⟩` of `A_f`. -/
private abbrev AwayCompletion (f : A) : Type _ :=
  AdicCompletion ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A (Localization.Away f)))
    (Localization.Away f)

private theorem map_algebraMap_eq (f : A) :
    ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A (Localization.Away f))).map
        (algebraMap (Localization.Away f) (AwayCompletion ϖ f)) =
      Ideal.span {algebraMap O (AwayCompletion ϖ f) ϖ} := by
  simp [Ideal.map_span, ← IsScalarTower.algebraMap_apply]

private theorem fg_map_algebraMap (f : A) :
    ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A (Localization.Away f))).FG :=
  Ideal.FG.map (Submodule.fg_span_singleton _) _

private instance isAdicComplete_awayCompletion (f : A) :
    IsAdicComplete (Ideal.span {algebraMap O (AwayCompletion ϖ f) ϖ}) (AwayCompletion ϖ f) :=
  map_algebraMap_eq ϖ f ▸ AdicCompletion.isAdicComplete_self _ (fg_map_algebraMap ϖ f)

/-- The values `π(X₁), …, π(Xₙ), f⁻¹` in `A_f`. -/
private noncomputable def awayPoint (π : PolyCompletion ϖ n →ₐ[O] A) (f : A) :
    Fin (n + 1) → Localization.Away f :=
  Fin.snoc (α := fun _ ↦ Localization.Away f) (fun i ↦ algebraMap A _ (π (polyX ϖ i)))
    (IsLocalization.Away.invSelf f)

/-- The map `O⟨X₁, …, Xₙ, Y⟩ → A⟨f⁻¹⟩` sending `Xᵢ` to `π(Xᵢ)` and `Y` to `f⁻¹`. -/
private noncomputable def toAway (π : PolyCompletion ϖ n →ₐ[O] A) (f : A) :
    PolyCompletion ϖ (n + 1) →ₐ[O] AwayCompletion ϖ f :=
  mapₐ (MvPolynomial.aeval (awayPoint ϖ π f)) <| by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      ← IsScalarTower.algebraMap_apply]
    simp

private theorem toAway_polyX (π : PolyCompletion ϖ n →ₐ[O] A) (f : A) (i : Fin (n + 1)) :
    toAway ϖ π f (polyX ϖ i) =
      algebraMap (Localization.Away f) (AwayCompletion ϖ f) (awayPoint ϖ π f i) := by
  simp [toAway, AdicCompletion.algebraMap_apply]

private theorem toAway_comp_renameCastSucc (π : PolyCompletion ϖ n →ₐ[O] A) (f : A) :
    (toAway ϖ π f).comp (renameCastSucc ϖ n) =
      (IsScalarTower.toAlgHom O A (AwayCompletion ϖ f)).comp π :=
  polyCompletion_algHom_ext ϖ fun i ↦ by
    simp [renameCastSucc_polyX, toAway_polyX, awayPoint, ← IsScalarTower.algebraMap_apply]

private theorem toAway_renameCastSucc (π : PolyCompletion ϖ n →ₐ[O] A) (f : A)
    (x : PolyCompletion ϖ n) :
    toAway ϖ π f (renameCastSucc ϖ n x) = algebraMap A (AwayCompletion ϖ f) (π x) :=
  congr($(toAway_comp_renameCastSucc ϖ π f) x)

private theorem presentationIdeal_le_ker {π : PolyCompletion ϖ n →ₐ[O] A} {f : A}
    {g : PolyCompletion ϖ n} (hg : π g = f) :
    presentationIdeal ϖ π g ≤ RingHom.ker
      (toAway ϖ π f : PolyCompletion ϖ (n + 1) →+* AwayCompletion ϖ f) := by
  refine sup_le (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_) ?_
  · rw [RingHom.mem_ker, RingHom.coe_coe] at hx
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, RingHom.coe_coe, toAway_renameCastSucc,
      hx, _root_.map_zero]
  · simp only [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      RingHom.coe_coe, map_sub, map_mul, map_one, sub_eq_zero, toAway_renameCastSucc, hg,
      toAway_polyX, awayPoint, Fin.snoc_last]
    rw [IsScalarTower.algebraMap_apply A (Localization.Away f), ← map_mul]
    simp

/-- The presented algebra `O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)`. -/
private abbrev Presented (π : PolyCompletion ϖ n →ₐ[O] A) (g : PolyCompletion ϖ n) : Type _ :=
  PolyCompletion ϖ (n + 1) ⧸ presentationIdeal ϖ π g

/-- The map `O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1) → A⟨f⁻¹⟩`. -/
private noncomputable def presentedToAway {π : PolyCompletion ϖ n →ₐ[O] A} {f : A}
    {g : PolyCompletion ϖ n} (hg : π g = f) : Presented ϖ π g →ₐ[O] AwayCompletion ϖ f :=
  Ideal.Quotient.liftₐ _ (toAway ϖ π f) fun _ hx ↦ presentationIdeal_le_ker ϖ hg hx

private theorem presentedToAway_mk {π : PolyCompletion ϖ n →ₐ[O] A} {f : A}
    {g : PolyCompletion ϖ n} (hg : π g = f) (x : PolyCompletion ϖ (n + 1)) :
    presentedToAway ϖ hg (Ideal.Quotient.mk _ x) = toAway ϖ π f x :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

/-- The map `A = O⟨X₁, …, Xₙ⟩ ⧸ 𝔞 → O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)`. -/
private noncomputable def ofPresented {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (g : PolyCompletion ϖ n) : A →ₐ[O] Presented ϖ π g :=
  (Ideal.quotientMapₐ (presentationIdeal ϖ π g) (renameCastSucc ϖ n)
    (Ideal.map_le_iff_le_comap.mp le_sup_left)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom

private theorem ofPresented_apply {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (g x : PolyCompletion ϖ n) :
    ofPresented ϖ hπ g (π x) = Ideal.Quotient.mk _ (renameCastSucc ϖ n x) := by
  simp [ofPresented]

private theorem ofPresented_mul_varY {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) {f : A} {g : PolyCompletion ϖ n} (hg : π g = f) :
    ofPresented ϖ hπ g f * Ideal.Quotient.mk _ (varY ϖ n) = 1 := by
  rw [← hg, ofPresented_apply, ← map_mul, Ideal.Quotient.mk_eq_one_iff_sub_mem]
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- The map `A_f → O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)` extending `ofPresented`. -/
private noncomputable def awayToPresented {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) {f : A} {g : PolyCompletion ϖ n} (hg : π g = f) :
    Localization.Away f →ₐ[O] Presented ϖ π g :=
  IsLocalization.Away.liftAlgHom f (f := ofPresented ϖ hπ g)
    (IsUnit.of_mul_eq_one _ (ofPresented_mul_varY ϖ hπ hg))

private theorem awayToPresented_algebraMap {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) {f : A} {g : PolyCompletion ϖ n} (hg : π g = f) (a : A) :
    awayToPresented ϖ hπ hg (algebraMap A _ a) = ofPresented ϖ hπ g a := by
  simp [awayToPresented]

private theorem awayToPresented_invSelf {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) {f : A} {g : PolyCompletion ϖ n} (hg : π g = f) :
    awayToPresented ϖ hπ hg (IsLocalization.Away.invSelf f) = Ideal.Quotient.mk _ (varY ϖ n) := by
  -- Both sides are inverses of the image of `f`.
  refine left_inv_eq_right_inv (a := awayToPresented ϖ hπ hg (algebraMap A _ f)) ?_ ?_
  · rw [← map_mul, mul_comm]
    simp
  · simpa [awayToPresented_algebraMap] using ofPresented_mul_varY ϖ hπ hg

variable [IsDomain O] [ValuationRing O] [TopologicalSpace O] [NonarchimedeanRing O]
  [IsCompleteRankOneBase O ϖ]

omit [IsDomain O] [ValuationRing O] in
/-- `O⟨X₁, …, Xₙ⟩` is topologically of finite presentation, in its inverse-limit form. -/
private theorem isTopologicallyFinitePresentation_polyCompletion (n : ℕ) :
    IsTopologicallyFinitePresentation O (PolyCompletion ϖ n) :=
  isTopologicallyFinitePresentation_adicCompletion_mvPolynomial
    (IsCompleteRankOneBase.isAdic (O := O) (ϖ := ϖ)) (Submodule.fg_span_singleton ϖ) n

omit [IsDomain O] [ValuationRing O] in
private theorem isTopologicallyFinitePresentation_presented {π : PolyCompletion ϖ n →ₐ[O] A}
    (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG) (g : PolyCompletion ϖ n) :
    IsTopologicallyFinitePresentation O (Presented ϖ π g) :=
  (isTopologicallyFinitePresentation_polyCompletion ϖ (n + 1)).quotient
    (fg_presentationIdeal ϖ hker g)

/-- The inverse map `A⟨f⁻¹⟩ → O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)`, extending `awayToPresented` to the
completion of `A_f`; it exists because the target is `ϖ`-adically complete. -/
private noncomputable def awayToPresented' {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG) {f : A}
    {g : PolyCompletion ϖ n}
    (hg : π g = f) : AwayCompletion ϖ f →ₐ[O] Presented ϖ π g :=
  haveI := (isTopologicallyFinitePresentation_presented ϖ hker g).isAdicComplete ϖ
  { AdicCompletion.liftOfComplete (J := Ideal.span {algebraMap O (Presented ϖ π g) ϖ})
      (awayToPresented ϖ hπ hg : Localization.Away f →+* Presented ϖ π g) (by
        rw [Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton,
          ← IsScalarTower.algebraMap_apply]
        simp) with
    commutes' := fun r ↦ by
      simp [AdicCompletion.algebraMap_apply, AdicCompletion.liftOfComplete_of] }

private theorem awayToPresented'_algebraMap {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG) {f : A}
    {g : PolyCompletion ϖ n}
    (hg : π g = f) (x : Localization.Away f) :
    awayToPresented' ϖ hπ hker hg (algebraMap _ (AwayCompletion ϖ f) x) =
      awayToPresented ϖ hπ hg x := by
  simp [awayToPresented', AdicCompletion.algebraMap_apply, AdicCompletion.liftOfComplete_of]

private theorem awayToPresented'_comp_presentedToAway {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG) {f : A}
    {g : PolyCompletion ϖ n}
    (hg : π g = f) :
    (awayToPresented' ϖ hπ hker hg).comp (presentedToAway ϖ hg) = AlgHom.id O _ := by
  have := (isTopologicallyFinitePresentation_presented ϖ hker g).isAdicComplete ϖ
  refine Ideal.Quotient.algHom_ext O (polyCompletion_algHom_ext ϖ fun i ↦ ?_)
  simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk, presentedToAway_mk,
    toAway_polyX, awayToPresented'_algebraMap]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [awayPoint, Fin.snoc_last, awayToPresented_invSelf]
  · rw [awayPoint, Fin.snoc_castSucc, awayToPresented_algebraMap, ofPresented_apply,
      renameCastSucc_polyX]

private theorem presentedToAway_comp_awayToPresented' {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG) {f : A}
    {g : PolyCompletion ϖ n}
    (hg : π g = f) :
    (presentedToAway ϖ hg).comp (awayToPresented' ϖ hπ hker hg) = AlgHom.id O _ := by
  have hle (φ : AwayCompletion ϖ f →ₐ[O] AwayCompletion ϖ f) :
      ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A (Localization.Away f))).map
          (algebraMap (Localization.Away f) (AwayCompletion ϖ f)) ≤
        (Ideal.span {algebraMap O (AwayCompletion ϖ f) ϖ}).comap
          (φ : AwayCompletion ϖ f →+* AwayCompletion ϖ f) := by
    rw [map_algebraMap_eq]
    simp
  refine AlgHom.toRingHom_injective <| AdicCompletion.ringHom_ext (fg_map_algebraMap ϖ f)
    (hle _) (hle (AlgHom.id O _)) (IsLocalization.ringHom_ext (Submonoid.powers f) ?_)
  refine RingHom.ext fun a ↦ ?_
  obtain ⟨x, rfl⟩ := hπ a
  simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply,
    awayToPresented'_algebraMap, awayToPresented_algebraMap, ofPresented_apply, presentedToAway_mk,
    toAway_renameCastSucc]
  exact IsScalarTower.algebraMap_apply A (Localization.Away f) _ _

/-- The completed localisation is isomorphic to `O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)`. -/
private noncomputable def presentedEquiv {π : PolyCompletion ϖ n →ₐ[O] A}
    (hπ : Function.Surjective π) (hker : (RingHom.ker (π : PolyCompletion ϖ n →+* A)).FG) {f : A}
    {g : PolyCompletion ϖ n}
    (hg : π g = f) : Presented ϖ π g ≃ₐ[O] AwayCompletion ϖ f :=
  AlgEquiv.ofAlgHom (presentedToAway ϖ hg) (awayToPresented' ϖ hπ hker hg)
    (presentedToAway_comp_awayToPresented' ϖ hπ hker hg)
    (awayToPresented'_comp_presentedToAway ϖ hπ hker hg)

end Presentation

variable [IsDomain O] [ValuationRing O] [TopologicalSpace O] [NonarchimedeanRing O]
  [IsCompleteRankOneBase O ϖ]

/-- **Completed localisations of algebras topologically of finite presentation are topologically
of finite presentation.** If `A` is topologically of finite presentation over `O` and `f ∈ A`,
then so is the `ϖ`-adic completion `A⟨f⁻¹⟩` of `A_f`: it is
`O⟨X₁, …, Xₙ, Y⟩ ⧸ (𝔞, g Y - 1)` for a presentation `A = O⟨X₁, …, Xₙ⟩ ⧸ 𝔞` and a lift `g` of `f`
(Bosch–Lütkebohmert I, §1, before Proposition 1.7). -/
theorem IsTopologicallyFinitePresentation.adicCompletion_localizationAway
    (hA : IsTopologicallyFinitePresentation O A) (f : A) :
    IsTopologicallyFinitePresentation O
      (AdicCompletion ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A (Localization.Away f)))
        (Localization.Away f)) := by
  obtain ⟨n, π, hπ, hker⟩ := (isTopologicallyFinitePresentation_iff_adicCompletion_mvPolynomial
    (IsCompleteRankOneBase.isAdic (O := O) (ϖ := ϖ)) (Submodule.fg_span_singleton ϖ)).mp hA
  obtain ⟨g, hg⟩ := hπ f
  exact (isTopologicallyFinitePresentation_presented ϖ hker g).of_algEquiv
    (presentedEquiv ϖ hπ hker hg)

/-- **Completed localisations of algebras topologically of finite presentation are flat.** If `A`
is topologically of finite presentation over `O` and `f ∈ A`, then the `ϖ`-adic completion
`A⟨f⁻¹⟩` of `A_f` is flat over `A` (Bosch–Lütkebohmert I, §1, the consequence of Lemma 1.6 for
`A → A⟨f⁻¹⟩`). Neither `O` nor `A` need be noetherian, and `A` may have `ϖ`-torsion. -/
theorem IsTopologicallyFinitePresentation.flat_adicCompletion_localizationAway
    (hA : IsTopologicallyFinitePresentation O A) (f : A) :
    Module.Flat A
      (AdicCompletion ((Ideal.span {algebraMap O A ϖ}).map (algebraMap A (Localization.Away f)))
        (Localization.Away f)) := by
  refine (hA.flat_iff_forall_flat_quotient ϖ (hA.adicCompletion_localizationAway ϖ f)
    (M := AwayCompletion ϖ f)).mpr fun m ↦ ?_
  exact Module.Flat.of_linearEquiv
    ((AdicCompletion.quotientPowSMulTopEquiv (Submodule.fg_span_singleton _)
      m).extendScalarsOfSurjective Ideal.Quotient.mk_surjective)

/-- **Completed localisations of algebras topologically of finite presentation are flat.** Let `A`
be topologically of finite presentation over `O`, carrying its `ϖ`-adic topology. Then the
completed localisation `A⟨f⁻¹⟩ = TauCeti.AdicRing.CompletedAway A f` is flat over `A`
(Bosch–Lütkebohmert I, §1, Lemma 1.6 and the paragraph before Proposition 1.7, pp. 295–296). -/
theorem IsTopologicallyFinitePresentation.completedAway_flat
    [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
    (hA : IsTopologicallyFinitePresentation O A)
    (hϖ : IsAdic (Ideal.span {algebraMap O A ϖ})) (f : A) :
    Module.Flat A (AdicRing.CompletedAway A f) :=
  have := hA.flat_adicCompletion_localizationAway ϖ f
  .of_linearEquiv
    (AdicRing.CompletedAway.idealEquiv f _ hϖ (Submodule.fg_span_singleton _)).toLinearEquiv

end TauCeti.Huber
