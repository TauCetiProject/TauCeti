/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Power
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Pairing
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Vanishing

/-!
# Local nilpotence of cyclotomic induction

For each initial content `β` and colour `i`, a single bound kills induction along
`mαᵢ` for every `m` above that bound and every input module. In particular, the iterated
one-strand functors `Fᵢ^m` are zero functors, and block induction induces the zero map
on graded projective Grothendieck groups. These results provide categorical input
for local nilpotence of the lowering operations in the cyclotomic representation.

The bound comes from vanishing of the target cyclotomic content algebras. Identifying
iterated one-strand induction with block induction transfers it to the actual iterates.
The ungraded assertion allows all parameters; the graded assertions assume homogeneous
parameters. The coefficient ring is arbitrary throughout.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, Lemma 4.3, and §6, for integrability of
  the cyclotomic action.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β : I →₀ ℕ) (i : I)

private theorem exists_forall_isZero_moduleCat :
    ∃ N, ∀ m, N ≤ m → ∀ M : ModuleCat.{v}
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
        (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ)
        (β + Finsupp.single i m)).Corner, IsZero M := by
  obtain ⟨N, hN⟩ := exists_forall_subsingleton_corner P Λ β i
  refine ⟨N, fun m hm M => ?_⟩
  have := hN m hm (β.degree + (Finsupp.single i m).degree)
  have := Module.subsingleton
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P)
      (n := β.degree + (Finsupp.single i m).degree) (Λ := Λ) (β + Finsupp.single i m)).Corner M
  exact ModuleCat.isZero_of_subsingleton M

/-- Cyclotomic block induction along a colour eventually vanishes as a functor.
The bound is uniform over all input modules and requires no homogeneity assumption. -/
theorem exists_forall_isZero_inductionFunctor :
    ∃ N, ∀ m, N ≤ m → IsZero (inductionFunctor.{u₁, u₂, v} P Λ β (Finsupp.single i m)) := by
  obtain ⟨N, hN⟩ := exists_forall_isZero_moduleCat.{u₁, u₂, max u₁ u₂ v} P Λ β i
  refine ⟨N, fun m hm => ?_⟩
  rw [Functor.isZero_iff]
  exact fun M => hN m hm _

variable [Fact P.IsHomogeneous]

/-- Iterated one-strand cyclotomic induction is locally nilpotent: for any fixed initial
content and colour, all sufficiently long iterates are zero functors. The bound works
simultaneously for all graded input modules, without any finiteness assumption on them. -/
theorem exists_forall_isZero_gradedColorInductionPow :
    ∃ N, ∀ m, N ≤ m → IsZero (gradedColorInductionPow.{u₁, u₂, v} P Λ β i m) := by
  obtain ⟨N, hN⟩ := exists_forall_isZero_moduleCat.{u₁, u₂, max u₁ u₂ v} P Λ β i
  refine ⟨N, fun m hm => ?_⟩
  rw [Functor.isZero_iff]
  intro M
  apply ((gradedColorInductionPowIso P Λ β i m).app M).isZero_iff.mpr
  have : Subsingleton ((gradedInductionFunctor P Λ β (Finsupp.single i m)).obj M) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (hN m hm (GradedModuleCat.toModuleCat.obj
        ((gradedInductionFunctor P Λ β (Finsupp.single i m)).obj M)))
  exact GradedModuleCat.isZero_of_subsingleton _

/-- The maps on graded projective classes given by cyclotomic induction along `mαᵢ`
eventually vanish. The bound depends only on the initial content and colour, so it
annihilates every class in the initial block simultaneously. -/
theorem exists_forall_gradedInductionK0_eq_zero :
    ∃ N, ∀ m, N ≤ m → gradedInductionK0 P Λ β (Finsupp.single i m) = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_isZero_gradedColorInductionPow P Λ β i
  refine ⟨N, fun m hm => ?_⟩
  apply LaurentK0.hom_ext
  intro M
  rw [gradedInductionK0, IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_of,
    LinearMap.zero_apply, ← LaurentK0.ofExactK0_exactK0_of]
  rw [ExactK0.of_eq_zero_of_isZero, map_zero]
  apply IsZero.of_full_of_faithful_of_isZero (gradedFiniteProjectiveModules _).ι
  rw [ObjectProperty.ι_obj,
    IsIdempotentElem.gradedFiniteProjectiveModulesInduction_obj_obj]
  exact ((gradedColorInductionPowIso P Λ β i m).app M.obj).isZero_iff.mp
    ((hN m hm).obj M.obj)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
