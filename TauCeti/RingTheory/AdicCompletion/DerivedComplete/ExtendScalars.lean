/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Completion
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived completion and derived extension of scalars along a homomorphism killing a power of `I`

Let `I` be an ideal of a commutative ring `A` and `f : A →+* B` a homomorphism which kills a
power `I ^ k`. The restriction of scalars along `f` of every object of `D(B)` is derived
`I`-complete, since `I ^ k` kills its cohomology. As derived extension of scalars along `f` is left
adjoint to restriction of scalars, it sends the unit `M ⟶ Λ_I M` of the derived `I`-completion (for
`I` finitely generated) to an isomorphism `M ⊗^L_A B ≅ Λ_I M ⊗^L_A B`. For `f` the quotient map
`A → A/I ^ k` this says that derived completion does not change derived reductions modulo the powers
of `I`.

## Main results

* `TauCeti.derivedComplete_restrictScalars_of_pow_le_ker`: restrictions of scalars along a
  homomorphism which kills a power of `I` are derived `I`-complete.
* `TauCeti.isIso_derivedExtendScalars_map_derivedCompletionUnit_app`: derived extension of scalars
  along a homomorphism which kills a power of `I` inverts the unit of the derived `I`-completion.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Topological Hochschild homology and integral `p`-adic
  Hodge theory*, Publ. Math. IHÉS 129 (2019), Lemma 4.4.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory

universe w w' u

namespace TauCeti

variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} (f : A →+* B)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

/-- **Restrictions of scalars are derived complete.** If the homomorphism `f : A →+* B` kills a
power of `I`, then the restriction of scalars along `f` of every object of `D(B)` is derived
`I`-complete, since its cohomology is killed by this power. -/
theorem derivedComplete_restrictScalars_of_pow_le_ker {k : ℕ} (hf : I ^ k ≤ RingHom.ker f)
    (X : DerivedCategory (ModuleCat.{u} B)) :
    derivedComplete I ((ModuleCat.restrictScalars.{u} f).mapDerivedCategory.obj X) := by
  refine derivedComplete_iff_isDerivedComplete_homology.2 fun n ↦
    IsDerivedComplete.of_pow_smul_eq_bot (k := k) ?_
  rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
  let e := ((ModuleCat.restrictScalars.{u} f).mapDerivedCategoryCompHomologyFunctorIso n).app X
  refine fun a ha ↦ Module.mem_annihilator.2 fun m ↦ e.toLinearEquiv.injective ?_
  rw [map_smul, map_zero]
  refine (ModuleCat.restrictScalars.smul_def f a _).trans ?_
  rw [RingHom.mem_ker.1 (hf ha), zero_smul]
  -- the two zeros live in the same module, viewed over `A` and over `B`
  rfl

/-- **Derived completion is invisible modulo powers of `I`.** If `I` is finitely generated and
`f : A →+* B` kills a power of `I`, then derived extension of scalars along `f` sends the unit
`M ⟶ Λ_I M` of the derived `I`-completion to an isomorphism `M ⊗^L_A B ≅ Λ_I M ⊗^L_A B`. -/
theorem isIso_derivedExtendScalars_map_derivedCompletionUnit_app (hI : I.FG) {k : ℕ}
    (hf : I ^ k ≤ RingHom.ker f) (M : DerivedCategory (ModuleCat.{u} A)) :
    IsIso ((derivedExtendScalars.{u, w, w'} f).map ((derivedCompletionUnit I hI).app M)) := by
  refine isIso_of_coyoneda_map_bijective _ fun X ↦ ?_
  let adj := derivedExtendScalarsAdj.{u, w, w'} f
  have h := (derivedComplete_restrictScalars_of_pow_le_ker f hf X
    |>.bijective_derivedCompletionUnit_app_comp hI M).comp (adj.homEquiv _ X).bijective
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv M X).bijective _).1 ?_
  exact (congrArg Function.Bijective (funext fun φ ↦
    adj.homEquiv_naturality_left ((derivedCompletionUnit I hI).app M) φ)).mpr h

end TauCeti
