/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Semisimple rings, Baer's criterion and projective simple quotients

Mathlib proves that every module over a semisimple ring is injective
(`Module.injective_of_isSemisimpleRing`). Converting that into Baer's criterion `Module.Baer R M`
through `Module.Baer.of_injective` costs a smallness hypothesis on the ring, which the criterion
does not need: the inclusion of an ideal into a semisimple ring has a complemented range, so
`IsSemisimpleModule.extension_property` extends every linear map on the ideal to the ring. This
file records the criterion in that generality; it is what makes `Hom(-, M)` exact for every module
`M` over a field, such as `H²(G, 𝔽_p)` over `𝔽_p`.

In the other direction, a ring is semisimple as soon as the quotient by each maximal left ideal is
projective: such an ideal is a direct summand, so a maximal left ideal containing the socle would
have a simple complement.

## Main results

* `Module.Baer.of_isSemisimpleRing`: every module over a semisimple ring satisfies Baer's criterion.
* `IsSemisimpleRing.exists_leftInverse_of_isSimpleModule`: a simple module over a semisimple ring is
  a direct summand of the ring.
* `TauCeti.isSemisimpleRing_of_forall_isMaximal_projective_quotient`: a ring whose quotients by
  maximal left ideals are projective is semisimple.
-/

public section

namespace Module.Baer

/-- **Every module over a semisimple ring satisfies Baer's criterion.** Unlike
`Module.Baer.of_injective` applied to `Module.injective_of_isSemisimpleRing`, this needs no
smallness hypothesis on `R`. -/
theorem of_isSemisimpleRing (R M : Type*) [Ring R] [IsSemisimpleRing R] [AddCommGroup M]
    [Module R M] : Module.Baer R M := fun I g ↦
  have ⟨g', hg'⟩ := IsSemisimpleModule.extension_property I.subtype I.injective_subtype g
  ⟨g', fun x hx ↦ LinearMap.congr_fun hg' ⟨x, hx⟩⟩

end Module.Baer

/-- **A simple module over a semisimple ring is a direct summand of the regular module.** -/
theorem IsSemisimpleRing.exists_leftInverse_of_isSimpleModule (R M : Type*) [Ring R]
    [IsSemisimpleRing R] [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    ∃ (i : M →ₗ[R] R) (p : R →ₗ[R] M), p ∘ₗ i = .id := by
  have := Module.projective_of_isSemisimpleRing R M
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨i, hi⟩ := Module.projective_lifting_property (LinearMap.toSpanSingleton R M x) .id
    (IsSimpleModule.toSpanSingleton_surjective R hx)
  exact ⟨i, _, hi⟩

namespace TauCeti

/-- A ring is semisimple if the quotient by each maximal left ideal is a projective module. -/
theorem isSemisimpleRing_of_forall_isMaximal_projective_quotient {A : Type*} [Ring A]
    (h : ∀ I : Ideal A, I.IsMaximal → Module.Projective A (A ⧸ I)) : IsSemisimpleRing A := by
  refine socle_eq_top_iff.mp ?_
  -- A maximal left ideal containing the socle would have a simple complement.
  rcases eq_top_or_exists_le_coatom (socle A A) with hS | ⟨I, hI, hSI⟩
  · exact hS
  have := h I (Ideal.isMaximal_def.mpr hI)
  obtain ⟨N, hIN⟩ := I.isComplemented_of_projective_quotient
  have hN : IsSimpleModule A N :=
    isSimpleModule_iff_isAtom.mpr (hIN.symm.isAtom_iff_isCoatom.mpr hI)
  exact (hI.ne_top ((sup_eq_left.mpr ((le_socle hN).trans hSI)).symm.trans hIN.sup_eq_top)).elim

end TauCeti
