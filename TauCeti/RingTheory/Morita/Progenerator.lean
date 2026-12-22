/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.Algebra.Category.FGModuleCat.Equivalence
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Morita
public import TauCeti.Algebra.Module.Generator
public import TauCeti.RingTheory.Idempotents.Corner.Retract
public import TauCeti.RingTheory.Morita.Corner.Basic

import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.LinearAlgebra.Pi.Retract
import TauCeti.RingTheory.TwoSidedIdeal.Full

/-!
# Morita equivalence through progenerators

A **progenerator** of a ring `A` is a finitely generated projective `A`-module `P` that is a
generator (`TauCeti.Module.IsGenerator`). This file proves the classical description of Morita
equivalence over a commutative base `R`:

* `A` is Morita equivalent to `(End_A P)ᵐᵒᵖ` for every progenerator `P`, and every algebra Morita
  equivalent to `A` is of this form;
* two algebras are Morita equivalent as soon as their categories of **finitely generated** modules
  are `R`-linearly equivalent, and conversely. No finiteness of the algebras is assumed: every
  module category is recovered from its finitely generated objects;
* the algebras Morita equivalent to `A` are, up to isomorphism, the corners `e Matₙ(A) e` of the
  full idempotents `e` of the matrix algebras `Matₙ(A)`, `n > 0`.

The first statement does not pass through a tensor product over `End_A P`, nor through matrices.
Both `A` and `(End_A P)ᵐᵒᵖ` are corners of the single ring `S = End_A(A × P)ᵐᵒᵖ`: the endomorphism
ring of a retract of a module `M` is the corner of `End_A M` cut out by the idempotent of the
retract (`TauCeti.cornerOpEndRetractAlgEquiv`). The corner of `A` is full because `P` is finitely
generated and projective, a dual basis writing `id_P` as a sum of maps factoring through `A`; the
corner of `P` is full because `P` is a generator, which writes `id_A` as a sum of maps factoring
through `P`. Fullness makes `S` Morita equivalent to both corners
(`IsIdempotentElem.isMoritaEquivalent_corner`).

For the second statement, an equivalence `F` from `mod A` to `mod B` carries the regular module `A`
to a progenerator `P = F(A)` of `B` whose endomorphism ring is that of `A`, namely `Aᵐᵒᵖ`; these
facts about `F` are in `TauCeti/Algebra/Category/FGModuleCat/Equivalence.lean`.

For the third statement, a progenerator `P` is a retract of some `Aⁿ`, and the projection of `Aⁿ`
onto `P` is an idempotent `e` of `(End_A Aⁿ)ᵐᵒᵖ ≃ Matₙ(A)` with corner `(End_A P)ᵐᵒᵖ`. It is full
because `P` is a generator, so that `Aⁿ` is a retract of a finite power of `P`. Conversely `A` is
Morita equivalent to `Matₙ(A)` (Mathlib's `IsMoritaEquivalent.matrix`), hence to every full corner
of it.

## Main results

* `TauCeti.isMoritaEquivalent_moduleEnd_mulOpposite_of_sum_comp_eq_id`: if each of two modules is a
  retract of a finite power of the other, their opposite endomorphism rings are Morita equivalent.
* `TauCeti.exists_moritaEquivalence_moduleEnd_of_comp_eq_id`: if each of two modules is a retract of
  a finite power of the other, a Morita equivalence between their endomorphism rings carries one to
  the other.
* `TauCeti.isMoritaEquivalent_moduleEnd_mulOpposite`: **a ring is Morita equivalent to the opposite
  endomorphism ring of any progenerator.**
* `CategoryTheory.Equivalence.isMoritaEquivalent`: the algebras of two `R`-linearly equivalent
  categories of finitely generated modules are Morita equivalent.
* `TauCeti.exists_finiteModules_equivalence_iff_isMoritaEquivalent`: **`mod A` and `mod B` are
  `R`-linearly equivalent exactly when `A` and `B` are Morita equivalent.**
* `TauCeti.isMoritaEquivalent_iff_exists_progenerator`: `B` is Morita equivalent to `A` exactly when
  `B ≃ₐ[R] (End_A P)ᵐᵒᵖ` for a progenerator `P` of `A`.
* `TauCeti.exists_isIdempotentElem_matrix_full_corner_algEquiv`: the opposite endomorphism ring of a
  progenerator is the corner of a full idempotent matrix.
* `TauCeti.isMoritaEquivalent_iff_exists_matrix_corner`: **`B` is Morita equivalent to `A` exactly
  when `B ≃ₐ[R] e Matₙ(A) e` for a full idempotent `e` of a matrix algebra `Matₙ(A)`, `n > 0`.**

## References

* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, §18 (progenerators,
  Morita I and the corner-ring description). Proposition (18.33), p. 491, states the progenerator
  and matrix-corner descriptions of Morita equivalence, and (18.10)(D), p. 485, the fullness of the
  idempotent of a progenerator. Lam uses right modules, so his `End(P_R)` is `(End_A P)ᵐᵒᵖ` here.
* F. W. Anderson, K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer (1992),
  §22.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge Studies
  in Advanced Mathematics 36 (1995), §II.2.
-/

public section

open CategoryTheory MulOpposite
open scoped ModuleCat.Algebra Pointwise

universe u

namespace TauCeti

section Linking

variable (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]
  {X Y : Type u} [AddCommGroup X] [Module A X] [Module R X] [IsScalarTower R A X]
  [AddCommGroup Y] [Module A Y] [Module R Y] [IsScalarTower R A Y]

/-- If each of two modules `X` and `Y` is a retract of a finite power of the other, their opposite
endomorphism rings are Morita equivalent. The hypotheses write each identity map as a finite sum of
maps factoring through the other module. -/
theorem isMoritaEquivalent_moduleEnd_mulOpposite_of_sum_comp_eq_id
    {ι κ : Type*} (s : Finset ι) (u : ι → X →ₗ[A] Y) (v : ι → Y →ₗ[A] X)
    (huv : ∑ j ∈ s, u j ∘ₗ v j = .id)
    (t : Finset κ) (u' : κ → Y →ₗ[A] X) (v' : κ → X →ₗ[A] Y)
    (huv' : ∑ j ∈ t, u' j ∘ₗ v' j = .id) :
    IsMoritaEquivalent R (Module.End A X)ᵐᵒᵖ (Module.End A Y)ᵐᵒᵖ := by
  have hX : LinearMap.fst A X Y ∘ₗ LinearMap.inl A X Y = .id := LinearMap.fst_comp_inl ..
  have hY : LinearMap.snd A X Y ∘ₗ LinearMap.inr A X Y = .id := LinearMap.snd_comp_inr ..
  have hsum : LinearMap.inl A X Y ∘ₗ LinearMap.fst A X Y +
      LinearMap.inr A X Y ∘ₗ LinearMap.snd A X Y = .id :=
    LinearMap.coprod_inl_inr
  have hsum' : LinearMap.inr A X Y ∘ₗ LinearMap.snd A X Y +
      LinearMap.inl A X Y ∘ₗ LinearMap.fst A X Y = .id := by
    rw [add_comm, hsum]
  have h₁ := (isIdempotentElem_op_comp hX).isMoritaEquivalent_corner R
    (span_op_comp_eq_top hX hsum s u v huv)
  have h₂ := (isIdempotentElem_op_comp hY).isMoritaEquivalent_corner R
    (span_op_comp_eq_top hY hsum' t u' v' huv')
  exact (IsMoritaEquivalent.of_algEquiv R (cornerOpEndRetractAlgEquiv R hX).symm).trans R
    ((h₁.symm R).trans R (h₂.trans R (.of_algEquiv R (cornerOpEndRetractAlgEquiv R hY))))

/-- **Morita equivalence between the endomorphism rings of two modules in each other's additive
closure.** If each of two `A`-modules `X` and `Y` is a retract of a finite power of the other, a
Morita equivalence between `Module.End A X` and `Module.End A Y` carries `X` to `Y`. Both rings are
corners of `Module.End A (X × Y)` at full idempotents. -/
theorem exists_moritaEquivalence_moduleEnd_of_comp_eq_id {m n : ℕ}
    {s : Y →ₗ[A] (Fin m → X)} {r : (Fin m → X) →ₗ[A] Y} (hrs : r ∘ₗ s = .id)
    {s' : X →ₗ[A] (Fin n → Y)} {r' : (Fin n → Y) →ₗ[A] X} (hrs' : r' ∘ₗ s' = .id) :
    ∃ F : MoritaEquivalence R (Module.End A X) (Module.End A Y),
      Nonempty (F.eqv.functor.obj (ModuleCat.of _ X) ≅ ModuleCat.of _ Y) := by
  have hX : LinearMap.fst A X Y ∘ₗ LinearMap.inl A X Y = .id := LinearMap.fst_comp_inl ..
  have hY : LinearMap.snd A X Y ∘ₗ LinearMap.inr A X Y = .id := LinearMap.snd_comp_inr ..
  have hsum : LinearMap.inl A X Y ∘ₗ LinearMap.fst A X Y +
      LinearMap.inr A X Y ∘ₗ LinearMap.snd A X Y = .id :=
    LinearMap.coprod_inl_inr
  have hp := span_comp_eq_top hX hsum _ _ _ (LinearMap.sum_comp_eq_id_of_comp_eq_id hrs)
  have hq := span_comp_eq_top hY ((add_comm _ _).trans hsum) _ _ _
    (LinearMap.sum_comp_eq_id_of_comp_eq_id hrs')
  -- The `C`-module `N = X × Y`, for `C = Module.End A (X × Y)`, and its two pieces.
  let N := ModuleCat.of (Module.End A (X × Y)) (X × Y)
  let eX := LinearMap.isIdempotentElem_comp_of_comp_eq_id hX
  let eY := LinearMap.isIdempotentElem_comp_of_comp_eq_id hY
  let Cp := eX.moritaEquivalenceCorner R hp
  let Cq := eY.moritaEquivalenceCorner R hq
  -- The rings are given explicitly: over a semiring `A`, unifying their `Ring` instances with the
  -- semiring instances of the algebra isomorphisms fails when the rings are still metavariables.
  let F₁ := MoritaEquivalence.ofAlgEquiv (A := Module.End A X) (B := eX.Corner)
    (cornerEndRetractAlgEquiv R hX).symm
  let F₂ := MoritaEquivalence.ofAlgEquiv (A := eY.Corner) (B := Module.End A Y)
    (cornerEndRetractAlgEquiv R hY)
  -- The isomorphisms are kept opaque: unfolding them against the goal is slow.
  have I₁ : F₁.eqv.functor.obj (ModuleCat.of _ X) ≅ eX.cornerFunctor.obj N :=
    RingHom.restrictScalarsIsoOfAddEquiv _ (smulTopRetractAddEquiv hX)
      fun c x ↦ smulTopRetractAddEquiv_smul R hX c x
  have I₂ : F₂.eqv.functor.obj (eY.cornerFunctor.obj N) ≅ ModuleCat.of _ Y :=
    RingHom.restrictScalarsIsoOfAddEquiv _ (smulTopRetractAddEquiv hY).symm
      -- `by exact` elaborates the term against the expected type, where `eY.cornerFunctor.obj N`
      -- is already unfolded to the `smulTop` subtype; passed as a plain term, unifying the two
      -- carriers times out at `whnf`.
      fun g z ↦ by exact smulTopRetractAddEquiv_symm_smul R hY g z
  -- The functors of the corner Morita equivalences are the corner functors `V ↦ eV`.
  have hCp : Cp.eqv.functor = eX.cornerFunctor := by
    simp only [Cp, IsIdempotentElem.moritaEquivalenceCorner_eqv,
      IsIdempotentElem.cornerEquivalence_functor]
  have hCq : Cq.eqv.functor = eY.cornerFunctor := by
    simp only [Cq, IsIdempotentElem.moritaEquivalenceCorner_eqv,
      IsIdempotentElem.cornerEquivalence_functor]
  refine ⟨F₁.trans R ((Cp.symm R).trans R (Cq.trans R F₂)), ⟨?_⟩⟩
  -- `X ↦ eX ↦ N ↦ eY ↦ Y`, through the unit of the first corner equivalence.
  -- The steps are kept opaque: unfolding them against the goal is slow.
  have J₁ := (Cp.symm R).eqv.functor.mapIso (I₁ ≪≫ eqToIso (congrArg (·.obj N) hCp.symm))
  have J₂ := (Cp.eqv.unitIso.app N).symm
  have J₃ := F₂.eqv.functor.mapIso (Cq.eqv.functor.mapIso (J₁ ≪≫ J₂))
  exact J₃ ≪≫ F₂.eqv.functor.mapIso (eqToIso (congrArg (·.obj N) hCq)) ≪≫ I₂

end Linking

section Progenerator

variable (R : Type*) [CommSemiring R] {A : Type u} [Ring A] [Algebra R A]
  (P : Type u) [AddCommGroup P] [Module A P] [Module R P] [IsScalarTower R A P]

/-- **A ring is Morita equivalent to the opposite endomorphism ring of a progenerator**: a finitely
generated projective generator `P` of `A`. For `P = A` the ring `(End_A A)ᵐᵒᵖ` is `A` itself, and
for `P = Aⁿ` it is the matrix ring `Matₙ(A)`. -/
theorem isMoritaEquivalent_moduleEnd_mulOpposite [Module.Finite A P] [Module.Projective A P]
    [Module.IsGenerator A P] : IsMoritaEquivalent R A (Module.End A P)ᵐᵒᵖ := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  obtain ⟨m, φ, x, hφ⟩ := Module.IsGenerator.exists_sum_eq_one (R := A) (M := P)
  have huv' : ∑ j, φ j ∘ₗ LinearMap.toSpanSingleton A P (x j) = .id := by
    ext
    simpa [LinearMap.sum_apply] using hφ
  have h := isMoritaEquivalent_moduleEnd_mulOpposite_of_sum_comp_eq_id R
    Finset.univ _ _ (LinearMap.sum_comp_eq_id_of_comp_eq_id hfg) Finset.univ _ _ huv'
  exact (IsMoritaEquivalent.of_algEquiv R
    ((AlgEquiv.opOp R A).trans (AlgEquiv.op (AlgEquiv.moduleEndSelf R)))).trans R h

end Progenerator

end TauCeti

namespace CategoryTheory.Equivalence

open TauCeti

variable {A B : Type u} [Ring A] [Ring B] (e : FGModuleCat.{u} A ≌ FGModuleCat.{u} B)

variable (R : Type*) [CommSemiring R] [Algebra R A] [Algebra R B] [e.functor.Linear R]

include e in
/-- **If the categories of finitely generated modules are `R`-linearly equivalent, then `A` and `B`
are Morita equivalent.** The image `P` of the regular `A`-module is a progenerator of `B` with
`(End_B P)ᵐᵒᵖ ≃ₐ[R] A`. -/
theorem isMoritaEquivalent : IsMoritaEquivalent R A B :=
  have := e.moduleProjective_functor_obj_regular
  have := e.isGenerator_functor_obj_regular
  ((isMoritaEquivalent_moduleEnd_mulOpposite R (e.functor.obj (FGModuleCat.of A A))).trans R
    (.of_algEquiv R (e.algEquivMulOppositeModuleEndRegular R).symm)).symm R

end CategoryTheory.Equivalence

namespace TauCeti

variable (R : Type*) [CommSemiring R] (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- **Morita equivalence through finitely generated modules.** `A` and `B` are Morita equivalent
exactly when the categories of finitely generated `A`-modules and `B`-modules are `R`-linearly
equivalent. -/
theorem exists_finiteModules_equivalence_iff_isMoritaEquivalent :
    (∃ e : FGModuleCat.{u} A ≌ FGModuleCat.{u} B, e.functor.Linear R) ↔
      IsMoritaEquivalent R A B := by
  refine ⟨fun ⟨e, _⟩ ↦ e.isMoritaEquivalent R, fun ⟨⟨m⟩⟩ ↦ ?_⟩
  exact ⟨m.eqv.finiteModulesEquivalence, inferInstance⟩

/-- **Morita equivalence through progenerators.** `A` and `B` are Morita equivalent exactly when `B`
is the opposite endomorphism algebra of a progenerator of `A`. -/
theorem isMoritaEquivalent_iff_exists_progenerator :
    IsMoritaEquivalent R A B ↔
      ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module A P) (_ : Module R P)
        (_ : IsScalarTower R A P) (_ : Module.Finite A P) (_ : Module.Projective A P)
        (_ : Module.IsGenerator A P), Nonempty (B ≃ₐ[R] (Module.End A P)ᵐᵒᵖ) := by
  constructor
  · intro h
    obtain ⟨⟨m⟩⟩ := h.symm R
    let e := m.eqv.finiteModulesEquivalence
    exact ⟨e.functor.obj (FGModuleCat.of B B), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, e.moduleProjective_functor_obj_regular,
      e.isGenerator_functor_obj_regular, ⟨e.algEquivMulOppositeModuleEndRegular R⟩⟩
  · rintro ⟨P, _, _, _, _, _, _, _, ⟨f⟩⟩
    exact (isMoritaEquivalent_moduleEnd_mulOpposite R P).trans R (.of_algEquiv R f.symm)

end TauCeti

namespace TauCeti

section MatrixCorner

open LinearMap in
/-- **The opposite endomorphism ring of a progenerator is a full matrix corner.** For a finitely
generated projective generator `P` of `A`, some full idempotent `e` of a matrix algebra
`Matₙ₊₁(A)` has corner `e Matₙ₊₁(A) e ≃ₐ[R] (End_A P)ᵐᵒᵖ`: it is the matrix of the projection of
`Aⁿ⁺¹` onto a copy of `P`. -/
theorem exists_isIdempotentElem_matrix_full_corner_algEquiv (R : Type*) [CommSemiring R]
    {A : Type u} [Ring A] [Algebra R A] (P : Type*) [AddCommGroup P] [Module A P] [Module R P]
    [IsScalarTower R A P] [Module.Finite A P] [Module.Projective A P] [Module.IsGenerator A P] :
    ∃ (n : ℕ) (e : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (he : IsIdempotentElem e),
      TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (he.Corner ≃ₐ[R] (Module.End A P)ᵐᵒᵖ) := by
  classical
  -- `P` is a retract of `Aⁿ⁺¹`: lift the identity of `P` along a surjection `Aⁿ⁺¹ → P`, which
  -- ignores the last coordinate so that the matrix size is positive.
  obtain ⟨n, f₀, hf₀⟩ := Module.Finite.exists_fin' A P
  let f := f₀ ∘ₗ funLeft A A Fin.castSucc
  obtain ⟨g, hfg⟩ := Module.projective_lifting_property f .id
    (hf₀.comp (funLeft_surjective_of_injective A A _ (Fin.castSucc_injective n)))
  -- `Aⁿ⁺¹` is a retract of a finite power of the generator `P`, so the idempotent of `P` is full.
  obtain ⟨m, r, s, -, -, hrs⟩ :=
    Module.IsGenerator.exists_comp_eq_id_of_projective (R := A) (M := P) (Fin (n + 1) → A)
  have hfull := span_op_comp_eq_top hfg (i' := .id - g ∘ₗ f) (p' := .id) (by simp) Finset.univ _ _
    (sum_comp_eq_id_of_comp_eq_id hrs)
  -- Transport the idempotent of `(End_A Aⁿ⁺¹)ᵐᵒᵖ` to the matrix algebra.
  let Φ := (matrixAlgEquivEndVecMulOpposite R (ι := Fin (n + 1)) (A := A)).symm
  refine ⟨n, Φ (MulOpposite.op (g ∘ₗ f)), (isIdempotentElem_op_comp hfg).map Φ, ?_, ⟨?_⟩⟩
  · simpa using TwoSidedIdeal.span_image_eq_top Φ hfull
  · exact ((isIdempotentElem_op_comp hfg).cornerAlgEquiv _ Φ rfl).symm.trans
      (cornerOpEndRetractAlgEquiv R hfg)

variable (R : Type*) [CommRing R] (A B : Type u) [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- **Morita equivalence through full matrix corners.** `A` and `B` are Morita equivalent exactly
when `B` is isomorphic to the corner `e Matₙ₊₁(A) e` of a full idempotent `e` of a matrix algebra
over `A`. The matrix size must be positive: the zero matrix is a full idempotent of the zero ring
`Mat₀(A)`, whose corner is not Morita equivalent to `A` unless `A` is zero. -/
theorem isMoritaEquivalent_iff_exists_matrix_corner :
    IsMoritaEquivalent R A B ↔
      ∃ (n : ℕ) (e : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (he : IsIdempotentElem e),
        TwoSidedIdeal.span {e} = ⊤ ∧ Nonempty (B ≃ₐ[R] he.Corner) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, e, he, hfull, ⟨f⟩⟩ ↦ ?_⟩
  · obtain ⟨P, _, _, _, _, _, _, _, ⟨f⟩⟩ := (isMoritaEquivalent_iff_exists_progenerator R A B).1 h
    obtain ⟨n, e, he, hfull, ⟨g⟩⟩ :=
      exists_isIdempotentElem_matrix_full_corner_algEquiv R (A := A) P
    exact ⟨n, e, he, hfull, ⟨f.trans g.symm⟩⟩
  · exact ((IsMoritaEquivalent.matrix A R (ι := Fin (n + 1))).trans R
      (he.isMoritaEquivalent_corner R hfull)).trans R (.of_algEquiv R f.symm)

end MatrixCorner

end TauCeti
