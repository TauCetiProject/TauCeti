/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Jacobson.Semiprimary
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.Jacobson.LeftPerfect
import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
import TauCeti.CategoryTheory.Preadditive.LeftPerfect
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Primitive idempotents of minimal projective Loewy length

Over a left perfect ring every nonzero projective module maps onto a primitive principal
left ideal. A lower bound on the Loewy lengths of these ideals therefore holds for all
nonzero projective modules, including infinitely generated ones. Over a nonzero semiprimary
ring we can also choose a primitive idempotent attaining a finite minimum. This supplies
the minimality step in the Dlab–Ringel construction of heredity ideals.

## References

* V. Dlab and C. M. Ringel,
  [*Quasi-hereditary algebras*](https://noah.nrw/ubbihs/download/pdf/5107513#page=3),
  Illinois J. Math. 33 (1989), 280–291. Theorem 2 and the Proposition immediately
  following its statement, pp. 282–283. We use left modules throughout.
-/

public section

open scoped Pointwise

namespace TauCeti

universe u v

variable {A : Type u} [Ring A] [IsLeftPerfectRing A]

/-- Every nonzero projective module over a left perfect ring surjects onto some `Ae` with
`e` primitive. The source need not be finitely generated. -/
theorem exists_surjective_isPrimitiveIdempotent (A : Type u) [Ring A] [IsLeftPerfectRing A]
    (P : Type v) [AddCommGroup P] [Module A P] [Module.Projective A P] [Nontrivial P] :
    ∃ e : A, IsPrimitiveIdempotent e ∧
      ∃ f : P →ₗ[A] (Ideal.span {e} : Ideal A), Function.Surjective f := by
  let N := Ring.jacobson A • (⊤ : Submodule A P)
  have : Nontrivial (P ⧸ N) := Submodule.Quotient.nontrivial_iff.mpr
    IsLeftPerfectRing.isLeftTNilpotent.isSuperfluous_smul_top.ne_top
  have : IsSemisimpleModule A (P ⧸ N) :=
    isSemisimpleModule_quotient_smul_top A (Ring.jacobson A) P
  obtain ⟨K, hK, -⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Submodule A (P ⧸ N))).resolve_left bot_ne_top
  have := isSimpleModule_iff_isCoatom.mpr hK
  obtain ⟨m, e, he, hloc⟩ :=
    IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := A)
  obtain ⟨i, f, hf⟩ := he.exists_isProjectiveCover_of_isLocalRing_corner hloc ((P ⧸ N) ⧸ K)
  obtain ⟨g, -, hg⟩ := hf.exists_surjective (g := K.mkQ ∘ₗ N.mkQ)
    (K.mkQ_surjective.comp N.mkQ_surjective)
  exact ⟨e i, isPrimitiveIdempotent_of_isIndecomposableModule (he.idem i)
    hf.isIndecomposableModule, g, hg⟩

/-- Over a left perfect ring, an ideal acting nontrivially on every primitive principal
left ideal acts nontrivially on every nonzero projective module. -/
theorem smul_top_ne_bot_of_forall_isPrimitiveIdempotent {I : Ideal A}
    (h : ∀ e : A, IsPrimitiveIdempotent e →
      I • (⊤ : Submodule A (Ideal.span {e} : Ideal A)) ≠ ⊥)
    (P : Type v) [AddCommGroup P] [Module A P] [Module.Projective A P] [Nontrivial P] :
    I • (⊤ : Submodule A P) ≠ ⊥ := by
  obtain ⟨e, he, f, hf⟩ := exists_surjective_isPrimitiveIdempotent A P
  intro hP
  apply h e he
  rw [← LinearMap.range_eq_top.mpr hf, ← Submodule.map_top, ← Submodule.map_smul'',
    hP, Submodule.map_bot]

/-- A nonzero semiprimary ring has a primitive idempotent whose left ideal has minimal
Loewy length `n + 1` for some `n`. The lower bound ranges over all primitive principal
left ideals. -/
theorem exists_isPrimitiveIdempotent_minimal_loewy (A : Type u) [Ring A]
    [IsSemiprimaryRing A] [Nontrivial A] :
    ∃ (e : A) (n : ℕ), IsPrimitiveIdempotent e ∧
      Ring.jacobson A ^ (n + 1) • (⊤ : Submodule A (Ideal.span {e} : Ideal A)) = ⊥ ∧
      ∀ f : A, IsPrimitiveIdempotent f →
        Ring.jacobson A ^ n • (⊤ : Submodule A (Ideal.span {f} : Ideal A)) ≠ ⊥ := by
  classical
  have h : ∃ k : ℕ, ∃ e : A, IsPrimitiveIdempotent e ∧
      Ring.jacobson A ^ k • (⊤ : Submodule A (Ideal.span {e} : Ideal A)) = ⊥ := by
    obtain ⟨e, he, -⟩ := exists_surjective_isPrimitiveIdempotent A A
    obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    exact ⟨k, e, he, by rw [hk, Ideal.zero_eq_bot, Submodule.bot_smul]⟩
  obtain ⟨e, he, htop⟩ := Nat.find_spec h
  cases hk : Nat.find h with
  | zero =>
    have := he.isIndecomposableModule.nontrivial
    rw [hk, Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul] at htop
    exact (top_ne_bot htop).elim
  | succ n =>
    refine ⟨e, n, he, hk ▸ htop, ?_⟩
    exact fun f hf hzero ↦ Nat.find_min h (show n < Nat.find h by omega) ⟨f, hf, hzero⟩

end TauCeti
