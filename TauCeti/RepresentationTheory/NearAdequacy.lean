/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.RepresentationTheory.WeakAdequacy
import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Near adequacy and relaxed adequacy

Let `H` be a subgroup of `GL(V)` for a vector space `V` over a field `K`, acting on `V`
tautologically (`Representation.ofDistribMulAction K H V`) and on `ad = End V` by conjugation.
This file defines three conditions on `H` from the theory of Taylor–Wiles patching:

* *weak adequacy* (`Subgroup.IsWeaklyAdequate`): the semisimple elements of `H` span `End V`;
* *near adequacy* (`Subgroup.IsNearlyAdequate`; Boxer–Calegari–Gee–Pilloni, Definition 5.3.3):
  weak adequacy together with `H¹(H, K) = 0` and `H¹(H, ad) = 0`;
* *relaxed adequacy* (`Subgroup.IsRelaxedAdequate`): `H¹(H, K) = 0`, `H¹(H, ad) = 0`, and the
  trace condition: every simple `K[H]`-submodule `W` of `ad` contains some `w` with
  `trace (e_{σ,α} * w) ≠ 0` for a semisimple `σ ∈ H` and an eigenspace projection `e_{σ,α}`
  (`Module.End.scalarOn σ (Pi.single α 1)`). This is Thorne's adequacy (Definition 2.20) with
  `H¹(H, ad / K) = 0` weakened to `H¹(H, ad) = 0`, the form used by Boxer–Calegari–Gee.

The trace condition of relaxed adequacy runs over the simple submodules of the full adjoint `ad`.
Both it and weak adequacy say that the trace annihilator of the semisimple elements of `H`
vanishes (`Representation.semisimpleTraceAnnihilator`), the first as soon as `K` contains the
eigenvalues of the semisimple elements of `H`. Hence near adequacy and relaxed adequacy agree
over such a field `K`, for instance a finite field containing the eigenvalues of the elements of
`H`; relaxed adequacy implies near adequacy over any field.

No finiteness of `H` is assumed. The cohomology groups are those of `H` itself, not of a group
mapping onto it: for a Galois representation `ρ`, the conditions are applied to the image `ρ(G)`.

## Main definitions

* `Subgroup.IsWeaklyAdequate H`: the semisimple elements of `H` span `End V`.
* `Subgroup.IsNearlyAdequate H`: `H` is weakly adequate, `H¹(H, K) = 0` and `H¹(H, End V) = 0`.
* `Subgroup.IsRelaxedAdequate H`: `H¹(H, K) = 0`, `H¹(H, End V) = 0` and the trace condition holds
  on the simple submodules of `End V`.

## Main results

* `Subgroup.isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot`: weak adequacy is the
  vanishing of the trace annihilator.
* `Subgroup.IsRelaxedAdequate.isNearlyAdequate`: relaxed adequacy implies near adequacy.
* `Subgroup.isRelaxedAdequate_iff_isNearlyAdequate`: if `K` contains the eigenvalues of the
  semisimple elements of `H`, near adequacy and relaxed adequacy are equivalent.
* `Subgroup.isWeaklyAdequate_bot_iff`, `Subgroup.isNearlyAdequate_bot_iff`,
  `Subgroup.isRelaxedAdequate_bot_iff`: the trivial subgroup satisfies each condition exactly when
  `V` has dimension at most one.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  Lemma 5.3.1, Definitions 5.3.2–5.3.3 and Remark 5.3.4.
* G. Boxer, F. Calegari, T. Gee, *Cuspidal cohomology classes for GL_n(Z)*, proof of Theorem 3.1.
* J. Thorne, *A 2-adic automorphy lifting theorem for unitary groups over CM fields*,
  Definition 2.20.
-/

public section

open Module LinearMap Representation

universe u

namespace Subgroup

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  (H : Subgroup (GeneralLinearGroup K V))

/-- A subgroup `H` of `GL(V)` is *weakly adequate* if its semisimple elements span `End V`. -/
def IsWeaklyAdequate : Prop :=
  Submodule.span K ((fun h : H ↦ ((h : GeneralLinearGroup K V) : End K V)) ''
    {h | End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V)}) = ⊤

variable {H} in
/-- Weak adequacy unfolded: the semisimple elements of `H` span `End V`. -/
theorem isWeaklyAdequate_def : H.IsWeaklyAdequate ↔
    Submodule.span K ((fun h : H ↦ ((h : GeneralLinearGroup K V) : End K V)) ''
      {h | End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V)}) = ⊤ :=
  Iff.rfl

/-- A subgroup `H` of `GL(V)` is *nearly adequate* (Boxer–Calegari–Gee–Pilloni, Definition 5.3.3)
if it is weakly adequate and has no cohomology in degree one with coefficients in the trivial
representation `K` or in the conjugation representation on `End V`. -/
structure IsNearlyAdequate : Prop where
  /-- The semisimple elements of `H` span `End V`. -/
  isWeaklyAdequate : H.IsWeaklyAdequate
  /-- `H¹(H, K) = 0`. -/
  subsingleton_H1_trivial : Subsingleton (groupCohomology.H1 (Rep.trivial K H K))
  /-- `H¹(H, End V) = 0`, for the conjugation action of `H` on `End V`. -/
  subsingleton_H1_end : Subsingleton (groupCohomology.H1
    (Rep.of (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V))))

variable [DecidableEq K]

/-- A subgroup `H` of `GL(V)` is *relaxed adequate* if it has no cohomology in degree one with
coefficients in the trivial representation `K` or in the conjugation representation on `End V`,
and every simple subrepresentation `W` of `End V` contains some `w` with `trace (e_{σ,α} * w) ≠ 0`
for a semisimple `σ ∈ H` and an eigenspace projection `e_{σ,α} = scalarOn σ (Pi.single α 1)`.
This is Thorne's adequacy with `H¹(H, End V / K) = 0` weakened to `H¹(H, End V) = 0`. -/
structure IsRelaxedAdequate : Prop where
  /-- `H¹(H, K) = 0`. -/
  subsingleton_H1_trivial : Subsingleton (groupCohomology.H1 (Rep.trivial K H K))
  /-- `H¹(H, End V) = 0`, for the conjugation action of `H` on `End V`. -/
  subsingleton_H1_end : Subsingleton (groupCohomology.H1
    (Rep.of (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V))))
  /-- The trace condition on the simple subrepresentations of `End V`. -/
  exists_trace_scalarOn_mul_ne_zero :
    ∀ W : (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V)).invtSubmodule, IsAtom W →
      ∃ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) ∧ ∃ α : K,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn ((h : GeneralLinearGroup K V) : End K V) (Pi.single α 1) * w) ≠ 0

variable {H} [FiniteDimensional K V]

omit [DecidableEq K] in
/-- A subgroup of `GL(V)` is weakly adequate if and only if the trace annihilator of its
semisimple elements vanishes. -/
theorem isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot :
    H.IsWeaklyAdequate ↔ (ofDistribMulAction K H V).semisimpleTraceAnnihilator = ⊥ :=
  -- the tautological representation sends `h` to `((h : GL(V)) : End V)` by definition
  (semisimpleTraceAnnihilator_eq_bot_iff (ofDistribMulAction K H V)).symm

/-- The trace condition of relaxed adequacy implies weak adequacy, over any field. -/
theorem IsRelaxedAdequate.isWeaklyAdequate (hH : H.IsRelaxedAdequate) : H.IsWeaklyAdequate :=
  isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot.mpr <|
    semisimpleTraceAnnihilator_eq_bot_of_forall_isAtom _ le_top fun W hW _ ↦
      -- the tautological representation sends `h` to `((h : GL(V)) : End V)` by definition
      hH.exists_trace_scalarOn_mul_ne_zero W hW

/-- A relaxed adequate subgroup of `GL(V)` is nearly adequate, over any field. -/
theorem IsRelaxedAdequate.isNearlyAdequate (hH : H.IsRelaxedAdequate) : H.IsNearlyAdequate where
  isWeaklyAdequate := hH.isWeaklyAdequate
  subsingleton_H1_trivial := hH.subsingleton_H1_trivial
  subsingleton_H1_end := hH.subsingleton_H1_end

/-- If `K` contains the eigenvalues of the semisimple elements of a weakly adequate subgroup `H`
of `GL(V)`, then the trace condition of relaxed adequacy holds for `H`. -/
theorem IsWeaklyAdequate.exists_trace_scalarOn_mul_ne_zero (hH : H.IsWeaklyAdequate)
    (hsplit : ∀ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) →
      (minpoly K ((h : GeneralLinearGroup K V) : End K V)).Splits)
    (W : (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V)).invtSubmodule)
    (hW : IsAtom W) :
    ∃ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) ∧ ∃ α : K,
      ∃ w ∈ (W : Submodule K (End K V)),
        trace K V (End.scalarOn ((h : GeneralLinearGroup K V) : End K V) (Pi.single α 1) * w) ≠ 0 :=
  -- the tautological representation sends `h` to `((h : GL(V)) : End V)` by definition
  ((ofDistribMulAction K H V).semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom hsplit).mp
    (isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot.mp hH) W hW

/-- If `K` contains the eigenvalues of the semisimple elements of a nearly adequate subgroup `H`
of `GL(V)`, then `H` is relaxed adequate. -/
theorem IsNearlyAdequate.isRelaxedAdequate (hH : H.IsNearlyAdequate)
    (hsplit : ∀ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) →
      (minpoly K ((h : GeneralLinearGroup K V) : End K V)).Splits) :
    H.IsRelaxedAdequate where
  subsingleton_H1_trivial := hH.subsingleton_H1_trivial
  subsingleton_H1_end := hH.subsingleton_H1_end
  exists_trace_scalarOn_mul_ne_zero := hH.isWeaklyAdequate.exists_trace_scalarOn_mul_ne_zero hsplit

/-- If `K` contains the eigenvalues of the semisimple elements of a subgroup `H` of `GL(V)`, for
instance if `K` is a finite field containing the eigenvalues of all elements of `H`, then `H` is
relaxed adequate if and only if it is nearly adequate (compare Boxer–Calegari–Gee–Pilloni,
Lemma 5.3.1 and Remark 5.3.4). -/
theorem isRelaxedAdequate_iff_isNearlyAdequate
    (hsplit : ∀ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) →
      (minpoly K ((h : GeneralLinearGroup K V) : End K V)).Splits) :
    H.IsRelaxedAdequate ↔ H.IsNearlyAdequate :=
  ⟨IsRelaxedAdequate.isNearlyAdequate, fun hH ↦ hH.isRelaxedAdequate hsplit⟩

omit [DecidableEq K] in
/-- The trivial subgroup of `GL(V)` is weakly adequate if and only if `V` has dimension at most
one: its only element spans a line in `End V`, which has dimension `(dim V)²`. -/
theorem isWeaklyAdequate_bot_iff :
    (⊥ : Subgroup (GeneralLinearGroup K V)).IsWeaklyAdequate ↔ finrank K V ≤ 1 := by
  have himage : (fun h : (⊥ : Subgroup (GeneralLinearGroup K V)) ↦
      ((h : GeneralLinearGroup K V) : End K V)) ''
      {h | End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V)} = {1} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨1, End.isSemisimple_id, rfl⟩, ?_⟩
    rintro _ ⟨⟨g, hg⟩, -, rfl⟩
    obtain rfl := mem_bot.mp hg
    rfl
  have hrank : finrank K V ≤ 1 ↔ finrank K (End K V) ≤ 1 := by
    rw [finrank_linearMap]
    constructor <;> intro <;> nlinarith
  rw [isWeaklyAdequate_def, himage, hrank]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← finrank_top K (End K V), ← h]
    simpa using finrank_span_le_card ({1} : Set (End K V))
  · rcases subsingleton_or_nontrivial (End K V) with _ | _
    · exact Subsingleton.elim _ _
    · refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton one_ne_zero]
      exact (le_antisymm h finrank_pos).symm

omit [DecidableEq K] in
/-- The trivial subgroup of `GL(V)` is nearly adequate if and only if `V` has dimension at most
one: the trivial group has no cohomology in positive degrees. -/
theorem isNearlyAdequate_bot_iff :
    (⊥ : Subgroup (GeneralLinearGroup K V)).IsNearlyAdequate ↔ finrank K V ≤ 1 :=
  ⟨fun h ↦ isWeaklyAdequate_bot_iff.mp h.isWeaklyAdequate, fun h ↦
    { isWeaklyAdequate := isWeaklyAdequate_bot_iff.mpr h
      subsingleton_H1_trivial :=
        ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton _ 0)
      subsingleton_H1_end :=
        ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton _ 0) }⟩

/-- The trivial subgroup of `GL(V)` is relaxed adequate if and only if `V` has dimension at most
one. In higher dimension the trace condition fails on the trace-zero lines of `End V`, although
the trivial group has no cohomology in positive degrees. -/
theorem isRelaxedAdequate_bot_iff :
    (⊥ : Subgroup (GeneralLinearGroup K V)).IsRelaxedAdequate ↔ finrank K V ≤ 1 := by
  refine ⟨fun h ↦ isWeaklyAdequate_bot_iff.mp h.isWeaklyAdequate, fun h ↦
    (isNearlyAdequate_bot_iff.mpr h).isRelaxedAdequate fun g _ ↦
      Polynomial.Splits.of_natDegree_le_one ((minpoly.natDegree_le _).trans ?_)⟩
  -- in dimension at most one, every minimal polynomial has degree at most `(dim V)² ≤ 1`
  rw [finrank_linearMap]
  nlinarith

end Subgroup
