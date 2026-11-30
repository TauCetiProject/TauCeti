/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.Trace.Nondegenerate

/-!
# Weak adequacy with the full adjoint

Let `ρ` be a representation of a monoid `G` on a finite-dimensional vector space `V` over a field
`K`, with image `H = ρ(G)`, and let `H^ss` be its set of semisimple elements. The
*trace annihilator* of `H^ss` is the subspace

  `U = {w ∈ End V : trace (g * w) = 0 for every g ∈ H^ss}`

(`Representation.semisimpleTraceAnnihilator`). Weak adequacy of `H` is the condition that `H^ss`
spans `End V`, and the trace condition in the definition of adequacy asks that every simple
`K[H]`-submodule `W` of the adjoint representation `End V` (for `G` a group, so that `H` acts on
`End V` by conjugation)
contain some `w` with `trace (e_{g,α} * w) ≠ 0`, where `g ∈ H^ss` and `e_{g,α}` is the projection
onto the `α`-eigenspace of `g` along the others. This file shows that both conditions say `U = 0`.

* `U` consists of trace-zero endomorphisms, since `1 ∈ H^ss`, with equality for a trivial
  representation; and when `G` is a group, `U` is stable under conjugation by `H`, since conjugates
  of semisimple elements are semisimple.
* By nondegeneracy of the trace pairing on `End V`, `U = 0` exactly when `H^ss` spans `End V`.
* Over an algebraically closed field, `U` is equally cut out by the projections `e_{g,α}`: each
  is a polynomial in `g`, the powers of `g` lie in `H^ss`, and conversely
  `g = ∑ α, α • e_{g,α}`.
* Over an algebraically closed field, `U = 0` exactly when the trace condition holds for the
  simple submodules of `End V`, and equally for those of the trace-zero endomorphisms: `U` is a
  submodule of both, and a nonzero submodule of a finite-dimensional representation contains a
  simple one.

The eigenspace projection `e_{g,α}` is `Module.End.scalarOn g (Pi.single α 1)`, and the simple
`K[H]`-submodules of `End V` are the atoms of the lattice of invariant submodules of the
conjugation representation `Representation.linHom ρ ρ`.

## Main definitions

* `Representation.semisimpleTraceAnnihilator ρ`: the subspace `U` of endomorphisms `w` with
  `trace (ρ g * w) = 0` whenever `ρ g` is semisimple.

## Main results

* `Representation.semisimpleTraceAnnihilator_le_ker_trace`: `U` consists of trace-zero
  endomorphisms; `Representation.semisimpleTraceAnnihilator_eq_ker_trace`: for a trivial
  representation it is all of them.
* `Representation.semisimpleTraceAnnihilator_mem_invtSubmodule`: `U` is a subrepresentation of the
  conjugation representation on `End V`.
* `Representation.semisimpleTraceAnnihilator_eq_bot_iff`: `U = 0` if and only if the semisimple
  elements of the image span `End V`.
* `Representation.mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul`: over an
  algebraically closed field, `U` is cut out by the eigenspace projections of the semisimple
  elements.
* `Representation.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom`: over an algebraically
  closed field, `U = 0` if and only if every simple submodule of `End V` satisfies the trace
  condition; `Representation.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_le_ker_trace` is
  the same with only the simple submodules of trace-zero endomorphisms, and
  `Representation.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le` the common form for the
  simple submodules of any subspace containing `U`.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, *Modularity theorems for abelian surfaces*,
  Lemma 5.3.1 and Definitions 5.3.2–5.3.3.
* J. Thorne, *On the automorphy of l-adic Galois representations with small residual image*,
  Definition 2.3.
* R. Guralnick, F. Herzig, R. Taylor, J. Thorne, *Adequate subgroups*, appendix to Thorne's paper.
-/

public section

open Module LinearMap

namespace Representation

section Monoid

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- The *trace annihilator* of the semisimple elements of the image of `ρ`: the endomorphisms `w`
with `trace (ρ g * w) = 0` for every `g` such that `ρ g` is semisimple. Its vanishing is weak
adequacy of the image (`Representation.semisimpleTraceAnnihilator_eq_bot_iff`). -/
noncomputable def semisimpleTraceAnnihilator : Submodule K (End K V) :=
  ⨅ (g : G) (_ : End.IsSemisimple (ρ g)), ker (trace K V ∘ₗ mulLeft K (ρ g))

variable {ρ} in
/-- Membership in the trace annihilator, unfolded. -/
@[simp]
theorem mem_semisimpleTraceAnnihilator {w : End K V} :
    w ∈ ρ.semisimpleTraceAnnihilator ↔ ∀ g, End.IsSemisimple (ρ g) → trace K V (ρ g * w) = 0 := by
  simp [semisimpleTraceAnnihilator]

/-- The trace annihilator consists of trace-zero endomorphisms, since `ρ 1 = 1` is semisimple. -/
theorem semisimpleTraceAnnihilator_le_ker_trace :
    ρ.semisimpleTraceAnnihilator ≤ ker (trace K V) := fun w hw ↦ by
  simpa using mem_semisimpleTraceAnnihilator.mp hw 1
    (by rw [map_one, End.one_eq_id]; exact End.isSemisimple_id)

/-- For a trivial representation, such as `Representation.trivial`, the trace annihilator is the
space of all trace-zero endomorphisms. -/
@[simp]
theorem semisimpleTraceAnnihilator_eq_ker_trace [ρ.IsTrivial] :
    ρ.semisimpleTraceAnnihilator = ker (trace K V) := by
  ext w
  have hid : End.IsSemisimple (1 : End K V) := by
    rw [End.one_eq_id]; exact End.isSemisimple_id
  simp [isTrivial_def ρ, ← End.one_eq_id, hid]

variable [FiniteDimensional K V]

/-- The trace annihilator vanishes if and only if the semisimple elements of the image of `ρ` span
`End V`: the trace pairing on `End V` is nondegenerate. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔
      Submodule.span K (ρ '' {g | End.IsSemisimple (ρ g)}) = ⊤ := by
  let B : LinearMap.BilinForm K (End K V) := (mul K (End K V)).compr₂ (trace K V)
  have hB : B.Nondegenerate := nondegenerate_mul_compr₂_trace
  set S := Submodule.span K (ρ '' {g | End.IsSemisimple (ρ g)})
  have hmem (w : End K V) :
      w ∈ ρ.semisimpleTraceAnnihilator ↔ B.toDual hB w ∈ S.dualAnnihilator := by
    have hle : (∀ f ∈ S, B.toDual hB w f = 0) ↔ S ≤ ker (B.toDual hB w) := by
      simp [IsConcreteLE.le_iff]
    rw [Submodule.mem_dualAnnihilator, hle, Submodule.span_le, Set.image_subset_iff,
      mem_semisimpleTraceAnnihilator]
    refine forall_congr' fun g ↦ ?_
    simp [LinearMap.BilinForm.toDual_def, B, trace_mul_comm K w]
  refine ⟨fun h ↦ Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr fun φ hφ ↦ ?_),
    fun h ↦ eq_bot_iff.mpr fun w hw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (B.toDual hB).surjective φ
    have hw := (hmem w).mpr hφ
    rw [h, Submodule.mem_bot] at hw
    simp [hw]
  · rw [hmem, h, Submodule.dualAnnihilator_top, Submodule.mem_bot] at hw
    simpa using hw

variable [IsAlgClosed K] [DecidableEq K]

variable {ρ} in
/-- Over an algebraically closed field, the trace annihilator is cut out by the eigenspace
projections `e_{g,α} = scalarOn (ρ g) (Pi.single α 1)` of the semisimple elements `ρ g`: each
`e_{g,α}` is a polynomial in `ρ g`, whose powers are again semisimple elements of the image, and
`ρ g = ∑ α, α • e_{g,α}`. -/
theorem mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul {w : End K V} :
    w ∈ ρ.semisimpleTraceAnnihilator ↔ ∀ g, End.IsSemisimple (ρ g) →
      ∀ α, trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) = 0 := by
  rw [mem_semisimpleTraceAnnihilator]
  refine ⟨fun hw g hg α ↦ ?_, fun hw g hg ↦ ?_⟩
  · obtain ⟨p, hp⟩ := Algebra.adjoin_singleton_eq_range_aeval K (ρ g) ▸
      hg.scalarOn_mem_adjoin_singleton (Pi.single α 1)
    rw [← hp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range,
      Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_mul_assoc, map_smul, ← map_pow, hw _ (by rw [map_pow]; exact hg.pow i), smul_zero]
  · rw [← hg.sum_smul_scalarOn_single, Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun α _ ↦ by rw [smul_mul_assoc, map_smul, hw g hg α, smul_zero]

end Monoid

section Group

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)

/-- The trace annihilator is stable under the conjugation action of `G` on `End V`: a conjugate
of a semisimple endomorphism is semisimple. -/
theorem semisimpleTraceAnnihilator_mem_invtSubmodule :
    ρ.semisimpleTraceAnnihilator ∈ (linHom ρ ρ).invtSubmodule := by
  refine (linHom ρ ρ).mem_invtSubmodule.mpr fun g w hw ↦ ?_
  rw [Submodule.mem_comap, mem_semisimpleTraceAnnihilator] at *
  intro h hh
  -- `ρ (g⁻¹ * h * g)` is the conjugate of `ρ h` by `ρ g⁻¹`, hence semisimple
  have hss : End.IsSemisimple (ρ (g⁻¹ * h * g)) := by
    have := (GeneralLinearGroup.isSemisimple_conj_iff (ρ.asGroupHom h) (ρ.asGroupHom g⁻¹)).mpr
      ((GeneralLinearGroup.isSemisimple_def _).mpr (by rwa [asGroupHom_apply]))
    rwa [← map_mul, ← map_inv, inv_inv, ← map_mul, GeneralLinearGroup.isSemisimple_def,
      asGroupHom_apply] at this
  have key := hw _ hss
  rw [map_mul ρ, map_mul ρ] at key
  rw [linHom_apply, ← End.mul_eq_comp, ← End.mul_eq_comp, ← mul_assoc, ← mul_assoc,
    trace_mul_comm]
  simpa only [mul_assoc] using key

variable [FiniteDimensional K V] [IsAlgClosed K] [DecidableEq K]

/-- Over an algebraically closed field, let `N` be a subspace of `End V` containing the trace
annihilator. The trace annihilator vanishes if and only if every simple subrepresentation `W ⊆ N`
of the conjugation representation on `End V` contains some `w` with `trace (e_{g,α} * w) ≠ 0` for
a semisimple `ρ g` and an eigenspace projection `e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le {N : Submodule K (End K V)}
    (hN : ρ.semisimpleTraceAnnihilator ≤ N) :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔ ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      (W : Submodule K (End K V)) ≤ N → ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0 := by
  refine ⟨fun hU W hW _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, hwW, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      fun hW₀ ↦ hW.1 (Subtype.ext hW₀)
    have hw : w ∉ ρ.semisimpleTraceAnnihilator := by
      rwa [hU, Submodule.mem_bot]
    rw [mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul] at hw
    push Not at hw
    obtain ⟨g, hg, α, hα⟩ := hw
    exact ⟨g, hg, α, w, hwW, hα⟩
  · -- a nonzero trace annihilator would contain a simple subrepresentation, violating `h`
    by_contra hU
    obtain hbot | ⟨W, hW, hWU⟩ := IsAtomic.eq_bot_or_exists_atom_le
      (⟨_, ρ.semisimpleTraceAnnihilator_mem_invtSubmodule⟩ : (linHom ρ ρ).invtSubmodule)
    · exact hU (congrArg Subtype.val hbot)
    have hWU' : (W : Submodule K (End K V)) ≤ ρ.semisimpleTraceAnnihilator := hWU
    obtain ⟨g, hg, α, w, hwW, hw⟩ := h W hW (hWU'.trans hN)
    exact hw (mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul.mp (hWU' hwW) g hg α)

/-- Over an algebraically closed field, the trace annihilator vanishes if and only if every simple
subrepresentation `W` of the conjugation representation on `End V` contains some `w` with
`trace (e_{g,α} * w) ≠ 0` for a semisimple `ρ g` and an eigenspace projection
`e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`: the trace condition on the full adjoint. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔ ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0 := by
  simpa using ρ.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le le_top

/-- Over an algebraically closed field, the trace annihilator vanishes if and only if every simple
subrepresentation `W` of trace-zero endomorphisms contains some `w` with `trace (e_{g,α} * w) ≠ 0`
for a semisimple `ρ g` and an eigenspace projection `e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`: the
trace condition on the trace-zero adjoint, equivalent to the one on the full adjoint in every
characteristic. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_le_ker_trace :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔ ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      (W : Submodule K (End K V)) ≤ ker (trace K V) → ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0 :=
  ρ.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le
    ρ.semisimpleTraceAnnihilator_le_ker_trace

end Group

end Representation
