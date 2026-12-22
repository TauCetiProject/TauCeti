/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Submodule
public import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.JordanChevalley.Functoriality
import TauCeti.LinearAlgebra.Trace.Basic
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
* When `K` contains the eigenvalues of the elements of `H^ss` (the minimal polynomial of each
  splits over `K`), `U` is equally cut out by the projections `e_{g,α}`: each is a polynomial in
  `g`, the powers of `g` lie in `H^ss`, and conversely `g = ∑ α, α • e_{g,α}` since the
  eigenspaces of `g` span `V`.
* Under the same hypothesis on `K`, `U = 0` exactly when the trace condition holds for the
  simple submodules of `End V`, and equally for those of the trace-zero endomorphisms: `U` is a
  submodule of both, and a nonzero submodule of a finite-dimensional representation contains a
  simple one.

The hypothesis on `K` holds over an algebraically closed field, and over a finite field `k` that
contains the eigenvalues of the elements of `H`: there the trace condition is the one over `k`, on
the simple `k[H]`-submodules of `End V`, with the eigenvalues `α` in `k`.

The eigenspace projection `e_{g,α}` is `Module.End.scalarOn g (Pi.single α 1)`, and the simple
`K[H]`-submodules of `End V` are the atoms of the lattice of invariant submodules of the
conjugation representation `Representation.linHom ρ ρ`.

For a subgroup `H` of `GL(V)` itself, weak adequacy is the predicate `Subgroup.IsWeaklyAdequate`,
and the results above apply to its tautological representation
`Representation.ofDistribMulAction K H V`.

## Main definitions

* `Representation.semisimpleTraceAnnihilator ρ`: the subspace `U` of endomorphisms `w` with
  `trace (ρ g * w) = 0` whenever `ρ g` is semisimple;
  `Representation.semisimpleTraceAnnihilator_eq_orthogonal` presents it as the orthogonal of the
  span of the semisimple elements for the trace form.
* `Subgroup.IsWeaklyAdequate H`: the semisimple elements of a subgroup `H` of `GL(V)` span
  `End V`.

## Main results

* `Representation.semisimpleTraceAnnihilator_le_ker_trace`: `U` consists of trace-zero
  endomorphisms; `Representation.semisimpleTraceAnnihilator_eq_ker_trace`: for a trivial
  representation it is all of them.
* `Representation.semisimpleTraceAnnihilator_mem_invtSubmodule`: `U` is a subrepresentation of the
  conjugation representation on `End V`.
* `Representation.semisimpleTraceAnnihilator_eq_bot_iff`: `U = 0` if and only if the semisimple
  elements of the image span `End V`.
* `Representation.trace_scalarOn_mul_eq_zero_of_mem_semisimpleTraceAnnihilator`: over any field,
  `U` pairs to zero with the eigenspace projections of the semisimple elements;
  `Representation.mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul`: over a field
  containing their eigenvalues, `U` is cut out by these projections.
* `Representation.semisimpleTraceAnnihilator_eq_bot_of_forall_isAtom`: over any field, the trace
  condition on the simple submodules of a subspace containing `U` forces `U = 0`.
* `Representation.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom`: over such a field,
  `U = 0` if and only if every simple submodule of `End V` satisfies the trace condition;
  `Representation.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_le_ker_trace` is the same
  with only the simple submodules of trace-zero endomorphisms, and
  `Representation.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le` the common form for the
  simple submodules of any subspace containing `U`.
* `Subgroup.isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot`: a subgroup of `GL(V)` is
  weakly adequate if and only if `U = 0` for its tautological representation;
  `Subgroup.IsWeaklyAdequate.exists_trace_scalarOn_mul_ne_zero`: over a field containing the
  eigenvalues of its semisimple elements, a weakly adequate subgroup satisfies the trace condition
  on the simple submodules of `End V`.
* `Subgroup.isWeaklyAdequate_bot_iff`: the trivial subgroup is weakly adequate exactly when `V`
  has dimension at most one.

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
with `trace (ρ g * w) = 0` for every `g` such that `ρ g` is semisimple, that is, the orthogonal of
their span for the trace form. Its vanishing is weak adequacy of the image
(`Representation.semisimpleTraceAnnihilator_eq_bot_iff`). -/
noncomputable def semisimpleTraceAnnihilator : Submodule K (End K V) :=
  BilinForm.orthogonal ((mul K (End K V)).compr₂ (trace K V))
    (Submodule.span K (ρ '' {g | End.IsSemisimple (ρ g)}))

/-- The trace annihilator is the orthogonal, for the trace form `(f, g) ↦ trace (f * g)` on
`End V`, of the span of the semisimple elements of the image of `ρ`. -/
theorem semisimpleTraceAnnihilator_eq_orthogonal :
    ρ.semisimpleTraceAnnihilator = BilinForm.orthogonal ((mul K (End K V)).compr₂ (trace K V))
      (Submodule.span K (ρ '' {g | End.IsSemisimple (ρ g)})) :=
  (rfl)

variable {ρ} in
/-- Membership in the trace annihilator, unfolded. -/
@[simp]
theorem mem_semisimpleTraceAnnihilator {w : End K V} :
    w ∈ ρ.semisimpleTraceAnnihilator ↔ ∀ g, End.IsSemisimple (ρ g) → trace K V (ρ g * w) = 0 := by
  rw [semisimpleTraceAnnihilator_eq_orthogonal, BilinForm.mem_orthogonal_iff]
  simp_rw [← flip_apply (f := (mul K (End K V)).compr₂ (trace K V)), ← mem_ker]
  rw [← IsMemLE.le_iff_mem_imp_mem, Submodule.span_le, Set.image_subset_iff]
  simp [Set.subset_def]

/-- The trace annihilator consists of trace-zero endomorphisms, since `ρ 1 = 1` is semisimple. -/
theorem semisimpleTraceAnnihilator_le_ker_trace :
    ρ.semisimpleTraceAnnihilator ≤ ker (trace K V) := fun w hw ↦ by
  simpa using mem_semisimpleTraceAnnihilator.mp hw 1 (by rw [map_one]; exact End.isSemisimple_id)

/-- For a trivial representation, such as `Representation.trivial`, the trace annihilator is the
space of all trace-zero endomorphisms. -/
@[simp]
theorem semisimpleTraceAnnihilator_eq_ker_trace [ρ.IsTrivial] :
    ρ.semisimpleTraceAnnihilator = ker (trace K V) := by
  ext w
  simp [isTrivial_def ρ, End.isSemisimple_id, End.mul_eq_comp]

variable {ρ} in
/-- Over any field, every element of the trace annihilator pairs to zero, for the trace form, with
each `scalarOn (ρ g) (Pi.single α 1)` for semisimple `ρ g`. This operator is the `α`-eigenspace
projection when the eigenspaces span and zero otherwise. In infinite dimension the trace itself
is zero. -/
theorem trace_scalarOn_mul_eq_zero_of_mem_semisimpleTraceAnnihilator [DecidableEq K]
    {w : End K V} (hw : w ∈ ρ.semisimpleTraceAnnihilator) {g : G}
    (hg : End.IsSemisimple (ρ g)) (α : K) :
    trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) = 0 := by
  by_cases! hV : ¬Module.Finite K V
  · rw [TauCeti.LinearMap.trace_eq_zero_of_not_finite hV, LinearMap.zero_apply]
  rw [mem_semisimpleTraceAnnihilator] at hw
  -- `e_{g,α}` is a polynomial in `ρ g`, whose powers are semisimple elements of the image
  obtain ⟨p, hp⟩ := Algebra.adjoin_singleton_eq_range_aeval K (ρ g) ▸
    End.scalarOn_mem_adjoin_singleton (ρ g) (Algebra.IsIntegral.isIntegral _) (Pi.single α 1)
  rw [← hp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_eq_sum_range,
    Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [smul_mul_assoc, map_smul, ← map_pow, hw _ (by rw [map_pow]; exact hg.pow i), smul_zero]

variable [FiniteDimensional K V]

/-- The trace annihilator vanishes if and only if the semisimple elements of the image of `ρ` span
`End V`: the trace pairing on `End V` is nondegenerate. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔
      Submodule.span K (ρ '' {g | End.IsSemisimple (ρ g)}) = ⊤ := by
  have hB := nondegenerate_mul_compr₂_trace (K := K) (V := V)
  have hRefl : BilinForm.IsRefl ((mul K (End K V)).compr₂ (trace K V)) := fun f g h ↦ by
    simpa [trace_mul_comm K g f] using h
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [semisimpleTraceAnnihilator_eq_orthogonal] at h
    rw [← BilinForm.orthogonal_orthogonal hB hRefl (Submodule.span K _), h,
      BilinForm.orthogonal_bot]
  · rw [semisimpleTraceAnnihilator_eq_orthogonal, h, BilinForm.orthogonal_top_eq_bot hB]

variable [DecidableEq K]

variable {ρ} in
/-- If `K` contains the eigenvalues of the semisimple elements `ρ g` of the image, for instance if
`K` is algebraically closed, then the trace annihilator is cut out by their eigenspace projections
`e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`. -/
theorem mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul
    (hρ : ∀ g, End.IsSemisimple (ρ g) → (minpoly K (ρ g)).Splits) {w : End K V} :
    w ∈ ρ.semisimpleTraceAnnihilator ↔ ∀ g, End.IsSemisimple (ρ g) →
      ∀ α, trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) = 0 := by
  refine ⟨fun hw g hg α ↦ trace_scalarOn_mul_eq_zero_of_mem_semisimpleTraceAnnihilator hw hg α,
    fun hw ↦ mem_semisimpleTraceAnnihilator.mpr fun g hg ↦ ?_⟩
  -- `ρ g = ∑ α, α • e_{g,α}`, as the eigenspaces of `ρ g` span
  have hspan := hg.iSup_maxGenEigenspace_eq_top_iff.mpr
    (hg.iSup_eigenspace_eq_top_of_splits (hρ g hg))
  rw [← hg.sum_smul_scalarOn_single hspan, Finset.sum_mul, map_sum]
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
  have hconj : End.IsSemisimple (ρ (g⁻¹ * h * g⁻¹⁻¹)) ↔ End.IsSemisimple (ρ h) := by
    simpa only [← map_mul, ← map_inv, GeneralLinearGroup.isSemisimple_def, asGroupHom_apply] using
      GeneralLinearGroup.isSemisimple_conj_iff (ρ.asGroupHom h) (ρ.asGroupHom g⁻¹)
  have key := hw (g⁻¹ * h * g⁻¹⁻¹) (hconj.mpr hh)
  rw [inv_inv, map_mul ρ, map_mul ρ] at key
  rw [linHom_apply, ← End.mul_eq_comp, ← End.mul_eq_comp, ← mul_assoc, ← mul_assoc,
    trace_mul_comm]
  simpa only [mul_assoc] using key

variable [FiniteDimensional K V] [DecidableEq K]

/-- Let `N` be a subspace of `End V` containing the trace annihilator. If every simple
subrepresentation `W ⊆ N` of the conjugation representation on `End V` contains some `w` with
`trace (e_{g,α} * w) ≠ 0` for a semisimple `ρ g` and an eigenspace projection
`e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`, then the trace annihilator vanishes. No hypothesis on
the eigenvalues is needed in this direction. -/
theorem semisimpleTraceAnnihilator_eq_bot_of_forall_isAtom {N : Submodule K (End K V)}
    (hN : ρ.semisimpleTraceAnnihilator ≤ N)
    (h : ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      (W : Submodule K (End K V)) ≤ N → ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0) :
    ρ.semisimpleTraceAnnihilator = ⊥ := by
  -- a nonzero trace annihilator would contain a simple subrepresentation, violating `h`
  by_contra hU
  obtain hbot | ⟨W, hW, hWU⟩ := IsAtomic.eq_bot_or_exists_atom_le
    (⟨_, ρ.semisimpleTraceAnnihilator_mem_invtSubmodule⟩ : (linHom ρ ρ).invtSubmodule)
  · exact hU (congrArg Subtype.val hbot)
  have hWU' : (W : Submodule K (End K V)) ≤ ρ.semisimpleTraceAnnihilator :=
    Subtype.coe_le_coe.mpr hWU
  obtain ⟨g, hg, α, w, hwW, hw⟩ := h W hW (hWU'.trans hN)
  exact hw (trace_scalarOn_mul_eq_zero_of_mem_semisimpleTraceAnnihilator (hWU' hwW) hg α)

/-- Suppose that `K` contains the eigenvalues of the semisimple elements `ρ g` of the image, for
instance that `K` is algebraically closed, and let `N` be a subspace of `End V` containing the trace
annihilator. The trace annihilator vanishes if and only if every simple subrepresentation `W ⊆ N`
of the conjugation representation on `End V` contains some `w` with `trace (e_{g,α} * w) ≠ 0` for
a semisimple `ρ g` and an eigenspace projection `e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le
    (hρ : ∀ g, End.IsSemisimple (ρ g) → (minpoly K (ρ g)).Splits) {N : Submodule K (End K V)}
    (hN : ρ.semisimpleTraceAnnihilator ≤ N) :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔ ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      (W : Submodule K (End K V)) ≤ N → ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0 := by
  refine ⟨fun hU W hW _ ↦ ?_, ρ.semisimpleTraceAnnihilator_eq_bot_of_forall_isAtom hN⟩
  obtain ⟨w, hwW, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    fun hW₀ ↦ hW.1 (Subtype.ext hW₀)
  have hw : w ∉ ρ.semisimpleTraceAnnihilator := by
    rwa [hU, Submodule.mem_bot]
  rw [mem_semisimpleTraceAnnihilator_iff_forall_trace_scalarOn_mul hρ] at hw
  push Not at hw
  obtain ⟨g, hg, α, hα⟩ := hw
  exact ⟨g, hg, α, w, hwW, hα⟩

/-- Suppose that `K` contains the eigenvalues of the semisimple elements `ρ g` of the image, for
instance that `K` is algebraically closed. The trace annihilator vanishes if and only if every
simple subrepresentation `W` of the conjugation representation on `End V` contains some `w` with
`trace (e_{g,α} * w) ≠ 0` for a semisimple `ρ g` and an eigenspace projection
`e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`: the trace condition on the full adjoint. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom
    (hρ : ∀ g, End.IsSemisimple (ρ g) → (minpoly K (ρ g)).Splits) :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔ ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0 := by
  simpa using ρ.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le hρ le_top

/-- Suppose that `K` contains the eigenvalues of the semisimple elements `ρ g` of the image, for
instance that `K` is algebraically closed. The trace annihilator vanishes if and only if every
simple subrepresentation `W` of trace-zero endomorphisms contains some `w` with
`trace (e_{g,α} * w) ≠ 0` for a semisimple `ρ g` and an eigenspace projection
`e_{g,α} = scalarOn (ρ g) (Pi.single α 1)`: the trace condition on the trace-zero adjoint,
equivalent to the one on the full adjoint in every characteristic. -/
theorem semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_le_ker_trace
    (hρ : ∀ g, End.IsSemisimple (ρ g) → (minpoly K (ρ g)).Splits) :
    ρ.semisimpleTraceAnnihilator = ⊥ ↔ ∀ W : (linHom ρ ρ).invtSubmodule, IsAtom W →
      (W : Submodule K (End K V)) ≤ ker (trace K V) → ∃ g, End.IsSemisimple (ρ g) ∧ ∃ α,
        ∃ w ∈ (W : Submodule K (End K V)),
          trace K V (End.scalarOn (ρ g) (Pi.single α 1) * w) ≠ 0 :=
  ρ.semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom_of_le hρ
    ρ.semisimpleTraceAnnihilator_le_ker_trace

end Group

section GeneralLinearGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The tautological representation of a subgroup `H` of `GL(V)` on `V` sends `h` to the
endomorphism `h` of `V`. -/
@[simp]
theorem ofDistribMulAction_generalLinearGroup_apply {H : Subgroup (GeneralLinearGroup K V)}
    (h : H) : ofDistribMulAction K H V h = ((h : GeneralLinearGroup K V) : End K V) :=
  LinearMap.ext fun _ ↦ rfl

end GeneralLinearGroup

end Representation

namespace Subgroup

open Representation

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (H : Subgroup (GeneralLinearGroup K V))

/-- A subgroup `H` of `GL(V)` is *weakly adequate* if its semisimple elements span `End V`. -/
def IsWeaklyAdequate : Prop :=
  Submodule.span K ((fun h : H ↦ ((h : GeneralLinearGroup K V) : End K V)) ''
    {h | End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V)}) = ⊤

variable {H}

/-- Weak adequacy unfolded: the semisimple elements of `H` span `End V`. -/
theorem isWeaklyAdequate_def : H.IsWeaklyAdequate ↔
    Submodule.span K ((fun h : H ↦ ((h : GeneralLinearGroup K V) : End K V)) ''
      {h | End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V)}) = ⊤ :=
  Iff.rfl

variable [FiniteDimensional K V]

/-- A subgroup of `GL(V)` is weakly adequate if and only if the trace annihilator of its
semisimple elements vanishes. -/
theorem isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot :
    H.IsWeaklyAdequate ↔ (ofDistribMulAction K H V).semisimpleTraceAnnihilator = ⊥ := by
  rw [semisimpleTraceAnnihilator_eq_bot_iff, isWeaklyAdequate_def,
    funext ofDistribMulAction_generalLinearGroup_apply]

/-- If `K` contains the eigenvalues of the semisimple elements of a weakly adequate subgroup `H`
of `GL(V)`, then every simple subrepresentation `W` of the conjugation representation on `End V`
contains some `w` with `trace (e_{σ,α} * w) ≠ 0` for a semisimple `σ ∈ H` and an eigenspace
projection `e_{σ,α} = scalarOn σ (Pi.single α 1)`. -/
theorem IsWeaklyAdequate.exists_trace_scalarOn_mul_ne_zero [DecidableEq K]
    (hH : H.IsWeaklyAdequate)
    (hsplit : ∀ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) →
      (minpoly K ((h : GeneralLinearGroup K V) : End K V)).Splits)
    (W : (linHom (ofDistribMulAction K H V) (ofDistribMulAction K H V)).invtSubmodule)
    (hW : IsAtom W) :
    ∃ h : H, End.IsSemisimple ((h : GeneralLinearGroup K V) : End K V) ∧ ∃ α : K,
      ∃ w ∈ (W : Submodule K (End K V)),
        trace K V (End.scalarOn ((h : GeneralLinearGroup K V) : End K V) (Pi.single α 1) * w) ≠
          0 := by
  have hρ : ∀ h : H, End.IsSemisimple (ofDistribMulAction K H V h) →
      (minpoly K (ofDistribMulAction K H V h)).Splits := by
    simpa only [ofDistribMulAction_generalLinearGroup_apply] using hsplit
  simpa only [ofDistribMulAction_generalLinearGroup_apply] using
    ((ofDistribMulAction K H V).semisimpleTraceAnnihilator_eq_bot_iff_forall_isAtom hρ).mp
      (isWeaklyAdequate_iff_semisimpleTraceAnnihilator_eq_bot.mp hH) W hW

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

end Subgroup
