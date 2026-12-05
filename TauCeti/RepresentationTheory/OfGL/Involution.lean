/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.LinearAlgebra.Eigenspace.Involution
public import TauCeti.RepresentationTheory.OfGL

/-!
# Adjoint invariants of an involution

Let `ρ : G →* GL_n(K)` be a representation over a field in which `2` is invertible and let `c ∈ G`
act by an involution, `ρ(c)² = 1`, with `±1`-eigenspaces of dimensions `a` and `b`. The invariants
of the cyclic group `⟨c⟩` in the adjoint representation `ad ρ` on `n × n` matrices are the
matrices commuting with `ρ(c)`, so

* `h⁰(⟨c⟩, ad ρ) = a ^ 2 + b ^ 2`, and
* `h⁰(⟨c⟩, ad⁰ ρ) = a ^ 2 + b ^ 2 - 1`, where `ad⁰ ρ` is the subspace of trace-zero matrices.

When `ρ` is a Galois representation of a number field and `c` is a complex conjugation, these are
the local terms `h⁰(G_v, ad ρ)` and `h⁰(G_v, ad⁰ ρ)` at the real place `v`, which enter the
Greenberg–Wiles formula and the numerical coincidence of Taylor–Wiles patching. No hypothesis
on the characteristic beyond `2 ≠ 0` is needed: in particular the trace-zero count does not divide
by `n`.

## Main results

* `TauCeti.involutive_ofGL`: `c` acts on `n → K` by an involution when `ρ(c) ^ 2 = 1`.
* `TauCeti.mem_invariants_adRepresentation_zpowers_iff`: a matrix is invariant under `⟨c⟩` in
  `ad ρ` exactly when it commutes with `ρ(c)`.
* `TauCeti.finrank_invariants_adRepresentation_zpowers`: `h⁰(⟨c⟩, ad ρ) = a ^ 2 + b ^ 2`.
* `TauCeti.finrank_invariants_adRepresentation_zpowers_inf_ker_trace`:
  `h⁰(⟨c⟩, ad⁰ ρ) = a ^ 2 + b ^ 2 - 1`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §8.4.
-/

public section

open Matrix Module Representation

namespace TauCeti

variable {K G n : Type*} [Group G] [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing K]

/-- A matrix is fixed by the cyclic group `⟨c⟩` in the adjoint representation exactly when it
commutes with `ρ(c)`. -/
theorem mem_invariants_adRepresentation_zpowers_iff (ρ : G →* GL n K) (c : G)
    (X : Matrix n n K) :
    X ∈ invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype) ↔
      Commute (ρ c : Matrix n n K) X := by
  rw [mem_invariants]
  constructor
  · intro h
    have hc := h ⟨c, Subgroup.mem_zpowers c⟩
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, adRepresentation_apply] at hc
    rw [Commute, SemiconjBy]
    nth_rw 2 [← hc]
    rw [Matrix.mul_assoc _ _ (ρ c : Matrix n n K), Units.inv_mul, Matrix.mul_one]
  · rintro h ⟨g, k, rfl⟩
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, adRepresentation_apply, map_zpow,
      ((Commute.units_zpow_right h.symm k).symm).eq, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]

/-- `c` acts on `n → K` by an involution when `ρ(c)` squares to `1`. -/
theorem involutive_ofGL {ρ : G →* GL n K} {c : G} (hc : ρ c * ρ c = 1) :
    Function.Involutive (ofGL ρ c) := fun y ↦ by
  rw [ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec, ← Units.val_mul, hc, Units.val_one, Matrix.one_mulVec]

end CommRing

variable [Field K]

/-- The `⟨c⟩`-invariants of `ad ρ` correspond, under `Matrix.toLinAlgEquiv'`, to the centralizer of
the endomorphism `ofGL ρ c` by which `c` acts on `n → K`. -/
private theorem invariants_adRepresentation_zpowers_eq_comap (ρ : G →* GL n K) (c : G) :
    invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype) =
      (Subalgebra.toSubmodule (Subalgebra.centralizer K {ofGL ρ c})).comap
        (toLinAlgEquiv' (R := K) (n := n)).toLinearMap := by
  have hc : toLinAlgEquiv' (ρ c : Matrix n n K) = ofGL ρ c := by
    refine LinearMap.ext fun v ↦ ?_
    rw [toLinAlgEquiv'_apply, ofGL_apply, toLin'_apply', mulVecLin_apply]
  ext X
  rw [mem_invariants_adRepresentation_zpowers_iff, Submodule.mem_comap,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, AlgEquiv.toLinearMap_apply,
    ← commute_map_iff (toLinAlgEquiv' (R := K) (n := n)).injective, hc]
  simp only [Set.mem_singleton_iff, forall_eq, commute_iff_eq]

/-- The trace of a matrix is the trace of the endomorphism of `n → K` it defines. -/
private theorem ker_traceLinearMap_eq_comap :
    LinearMap.ker (traceLinearMap n K K) =
      (LinearMap.ker (LinearMap.trace K (n → K))).comap
        (toLinAlgEquiv' (R := K) (n := n)).toLinearMap := by
  ext X
  have hX : toLinAlgEquiv' X = X.mulVecLin := by
    refine LinearMap.ext fun v ↦ ?_
    rw [toLinAlgEquiv'_apply, mulVecLin_apply]
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, traceLinearMap_apply,
    AlgEquiv.toLinearMap_apply, hX, Matrix.trace_mulVecLin_eq]

variable [Invertible (2 : K)]

/-- **`h⁰(⟨c⟩, ad ρ)` for an involution.** If `c` acts on `n → K` by an involution whose
`±1`-eigenspaces have dimensions `a` and `b`, the `⟨c⟩`-invariants of the adjoint representation
form a space of dimension `a ^ 2 + b ^ 2`. -/
theorem finrank_invariants_adRepresentation_zpowers (ρ : G →* GL n K) {c : G}
    (hc : ρ c * ρ c = 1) :
    finrank K ↥(invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype)) =
      finrank K (Module.End.eigenspace (ofGL ρ c) 1) ^ 2 +
        finrank K (Module.End.eigenspace (ofGL ρ c) (-1)) ^ 2 := by
  have hg := involutive_ofGL hc
  rw [invariants_adRepresentation_zpowers_eq_comap, Submodule.comap_equiv_eq_map_symm,
    LinearEquiv.finrank_map_eq, Subalgebra.finrank_toSubmodule,
    Module.End.finrank_centralizer_of_involutive hg]

/-- **`h⁰(⟨c⟩, ad⁰ ρ)` for an involution.** If `c` acts on `n → K` by an involution whose
`±1`-eigenspaces have dimensions `a` and `b`, the trace-zero `⟨c⟩`-invariants of the adjoint
representation form a space of dimension `a ^ 2 + b ^ 2 - 1`. At a real place of a number field,
with `c` a complex conjugation, this is the archimedean term `h⁰(G_v, ad⁰ ρ)`. -/
theorem finrank_invariants_adRepresentation_zpowers_inf_ker_trace (ρ : G →* GL n K) {c : G}
    (hc : ρ c * ρ c = 1) :
    finrank K ↥(invariants ((adRepresentation ρ).comp (Subgroup.zpowers c).subtype) ⊓
        LinearMap.ker (traceLinearMap n K K)) =
      finrank K (Module.End.eigenspace (ofGL ρ c) 1) ^ 2 +
        finrank K (Module.End.eigenspace (ofGL ρ c) (-1)) ^ 2 - 1 := by
  have hg := involutive_ofGL hc
  rw [invariants_adRepresentation_zpowers_eq_comap, ker_traceLinearMap_eq_comap,
    ← Submodule.comap_inf, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    ← Module.End.finrank_centralizer_inf_ker_trace_of_involutive hg]

end TauCeti
