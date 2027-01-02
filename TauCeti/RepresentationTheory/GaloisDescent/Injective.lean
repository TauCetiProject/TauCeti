/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.Algebra.TensorProduct.Galois

/-!
# Injectivity in semilinear Galois descent

Let a group `G` act on a field `L` with fixed field `k` (`Algebra.IsInvariant k L G`), for instance
the Galois group of a finite or infinite Galois extension, or the group of all automorphisms of an
algebraically closed field `L` over a perfect subfield `k`. An injective `k`-linear map into the
invariant vectors of a semilinear representation of `G` stays injective after extending scalars
to `L`: the kernel of the extended map is a `G`-stable subspace of a scalar extension, hence is
itself extended from `k`. So a semilinear representation is the scalar extension of its invariants
as soon as the invariant vectors span it. The result applies to infinite-dimensional vector spaces
and does not require `G` to be finite or `L / k` to be algebraic.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent).
-/

public section

open scoped TensorProduct

namespace TauCeti.GaloisDescent

variable {k G L V W : Type*} [Field k] [Group G] [Field L] [Algebra k L]
variable [MulSemiringAction G L] [Algebra.IsInvariant k L G]
variable [AddCommGroup V] [Module k V] [Module L V] [IsScalarTower k L V]
variable [AddCommGroup W] [Module k W]

/-- An injective map into invariant vectors of a semilinear representation of a group `G` acting on
`L` with fixed field `k` remains injective after scalar extension. Semilinearity is only required on
scalar multiples of the image of the map. No dimension restriction is imposed on either
module, `G` may be infinite, and `L/k` may be transcendental. -/
theorem liftBaseChange_injective_of_invariant
    {ρ : Representation k G V}
    {f : W →ₗ[k] V} (hf : Function.Injective f)
    (hsemi : ∀ (g : G) (a : L) (w : W), ρ g (a • f w) = (g • a) • f w) :
    Function.Injective (f.liftBaseChange L) := by
  cases subsingleton_or_nontrivial W
  · exact Function.injective_of_subsingleton _
  -- Since `ρ` is `k`-linear, semilinearity on one nonzero vector shows that `G` fixes `k`.
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hfix (g : G) (c : k) : g • algebraMap k L c = algebraMap k L c := by
    have h := hsemi g (algebraMap k L c) w₀
    have h1 : ρ g (f w₀) = f w₀ := by simpa using hsemi g 1 w₀
    rw [algebraMap_smul, map_smul, h1, ← algebraMap_smul L c (f w₀)] at h
    exact (smul_left_injective L ((map_ne_zero_iff f hf).2 hw₀) h).symm
  have : SMulCommClass G k L := ⟨fun g c a ↦ by
    rw [Algebra.smul_def, smul_mul', hfix, ← Algebra.smul_def]⟩
  have : SMulCommClass k G L := .symm _ _ _
  have hequiv (g : G) (x : L ⊗[k] W) :
      f.liftBaseChange L (g • x) = ρ g (f.liftBaseChange L x) := by
    induction x with
    | tmul a w => simp [TensorProduct.smul_tmul', hsemi]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, map_add]
  -- The kernel is stable under `G`, so it is extended from the subspace `ker f = 0` of `W`.
  rw [← LinearMap.ker_eq_bot, ← Submodule.baseChange_comap_eq_of_forall_smul_mem G
    (LinearMap.ker (f.liftBaseChange L)) fun g x hx ↦ by
      rw [LinearMap.mem_ker, hequiv, LinearMap.mem_ker.1 hx, map_zero]]
  convert Submodule.baseChange_bot L
  ext w
  simp [← hf.eq_iff]

/-- For a semilinear representation of a group `G` acting on `L` with fixed field `k`, the canonical
scalar-extension map from the invariant vectors is bijective when the invariant vectors span. -/
theorem liftBaseChange_invariants_bijective_of_span_eq_top {ρ : Representation k G V}
    (hsemi : ∀ (g : G) (a : L) (v : V), ρ g (a • v) = (g • a) • ρ g v)
    (hspan : Submodule.span L (ρ.invariants : Set V) = ⊤) :
    Function.Bijective (ρ.invariants.subtype.liftBaseChange L) := by
  refine ⟨liftBaseChange_injective_of_invariant (ρ := ρ) Subtype.val_injective fun g a v ↦ ?_, ?_⟩
  · rw [Submodule.subtype_apply, hsemi, (ρ.mem_invariants v.val).mp v.property g]
  · rwa [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, Submodule.range_subtype]

end TauCeti.GaloisDescent
