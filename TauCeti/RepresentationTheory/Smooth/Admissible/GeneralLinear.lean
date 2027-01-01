/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.Smooth.Admissible

import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.PrincipalCongruence
import TauCeti.RepresentationTheory.Smooth.Admissible.Uniform
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence

/-!
# Uniform admissibility for `GL_n`

Let `F` be a nonarchimedean local field and `k` an algebraically closed field in which the order of
the residue field of `F` is nonzero. For every open subgroup `K` of `GL_n(F)` there is a bound for
the dimension of `V^K` that holds for all irreducible admissible representations `V` of `GL_n(F)`
over `k`. For `k = ℂ` this is a case of Bernstein's uniform admissibility theorem.

The small principal congruence subgroups have invertible pro-order in `k`, and their Hecke rings are
finite sums `∑ uᵢ C vⱼ` with `C` commutative and finitely generated, by
`HeckeRing.GLn.exists_finite_span_mul_adjoin_mul_span_eq_top`. So the bound is a case of
`Representation.exists_forall_rank_invariants_le`.

## Main results

* `Representation.exists_forall_rank_invariants_le_of_generalLinearGroup`: uniform admissibility for
  `GL_n(F)`.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §1.4, Uniform Admissibility Theorem, and §2.2.
* I. N. Bernstein, *All reductive `p`-adic groups are tame*, Functional Anal. Appl. 8 (1974), no. 2,
  91–93.
-/

public section

open Matrix TauCeti Topology ValuativeRel

universe w

namespace Representation

variable {k F n : Type*} [Field k] [IsAlgClosed k] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Fintype n] [DecidableEq n]

/-- **Uniform admissibility for `GL_n(F)`.** Let `F` be a nonarchimedean local field, `k` an
algebraically closed field in which the order of the residue field of `F` is nonzero, and `K` an
open subgroup of `GL_n(F)`. Then there is a natural number that bounds the dimension of `V^K` for
all irreducible admissible representations `V` of `GL_n(F)` over `k`. -/
theorem exists_forall_rank_invariants_le_of_generalLinearGroup (hq : (Nat.card 𝓀[F] : k) ≠ 0)
    {K : Subgroup (GL n F)} (hK : IsOpen (K : Set (GL n F))) :
    ∃ C : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V] (ρ : Representation k (GL n F) V)
      [IsAdmissible ρ] [ρ.IsIrreducible], Module.rank k (invariants (ρ.comp K.subtype)) ≤ C := by
  obtain ⟨r, hr, hrK, hrk⟩ := GeneralLinear.exists_map_ker_map_quotientMk_subset_hasUnitProOrder
    (GeneralLinear.hasCofinalUnitProOrder F _ (isUnit_iff_ne_zero.2 hq)) (hK.mem_nhds K.one_mem)
  have hJ : 𝓂[F] ^ r ≠ ⊥ := pow_ne_zero r (IsDiscreteValuationRing.not_a_field 𝒪[F])
  have hJ' : 𝓂[F] ^ r ≠ ⊤ :=
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self hr)
  exact exists_forall_rank_invariants_le ⟨_, hrK, isOpen_map_ker_map_quotientMk r,
    isCompact_map_ker_map_quotientMk r, hrk, inferInstance,
    HeckeRing.GLn.exists_finite_span_mul_adjoin_mul_span_eq_top F n k hJ hJ'⟩

end Representation
