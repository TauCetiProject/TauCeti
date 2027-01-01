/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.RepresentationTheory.Smooth.Admissible

import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
import TauCeti.NumberTheory.HeckeRing.Chevalley
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Smooth.Admissible.Uniform
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Topology.Algebra.Group.Units.TotallyDisconnected
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalCongruence
import TauCeti.Topology.Instances.Matrix

/-!
# Uniform admissibility for split semisimple groups

Let `D` be a Chevalley datum with split semisimple group scheme `𝒢`, `F` a nonarchimedean local
field and `k` an algebraically closed field in which the order of the residue field of `F` is
nonzero. For every open subgroup `K` of `𝒢(F)` there is a bound for the dimension of `V^K` that
holds for all irreducible admissible representations `V` of `𝒢(F)` over `k`. For `k = ℂ` this is a
case of Bernstein's uniform admissibility theorem.

As for `GL_n`, in `TauCeti.RepresentationTheory.Smooth.Admissible.GeneralLinear`, the bound comes
from the Hecke rings of the principal congruence subgroups of `𝒢`, by
`TauCeti.DynkinType.ChevalleyDatum.exists_finite_span_mul_adjoin_mul_span_eq_top`. These subgroups
are the traces on `𝒢(F)` of those of `GL_n(F)`, so the small ones are compact and open and have
invertible pro-order in `k`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_forall_rank_invariants_le`: uniform admissibility for
  `𝒢(F)`.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §1.4, Uniform Admissibility Theorem, and §2.2.
* I. N. Bernstein, *All reductive `p`-adic groups are tame*, Functional Anal. Appl. 8 (1974), no. 2,
  91–93.
-/

public section

open Matrix Representation Topology ValuativeRel

universe v w

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {k : Type*} {F : Type v}
  [Field k] [IsAlgClosed k] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Uniform admissibility for split semisimple groups.** Let `𝒢` be the group scheme of a
Chevalley datum, `F` a nonarchimedean local field, `k` an algebraically closed field in which the
order of the residue field of `F` is nonzero, and `K` an open subgroup of `𝒢(F)`. Then there is a
natural number that bounds the dimension of `V^K` for all irreducible admissible representations `V`
of `𝒢(F)` over `k`. -/
theorem exists_forall_rank_invariants_le (hq : (Nat.card 𝓀[F] : k) ≠ 0)
    {K : Subgroup (D.points F)} (hK : IsOpen (K : Set (D.points F))) :
    ∃ C : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V] (ρ : Representation k (D.points F) V)
      [IsAdmissible ρ] [ρ.IsIrreducible], Module.rank k (invariants (ρ.comp K.subtype)) ≤ C := by
  -- Choose a principal congruence subgroup of `GL_n(F)` of invertible pro-order whose trace lies
  -- in `K`.
  obtain ⟨W, hW, hWK⟩ := mem_nhds_subtype _ _ _ |>.1 (hK.mem_nhds K.one_mem)
  obtain ⟨r, hr, hrW, hrk⟩ := GeneralLinear.exists_map_ker_map_quotientMk_subset_hasUnitProOrder
    (isUnit_iff_ne_zero.2 hq) hW
  have hJ : 𝓂[F] ^ r ≠ ⊥ := pow_ne_zero r (IsDiscreteValuationRing.not_a_field 𝒪[F])
  have hJ' : 𝓂[F] ^ r ≠ ⊤ :=
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.pow_le_self hr)
  have hclosed : IsClosed (D.points F : Set (GL (Fin D.dim) F)) := by
    rw [D.points_def]
    exact GeneralLinear.isClosed_hopfIdealPointsSubgroup _ _
  have hro := isOpen_map_ker_map_quotientMk (I := Fin D.dim) (F := F) r
  have hrc := isCompact_map_ker_map_quotientMk (I := Fin D.dim) (F := F) r
  have hΓ := D.map_congruenceSubgroup_eq_comap (IsFractionRing.injective 𝒪[F] F) (𝓂[F] ^ r)
  refine Representation.exists_forall_rank_invariants_le ⟨_, ?_, ?_, ?_, ?_, inferInstance,
    D.exists_finite_span_mul_adjoin_mul_span_eq_top F k hJ hJ'⟩
  · rw [hΓ]
    exact fun g hg ↦ hWK (hrW hg)
  · rw [hΓ]
    exact hro.preimage continuous_subtypeVal
  · rw [hΓ]
    exact hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hrc
  · rw [hΓ]
    exact hrk.comap_subtype (U₀ := ⟨_, hro⟩) hrc _

end TauCeti.DynkinType.ChevalleyDatum
