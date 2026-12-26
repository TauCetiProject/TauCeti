/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Projection
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# The Brauer projection at a normal `p`-subgroup

Let `R` be a commutative ring of characteristic `p`, `G` a finite group and `Q` a normal
`p`-subgroup of `G`. A nonzero idempotent of `R[G]` fixed by conjugation by `Q` has nonzero Brauer
projection at `Q`. Over a field, this is the step of Webb, Corollary 12.3.4, pp. 236–237, that
does not involve blocks.

* `Q` acts trivially on every simple `R[G]`-module (`IsPGroup.of_smul_eq_self_of_isSimpleModule`).
  So an element of `R[G]^Q` acts there as its Brauer projection
  (`TauCeti.smul_eq_mapDomainRingHom_brauerProjection_smul`), and as `0` when that vanishes
  (`TauCeti.smul_eq_zero_of_brauerProjection_eq_zero`).
* An idempotent `e` of `R[G]` acting as `0` on every simple module lies in every maximal left
  ideal, hence in the Jacobson radical, and so is `0` (`IsIdempotentElem.eq_zero_of_mem_jacobson`).
  Thus a nonzero `Q`-invariant idempotent `e` has `Br_Q(e) ≠ 0`
  (`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`).

## Main results

* `TauCeti.smul_eq_zero_of_brauerProjection_eq_zero`: an element of `R[G]^Q` with `Br_Q(z) = 0` acts
  as `0` on every simple `R[G]`-module.
* `TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`: it acts as `0` on every representation
  of `G` over `R` with exactly two subrepresentations, that is, over a field, on every irreducible
  representation.
* `TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`: a nonzero idempotent of `R[G]^Q` has
  nonzero Brauer projection at `Q`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Corollary 12.3.4, pp. 236–237.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {Q : Subgroup G} [Q.Normal]
  {R : Type*} [CommRing R] [CharP R p]

/-- **An element with vanishing Brauer projection at a normal `p`-subgroup acts as zero on every
simple module.** Let `Q` be a normal `p`-subgroup of a finite group `G` and `R` a commutative ring
of characteristic `p`. If `z ∈ R[G]` is fixed by conjugation by `Q` and `Br_Q(z) = 0`, then `z` acts
as `0` on every simple `R[G]`-module. -/
theorem smul_eq_zero_of_brauerProjection_eq_zero (hQ : IsPGroup p Q) {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra R G) M] [IsSimpleModule (MonoidAlgebra R G) M] {z : MonoidAlgebra R G}
    (hz : z ∈ conjInvariants R Q) (hBr : brauerProjection Q z = 0) (m : M) : z • m = 0 := by
  rw [smul_eq_mapDomainRingHom_brauerProjection_smul hQ hz
    (fun g hg => hQ.of_smul_eq_self_of_isSimpleModule M hg) m, hBr, map_zero, zero_smul]

/-- **An element with vanishing Brauer projection at a normal `p`-subgroup acts as zero on every
irreducible representation.** Let `Q` be a normal `p`-subgroup of a finite group `G` and `R` a
commutative ring of characteristic `p`. If `z ∈ R[G]` is fixed by conjugation by `Q` and
`Br_Q(z) = 0`, then `z` acts as `0` on every representation of `G` over `R` with exactly two
subrepresentations. Over a field, these are the irreducible representations. -/
theorem asAlgebraHom_eq_zero_of_brauerProjection_eq_zero (hQ : IsPGroup p Q) {V : Type*}
    [AddCommGroup V] [Module R V] {ρ : Representation R G V} [IsSimpleOrder (Subrepresentation ρ)]
    {z : MonoidAlgebra R G} (hz : z ∈ conjInvariants R Q) (hBr : brauerProjection Q z = 0) :
    ρ.asAlgebraHom z = 0 := by
  have : IsSimpleModule (MonoidAlgebra R G) ρ.asModule := (isSimpleModule_iff _ _).2 <|
    (OrderIso.isSimpleOrder_iff Subrepresentation.subrepresentationSubmoduleOrderIso).1 ‹_›
  refine LinearMap.ext fun v => ?_
  have h := congrArg ρ.asModuleEquiv
    (smul_eq_zero_of_brauerProjection_eq_zero hQ hz hBr (ρ.asModuleEquiv.symm v))
  rwa [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, map_zero] at h

/-- **A nonzero idempotent fixed by a normal `p`-subgroup has nonzero Brauer projection there.**
Let `Q` be a normal `p`-subgroup of a finite group `G` and `R` a commutative ring of characteristic
`p`. If `e ∈ R[G]^Q` is a nonzero idempotent, then `Br_Q(e) ≠ 0`. -/
theorem brauerProjection_ne_zero_of_isPGroup_of_normal (hQ : IsPGroup p Q)
    {e : MonoidAlgebra R G} (he : e ∈ conjInvariants R Q) (hidem : IsIdempotentElem e)
    (hne : e ≠ 0) : brauerProjection Q e ≠ 0 := by
  intro hBr
  -- `e` lies in every maximal left ideal `m`: it acts as `0` on the simple module `R[G] ⧸ m`.
  have hmem (m : Ideal (MonoidAlgebra R G)) (hm : m.IsMaximal) : e ∈ m := by
    have : IsSimpleModule (MonoidAlgebra R G) (MonoidAlgebra R G ⧸ m) :=
      isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hm)
    have h0 := smul_eq_zero_of_brauerProjection_eq_zero hQ he hBr
      (Submodule.Quotient.mk (p := m) 1)
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h0
  -- So `e` is an idempotent in the Jacobson radical, hence `0`.
  exact hne (hidem.eq_zero_of_mem_jacobson (by
    rw [Ring.jacobson_eq_sInf_isMaximal]; exact Submodule.mem_sInf.2 hmem))

end TauCeti
