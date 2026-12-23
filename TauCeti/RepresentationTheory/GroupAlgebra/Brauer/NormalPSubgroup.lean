/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Projection
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# The Brauer projection at a normal `p`-subgroup

Let `R` be a commutative ring of characteristic `p`, `G` a finite group and `Q` a normal
`p`-subgroup of `G`. A nonzero idempotent of `R[G]` fixed by conjugation by `Q` has nonzero Brauer
projection at `Q`. Over a field `k`, this is the step of Webb, Corollary 12.3.4, pp. 236–237, that
does not involve blocks.

* `Q` acts trivially on every irreducible representation `ρ` of `G`
  (`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`). So for `z ∈ k[G]` fixed by
  conjugation by `Q`, `ρ(z) = ∑_g z_g ρ(g)` is a sum of a function constant on the orbits of `Q`
  acting on `G` by conjugation; the orbits have `p`-power size, and the sum is the sum over the
  fixed points `C_G(Q)`. If `Br_Q(z) = 0`, the coefficients of `z` vanish there and `ρ(z) = 0`
  (`TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`).
* `Q` also acts trivially on every simple `R[G]`-module
  (`IsPGroup.of_smul_eq_self_of_isSimpleModule`), so an element of `R[G]^Q` acts there as its Brauer
  projection (`TauCeti.smul_eq_mapDomainRingHom_brauerProjection_smul`), and as `0` when that
  vanishes (`TauCeti.smul_eq_zero_of_brauerProjection_eq_zero`).
* An idempotent `e` of `R[G]` acting as `0` on every simple module lies in every maximal left
  ideal, hence in the Jacobson radical, and so is `0` (`IsIdempotentElem.eq_zero_of_mem_jacobson`).
  Thus a nonzero `Q`-invariant idempotent `e` has `Br_Q(e) ≠ 0`
  (`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`).

## Main results

* `TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`: an element of `k[G]^Q` with
  `Br_Q(z) = 0` acts as `0` on every irreducible representation.
* `TauCeti.smul_eq_zero_of_brauerProjection_eq_zero`: over a commutative ring `R`, it acts as `0` on
  every simple `R[G]`-module.
* `TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`: a nonzero idempotent of `R[G]^Q` has
  nonzero Brauer projection at `Q`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Corollary 12.3.4, pp. 236–237.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {Q : Subgroup G} [Q.Normal]

/-- **An element with vanishing Brauer projection at a normal `p`-subgroup acts as zero on every
irreducible representation.** Let `Q` be a normal `p`-subgroup of a finite group `G` and `k` a
field of characteristic `p`. If `z ∈ k[G]` is fixed by conjugation by `Q` and `Br_Q(z) = 0`, then
`z` acts as `0` on every irreducible representation of `G`. -/
theorem asAlgebraHom_eq_zero_of_brauerProjection_eq_zero {k : Type*} [Field k] [CharP k p]
    (hQ : IsPGroup p Q) {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : Representation.IsIrreducible ρ)
    {z : MonoidAlgebra k G} (hz : z ∈ conjInvariants k Q) (hBr : brauerProjection Q z = 0) :
    ρ.asAlgebraHom z = 0 := by
  classical
  have := Fintype.ofFinite G
  have htriv := hρ.comp_eq_trivial_of_isPGroup p Q hQ
  have hq (g : G) (hg : g ∈ Q) : ρ g = 1 := by
    ext v
    simpa [Representation.trivial_apply] using congrArg (fun σ => σ ⟨g, hg⟩ v) htriv
  rw [ρ.asAlgebraHom_eq_sum z,
    IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hQ (fun x => ?_) _ fun q hqQ a => ?_]
  · refine Finset.sum_eq_zero fun g hg => ?_
    rw [(brauerProjection_eq_zero_iff.1 hBr) g (Finset.mem_filter.1 hg).2, zero_smul]
  · rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  · simp [(mem_conjInvariants_iff_coeff.1 hz) q hqQ a, hq q hqQ, hq q⁻¹ (Q.inv_mem hqQ)]

variable {R : Type*} [CommRing R] [CharP R p]

/-- **An element with vanishing Brauer projection at a normal `p`-subgroup acts as zero on every
simple module.** Let `Q` be a normal `p`-subgroup of a finite group `G` and `R` a commutative ring
of characteristic `p`. If `z ∈ R[G]` is fixed by conjugation by `Q` and `Br_Q(z) = 0`, then `z` acts
as `0` on every simple `R[G]`-module. -/
theorem smul_eq_zero_of_brauerProjection_eq_zero (hQ : IsPGroup p Q) {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra R G) M] [IsSimpleModule (MonoidAlgebra R G) M] {z : MonoidAlgebra R G}
    (hz : z ∈ conjInvariants R Q) (hBr : brauerProjection Q z = 0) (m : M) : z • m = 0 := by
  rw [smul_eq_mapDomainRingHom_brauerProjection_smul hQ hz
    (fun g hg => hQ.of_smul_eq_self_of_isSimpleModule M hg) m, hBr, map_zero, zero_smul]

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
