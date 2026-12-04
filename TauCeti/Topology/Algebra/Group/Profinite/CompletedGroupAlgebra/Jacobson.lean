/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The Jacobson radical of a completed group algebra

Let `Γ` be a topological group whose quotients by open normal subgroups are finite, for instance a
profinite group, and let `U` be an open normal subgroup of `Γ` that is pro-`p`. Let `R` be a
commutative ring with a surjection `φ : R → k` onto a field of characteristic `p` whose kernel lies
in the Jacobson radical of `R`: for instance the ring of integers `O` of a finite extension of
`ℚ_p` with its residue map, or `k` itself with the identity. Reduction of coefficients followed by
the projection to the finite level `Γ ⧸ U` is a surjective ring homomorphism
`q : R[[Γ]] → k[Γ ⧸ U]`, and its kernel lies in the Jacobson radical of `R[[Γ]]`. Consequently the
Jacobson radical of `R[[Γ]]` is the preimage under `q` of the Jacobson radical of the
finite-dimensional algebra `k[Γ ⧸ U]`, and `R[[Γ]]` is semilocal, with the same radical quotient
as `k[Γ ⧸ U]` (`RingHom.quotientJacobsonEquivOfSurjective`).

A compact `p`-adic analytic group has an open normal pro-`p` subgroup
(`TauCeti.IsCompactPAdicAnalytic.exists_isProP`), so this describes the Jacobson radicals of the
Iwasawa algebras `O[[G]]` and `k[[G]]` of such a group and shows that they are semilocal. No
analyticity, finite generation or countability is needed for the radical formula itself.

The proof reduces to the finite levels: an element is a unit when all its projections to the
group algebras `R[Γ ⧸ V]` are (`TauCeti.completedGroupAlgebra.isUnit_iff_forall_isUnit_proj`), and
for `V ≤ U` the kernel of `R[Γ ⧸ V] → k[Γ ⧸ U]` is radical, since the kernel of `Γ ⧸ V → Γ ⧸ U` is
a finite `p`-group (`TauCeti.MonoidAlgebra.ker_mapDomainRingHom_comp_mapRingHom_le_jacobson`).

## Main results

* `TauCeti.completedGroupAlgebra.mapRingHom_comp_proj_surjective`: the reduction
  `q : R[[Γ]] → k[Γ ⧸ U]` is surjective, and so is `R[[Γ]] → S[Γ ⧸ U]` for any surjection of
  coefficient rings `R → S`.
* `TauCeti.completedGroupAlgebra.ker_mapRingHom_comp_proj_le_jacobson`: the kernel of
  `q : R[[Γ]] → k[Γ ⧸ U]` lies in the Jacobson radical of `R[[Γ]]`.
* `TauCeti.completedGroupAlgebra.jacobson_eq_comap_mapRingHom_comp_proj`: the Jacobson radical of
  `R[[Γ]]` is the preimage under `q` of the Jacobson radical of `k[Γ ⧸ U]`.
* `TauCeti.completedGroupAlgebra.jacobson_eq_comap_proj`: over the field `k` itself, the Jacobson
  radical of `k[[Γ]]` is the preimage of that of `k[Γ ⧸ U]` under the projection.
* `TauCeti.completedGroupAlgebra.isSemilocalRing`: `R[[Γ]]` is semilocal when `Γ` has an open
  normal pro-`p` subgroup.

## References

* M. Lazard, *Groupes analytiques p-adiques*, Publ. Math. IHÉS 26 (1965), Chapitre II, (2.2.2).
* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The GL₂ main conjecture for elliptic
  curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2.
-/

public section

namespace TauCeti.completedGroupAlgebra

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- **The reduction to a finite level is surjective.** For a surjection `φ : R →+* S` of
coefficient rings, reducing the coefficients of `R[[Γ]]` along `φ` and projecting to the level of
an open normal subgroup `U` gives a surjective ring homomorphism `R[[Γ]] → S[Γ ⧸ U]`. -/
theorem mapRingHom_comp_proj_surjective {S : Type*} [Semiring S] {φ : R →+* S}
    (hφ : Function.Surjective φ) (U : OpenNormalSubgroup Γ) :
    Function.Surjective
      ((MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) φ).comp (proj R Γ U).toRingHom) := by
  simpa [MonoidAlgebra.coe_mapRingHom] using
    (MonoidAlgebra.map_surjective φ.toAddMonoidHom hφ).comp (proj_surjective R Γ U)

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {φ : R →+* k}
  [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]

/-- **The kernel of reduction to a finite pro-`p` level is radical.** Let `φ : R →+* k` be a
surjection onto a field of characteristic `p` whose kernel lies in the Jacobson radical of `R`, and
let `U` be an open normal subgroup of `Γ` that is pro-`p`. Then the kernel of the reduction
`R[[Γ]] → k[Γ ⧸ U]`, reducing the coefficients along `φ` and projecting to the level `U`, lies in
the Jacobson radical of `R[[Γ]]`. -/
theorem ker_mapRingHom_comp_proj_le_jacobson (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) {U : OpenNormalSubgroup Γ}
    (hU : IsProP p U.toSubgroup) :
    RingHom.ker ((MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) φ).comp (proj R Γ U).toRingHom) ≤
      Ring.jacobson (completedGroupAlgebra R Γ) := by
  intro x hx
  rw [Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro y
  rw [isUnit_iff_forall_isUnit_proj]
  intro V
  -- It suffices to work at the level `V ⊓ U`, below both `V` and `U`.
  rw [← mapDomain_mapOfLE_proj (inf_le_left : V ⊓ U ≤ V), ← MonoidAlgebra.mapDomainRingHom_apply]
  refine IsUnit.map _ ?_
  -- There the kernel of `Γ ⧸ (V ⊓ U) → Γ ⧸ U` is the image of `U`, a finite `p`-group, so the
  -- kernel of `R[Γ ⧸ (V ⊓ U)] → k[Γ ⧸ U]` is radical and contains the projection of `x * y`.
  have hWU : V ⊓ U ≤ U := inf_le_right
  have hp : IsPGroup p (QuotientGroup.mapOfLE hWU).ker := by
    rw [QuotientGroup.ker_mapOfLE]
    exact hU.isPGroup_map_mk' (V ⊓ U)
  have hmem : proj R Γ (V ⊓ U) (x * y) ∈ RingHom.ker
      ((MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mapOfLE hWU)).comp
        (MonoidAlgebra.mapRingHom _ φ)) := by
    have hx' : MonoidAlgebra.mapRingHom _ φ (proj R Γ U x) = 0 := by simpa using hx
    rw [← MonoidAlgebra.mapRingHom_comp_mapDomainRingHom, RingHom.mem_ker, RingHom.comp_apply,
      MonoidAlgebra.mapDomainRingHom_apply, mapDomain_mapOfLE_proj, map_mul, map_mul, hx', zero_mul]
  have hJ := MonoidAlgebra.ker_mapDomainRingHom_comp_mapRingHom_le_jacobson hφ hφJ _ hp hmem
  simpa using Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hJ 1

/-- **The Jacobson radical of a completed group algebra.** Let `φ : R →+* k` be a surjection onto a
field of characteristic `p` whose kernel lies in the Jacobson radical of `R`, and let `U` be an
open normal subgroup of `Γ` that is pro-`p`. Then the Jacobson radical of `R[[Γ]]` is the preimage
of the Jacobson radical of the finite-dimensional algebra `k[Γ ⧸ U]` under the reduction
`R[[Γ]] → k[Γ ⧸ U]`. -/
theorem jacobson_eq_comap_mapRingHom_comp_proj (hφ : Function.Surjective φ)
    (hφJ : RingHom.ker φ ≤ Ring.jacobson R) {U : OpenNormalSubgroup Γ}
    (hU : IsProP p U.toSubgroup) :
    Ring.jacobson (completedGroupAlgebra R Γ) =
      (Ring.jacobson (MonoidAlgebra k (Γ ⧸ U.toSubgroup))).comap
        ((MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) φ).comp (proj R Γ U).toRingHom) :=
  (Ring.comap_jacobson_of_ker_le (mapRingHom_comp_proj_surjective hφ U)
    (ker_mapRingHom_comp_proj_le_jacobson hφ hφJ hU)).symm

/-- **The Jacobson radical of a completed group algebra over a field.** Over a field `k` of
characteristic `p`, if `U` is an open normal subgroup of `Γ` that is pro-`p`, the Jacobson radical
of `k[[Γ]]` is the preimage of the Jacobson radical of `k[Γ ⧸ U]` under the projection. -/
theorem jacobson_eq_comap_proj {U : OpenNormalSubgroup Γ} (hU : IsProP p U.toSubgroup) :
    Ring.jacobson (completedGroupAlgebra k Γ) =
      (Ring.jacobson (MonoidAlgebra k (Γ ⧸ U.toSubgroup))).comap (proj k Γ U).toRingHom := by
  have hker : RingHom.ker (RingHom.id k) ≤ Ring.jacobson k := fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.id_apply] at hx
    exact hx ▸ zero_mem _
  simpa using jacobson_eq_comap_mapRingHom_comp_proj Function.surjective_id hker hU

/-- **Completed group algebras are semilocal.** Let `φ : R →+* k` be a surjection onto a field of
characteristic `p` whose kernel lies in the Jacobson radical of `R`. If `Γ` has an open normal
pro-`p` subgroup `U`, as every compact `p`-adic analytic group does, then `R[[Γ]]` is semilocal:
its radical quotient is that of the finite-dimensional algebra `k[Γ ⧸ U]`. -/
theorem isSemilocalRing (hφ : Function.Surjective φ) (hφJ : RingHom.ker φ ≤ Ring.jacobson R)
    (hΓ : ∃ U : OpenNormalSubgroup Γ, IsProP p U.toSubgroup) :
    IsSemilocalRing (completedGroupAlgebra R Γ) := by
  obtain ⟨U, hU⟩ := hΓ
  have : IsArtinianRing (MonoidAlgebra k (Γ ⧸ U.toSubgroup)) := IsArtinianRing.of_finite k _
  exact IsSemilocalRing.of_surjective_of_ker_le_jacobson _
    (mapRingHom_comp_proj_surjective hφ U) (ker_mapRingHom_comp_proj_le_jacobson hφ hφJ hU)

end TauCeti.completedGroupAlgebra
