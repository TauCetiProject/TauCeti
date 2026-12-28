/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.QuotientGroup.Map
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.Group.Equiv.Pi
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup.Pi
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Homomorphism
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Functoriality
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Pronilpotent groups are products of their maximal pro-p quotients

A topological group is **pronilpotent** when each of its quotients by an open normal subgroup is
nilpotent. For a profinite group this says that it is an inverse limit of finite nilpotent groups.
Every nilpotent group is pronilpotent, and so is every compact pro-`p` group and every product of
pronilpotent groups.

A finite nilpotent group is the product of its Sylow subgroups. For a profinite group `G` the
corresponding statement concerns the maximal pro-`p` quotients `G(p)`: the quotient maps
`G → G(p)` combine to a continuous homomorphism `G → ∏ p, G(p)` over all primes `p`. It is
surjective for every profinite group `G`, and it is injective, hence an isomorphism of topological
groups, exactly when `G` is pronilpotent. Consequently two pronilpotent profinite groups are
isomorphic as soon as their maximal pro-`p` quotients are, for every prime `p`.

Nilpotent finite groups are not closed under extensions, so they do not form a
`TauCeti.FiniteGroupClass`, and pronilpotence is not an instance of `TauCeti.IsProC`.

## Main definitions

* `TauCeti.IsPronilpotent`: every quotient by an open normal subgroup is nilpotent.
* `TauCeti.IsPronilpotent.continuousMulEquivPiMaximalProPQuotient`: the isomorphism of topological
  groups `G ≃ₜ* ∏ p, G(p)` for a pronilpotent profinite group `G`.

## Main results

* `TauCeti.IsPronilpotent.of_surjective`, `TauCeti.IsPronilpotent.prod`,
  `TauCeti.IsPronilpotent.pi`: pronilpotence passes to continuous surjective images and to products.
* `TauCeti.IsPronilpotent.subgroup`: every subgroup of a pronilpotent profinite group is
  pronilpotent.
* `TauCeti.IsProP.isPronilpotent`: a compact pro-`p` group is pronilpotent.
* `TauCeti.surjective_pi_maximalProPQuotient_mk`: a profinite group surjects onto the product of
  its maximal pro-`p` quotients.
* `TauCeti.isPronilpotent_iff_iInf_proPKernel_eq_bot`: a profinite group is pronilpotent exactly
  when its pro-`p` kernels, for all primes `p`, intersect trivially.
* `TauCeti.isPronilpotent_iff_nonempty_continuousMulEquiv_pi_maximalProPQuotient`: a profinite
  group is pronilpotent exactly when it is isomorphic to the product of its maximal pro-`p`
  quotients.
* `TauCeti.nonempty_continuousMulEquiv_pi_maximalProPQuotient`: the case of a profinite group whose
  commutators are central.
* `TauCeti.IsPronilpotent.nonempty_continuousMulEquiv_iff`: pronilpotent profinite groups are
  isomorphic exactly when their maximal pro-`p` quotients are, for every prime `p`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.3.
* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*,
  Math. Z. 306 (2024), article 31, for the case of nilpotency class at most two.
-/

public section

namespace TauCeti

universe u v

/-! ### Pronilpotent groups -/

/-- A topological group is **pronilpotent** when each of its quotients by an open normal subgroup
is nilpotent. -/
def IsPronilpotent (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenNormalSubgroup G, Group.IsNilpotent (G ⧸ U.toSubgroup)

section Basic

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H]

/-- The defining property of a pronilpotent group. -/
theorem isPronilpotent_iff :
    IsPronilpotent G ↔ ∀ U : OpenNormalSubgroup G, Group.IsNilpotent (G ⧸ U.toSubgroup) :=
  Iff.rfl

/-- A nilpotent group, with any topology, is pronilpotent. -/
theorem _root_.Group.IsNilpotent.isPronilpotent (hG : Group.IsNilpotent G) : IsPronilpotent G :=
  fun U ↦ Group.nilpotent_quotient_of_nilpotent U.toSubgroup (_h := hG)

/-- For the discrete topology, pronilpotent groups are the nilpotent groups. -/
@[simp]
theorem isPronilpotent_iff_isNilpotent [DiscreteTopology G] :
    IsPronilpotent G ↔ Group.IsNilpotent G := by
  refine ⟨fun hG ↦ ?_, Group.IsNilpotent.isPronilpotent⟩
  exact (Group.isNilpotent_congr
    ((QuotientGroup.quotientMulEquivOfEq OpenNormalSubgroup.toSubgroup_bot).trans
      QuotientGroup.quotientBot)).mp (hG ⊥)

/-- A compact pro-`p` group is pronilpotent, since finite `p`-groups are nilpotent. -/
theorem IsProP.isPronilpotent {p : ℕ} [Fact p.Prime] [SeparatelyContinuousMul G] [CompactSpace G]
    (hG : IsProP p G) : IsPronilpotent G := fun U ↦
  have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  (isProP_iff.mp hG U).isNilpotent

namespace IsPronilpotent

/-- A continuous surjective image of a pronilpotent group is pronilpotent. -/
theorem of_surjective (hG : IsPronilpotent G) (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsPronilpotent H := fun U ↦
  have : Group.IsNilpotent (G ⧸ (U.comap f hf).toSubgroup) := hG (U.comap f hf)
  Group.nilpotent_of_surjective
    (QuotientGroup.map _ U.toSubgroup f (U.toSubgroup_comap f hf).le)
    (QuotientGroup.map_surjective_of_surjective _ _ _
      ((QuotientGroup.mk'_surjective U.toSubgroup).comp hsurj) _)

/-- A quotient of a pronilpotent group is pronilpotent. -/
theorem quotient (hG : IsPronilpotent G) (N : Subgroup G) [N.Normal] : IsPronilpotent (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- An isomorphism of topological groups carries pronilpotence to its target. -/
theorem of_equiv (hG : IsPronilpotent G) (e : G ≃ₜ* H) : IsPronilpotent H :=
  hG.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

/-- A product of two pronilpotent groups is pronilpotent. -/
theorem prod (hG : IsPronilpotent G) (hH : IsPronilpotent H) : IsPronilpotent (G × H) := fun U ↦ by
  obtain ⟨V, W, φ, hφ⟩ := U.exists_surjective_prod_quotient
  have := hG V
  have := hH W
  exact Group.nilpotent_of_surjective φ hφ

/-- A product of pronilpotent groups is pronilpotent. The factors need not have bounded nilpotency
class, so an infinite product of nilpotent groups is pronilpotent without being nilpotent in
general. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    (hG : ∀ i, IsPronilpotent (G i)) : IsPronilpotent (∀ i, G i) := fun U ↦ by
  obtain ⟨I, V, φ, hφ⟩ := U.exists_finset_surjective_pi_quotient
  have (i : I) : Group.IsNilpotent (G i ⧸ (V i).toSubgroup) := hG i (V i)
  exact Group.nilpotent_of_surjective φ hφ

/-- Every subgroup of a pronilpotent profinite group is pronilpotent in the subspace topology. The
subgroup need not be closed. -/
theorem subgroup [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsPronilpotent G) (K : Subgroup G) : IsPronilpotent K := fun V ↦ by
  -- An open normal subgroup `N` of `G` meets `K` inside `V`, so `K ⧸ V` is a quotient of the image
  -- of `K` in the nilpotent group `G ⧸ N`.
  obtain ⟨N, hN⟩ := K.exists_openNormalSubgroup_comap_le V.toOpenSubgroup
  have := hG N
  let f : K →* G ⧸ N.toSubgroup := (QuotientGroup.mk' N.toSubgroup).comp K.subtype
  have hf : f.ker ≤ V.toSubgroup := fun x hx ↦
    hN (Subgroup.mem_comap.mpr ((QuotientGroup.eq_one_iff (x : G)).mp hx))
  let e := QuotientGroup.quotientKerEquivRange f
  exact Group.nilpotent_of_surjective ((QuotientGroup.mapOfLE hf).comp e.symm.toMonoidHom)
    ((QuotientGroup.mapOfLE_surjective hf).comp e.symm.surjective)

end IsPronilpotent

/-- Isomorphic topological groups are simultaneously pronilpotent. -/
theorem isPronilpotent_congr (e : G ≃ₜ* H) : IsPronilpotent G ↔ IsPronilpotent H :=
  ⟨fun hG ↦ hG.of_equiv e, fun hH ↦ hH.of_equiv e.symm⟩

end Basic

/-! ### The map to the product of the maximal pro-`p` quotients -/

section Product

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The product of the quotient maps from `G` to its maximal pro-`p` quotients is continuous. -/
theorem continuous_pi_maximalProPQuotient_mk :
    Continuous (MonoidHom.pi fun p : Nat.Primes ↦ maximalProPQuotient.mk p G) :=
  continuous_pi fun p ↦ maximalProPQuotient.continuous_mk p G

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- An element of the maximal pro-`q` quotient of a profinite group lifts to an element that is
trivial in the maximal pro-`p` quotients for all primes `p ≠ q`. The lift is taken in a Sylow
pro-`q` subgroup, whose image in a pro-`p` group is trivial. -/
private theorem exists_maximalProPQuotient_mk_eq_and_forall_ne (q : Nat.Primes)
    (y : maximalProPQuotient q G) :
    ∃ x : G, maximalProPQuotient.mk q G x = y ∧
      ∀ p : Nat.Primes, p ≠ q → maximalProPQuotient.mk p G x = 1 := by
  have := Fact.mk q.prop
  obtain ⟨P, hP⟩ := exists_isProPSylow (q : ℕ) G
  obtain ⟨x, hx, rfl⟩ :=
    Subgroup.mem_map.mp (hP.map_maximalProPQuotient_mk_eq_top ▸ Subgroup.mem_top y)
  refine ⟨x, rfl, fun p hpq ↦ ?_⟩
  let χ : P →ₜ* maximalProPQuotient p G :=
    { toMonoidHom := (maximalProPQuotient.mk p G).domRestrict P
      continuous_toFun := (maximalProPQuotient.continuous_mk p G).comp continuous_subtypeVal }
  exact hP.isProP.map_eq_one_of_coprime isProP_maximalProPQuotient
    ((Nat.coprime_primes q.prop p.prop).mpr (Subtype.coe_ne_coe.mpr hpq.symm)) χ ⟨x, hx⟩

/-- **A profinite group surjects onto the product of its maximal pro-`p` quotients.** -/
theorem surjective_pi_maximalProPQuotient_mk :
    Function.Surjective (MonoidHom.pi fun p : Nat.Primes ↦ maximalProPQuotient.mk p G) := by
  classical
  -- The image is compact, hence closed, and it contains the image of every coordinate embedding.
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← topologicalClosure_iSup_range_mulSingle_eq_top]
  refine Subgroup.topologicalClosure_minimal _ (iSup_le fun q ↦ ?_)
    (isCompact_range continuous_pi_maximalProPQuotient_mk).isClosed
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx, hx'⟩ := exists_maximalProPQuotient_mk_eq_and_forall_ne q y
  refine ⟨x, funext fun p ↦ ?_⟩
  by_cases hpq : p = q
  · subst hpq
    simpa using hx
  · simpa [hpq] using hx' p hpq

/-- In a pronilpotent profinite group the pro-`p` kernels, for all primes `p`, intersect
trivially: a finite nilpotent quotient is the product of its Sylow subgroups, and the projection
to the Sylow `p`-subgroup kills the pro-`p` kernel. -/
theorem IsPronilpotent.iInf_proPKernel_eq_bot (hG : IsPronilpotent G) :
    ⨅ p : Nat.Primes, proPKernel p G = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦
    Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
  have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae.out 1 5).mp (hG U)
  rw [← QuotientGroup.eq_one_iff, ← map_eq_one_iff e.symm e.symm.injective]
  funext p P
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
  let f : G ⧸ U.toSubgroup →* P :=
    ((Pi.evalMonoidHom _ P).comp (Pi.evalMonoidHom _ p)).comp e.symm.toMonoidHom
  have hf : Continuous f := continuous_of_discreteTopology
  exact MonoidHom.mem_ker.mp (proPKernel_le_ker P.isPGroup.isProP
    (f.comp (QuotientGroup.mk' U.toSubgroup)) (hf.comp QuotientGroup.continuous_mk)
    (Subgroup.mem_iInf.mp hx ⟨p, Nat.prime_of_mem_primeFactors p.prop⟩))

/-- If the pro-`p` kernels of a profinite group, for all primes `p`, intersect trivially, then the
map to the product of the maximal pro-`p` quotients is bijective. -/
private theorem bijective_pi_maximalProPQuotient_mk
    (h : ⨅ p : Nat.Primes, proPKernel p G = ⊥) :
    Function.Bijective (MonoidHom.pi fun p : Nat.Primes ↦ maximalProPQuotient.mk p G) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_, surjective_pi_maximalProPQuotient_mk⟩
  simpa only [MonoidHom.ker_pi, QuotientGroup.ker_mk'] using h

namespace IsPronilpotent

/-- **A pronilpotent profinite group is the product of its maximal pro-`p` quotients**: the
quotient maps combine to an isomorphism of topological groups `G ≃ₜ* ∏ p, G(p)`. -/
noncomputable def continuousMulEquivPiMaximalProPQuotient (hG : IsPronilpotent G) :
    G ≃ₜ* ∀ p : Nat.Primes, maximalProPQuotient p G :=
  ContinuousMulEquiv.ofBijectiveOfCompact
    (MonoidHom.pi fun p : Nat.Primes ↦ maximalProPQuotient.mk p G)
    continuous_pi_maximalProPQuotient_mk
    (bijective_pi_maximalProPQuotient_mk hG.iInf_proPKernel_eq_bot)

/-- The isomorphism to the product of the maximal pro-`p` quotients is given by the quotient
maps. -/
@[simp]
theorem continuousMulEquivPiMaximalProPQuotient_apply (hG : IsPronilpotent G) (x : G)
    (p : Nat.Primes) :
    hG.continuousMulEquivPiMaximalProPQuotient x p = maximalProPQuotient.mk p G x :=
  congrFun (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) x) p

/-- The element of a pronilpotent profinite group with prescribed classes `y p` in the maximal
pro-`p` quotients has class `y p`. -/
@[simp]
theorem mk_continuousMulEquivPiMaximalProPQuotient_symm (hG : IsPronilpotent G)
    (y : ∀ p : Nat.Primes, maximalProPQuotient p G) (p : Nat.Primes) :
    (hG.continuousMulEquivPiMaximalProPQuotient.symm y : maximalProPQuotient p G) = y p :=
  (hG.continuousMulEquivPiMaximalProPQuotient_apply _ p).symm.trans
    (congrFun (hG.continuousMulEquivPiMaximalProPQuotient.apply_symm_apply y) p)

end IsPronilpotent

/-- A profinite group is pronilpotent exactly when it is isomorphic, as a topological group, to
the product of its maximal pro-`p` quotients over all primes `p`. -/
theorem isPronilpotent_iff_nonempty_continuousMulEquiv_pi_maximalProPQuotient :
    IsPronilpotent G ↔ Nonempty (G ≃ₜ* ∀ p : Nat.Primes, maximalProPQuotient p G) := by
  refine ⟨fun hG ↦ ⟨hG.continuousMulEquivPiMaximalProPQuotient⟩, fun ⟨e⟩ ↦ ?_⟩
  refine IsPronilpotent.of_equiv (IsPronilpotent.pi fun p ↦ ?_) e.symm
  have := Fact.mk p.prop
  exact (isProP_maximalProPQuotient (p := p) (G := G)).isPronilpotent

/-- A profinite group is pronilpotent exactly when its pro-`p` kernels, for all primes `p`,
intersect trivially. -/
theorem isPronilpotent_iff_iInf_proPKernel_eq_bot :
    IsPronilpotent G ↔ ⨅ p : Nat.Primes, proPKernel p G = ⊥ := by
  refine ⟨IsPronilpotent.iInf_proPKernel_eq_bot, fun h ↦ ?_⟩
  exact isPronilpotent_iff_nonempty_continuousMulEquiv_pi_maximalProPQuotient.mpr
    ⟨ContinuousMulEquiv.ofBijectiveOfCompact _ continuous_pi_maximalProPQuotient_mk
      (bijective_pi_maximalProPQuotient_mk h)⟩

/-- A profinite group whose commutators are central, that is, one of nilpotency class at most two,
is isomorphic, as a topological group, to the product of its maximal pro-`p` quotients. The
isomorphism is `TauCeti.IsPronilpotent.continuousMulEquivPiMaximalProPQuotient`. -/
theorem nonempty_continuousMulEquiv_pi_maximalProPQuotient
    (hG : commutator G ≤ Subgroup.center G) :
    Nonempty (G ≃ₜ* ∀ p : Nat.Primes, maximalProPQuotient p G) :=
  have : Group.IsNilpotent G := Subgroup.isNilpotent_of_ker_le_center
    (Group.Abelianization.of (G := G)) (Group.Abelianization.ker_of G ▸ hG)
  ⟨this.isPronilpotent.continuousMulEquivPiMaximalProPQuotient⟩

/-- **Pronilpotent profinite groups are determined by their maximal pro-`p` quotients**: two of
them are isomorphic as topological groups exactly when their maximal pro-`p` quotients are, for
every prime `p`. -/
theorem IsPronilpotent.nonempty_continuousMulEquiv_iff {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hG : IsPronilpotent G) (hH : IsPronilpotent H) :
    Nonempty (G ≃ₜ* H) ↔
      ∀ p : Nat.Primes, Nonempty (maximalProPQuotient p G ≃ₜ* maximalProPQuotient p H) := by
  refine ⟨fun ⟨e⟩ p ↦ ⟨maximalProPQuotient.congr e⟩, fun h ↦ ?_⟩
  exact ⟨(hG.continuousMulEquivPiMaximalProPQuotient.trans
    (ContinuousMulEquiv.piCongrRight fun p ↦ (h p).some)).trans
      hH.continuousMulEquivPiMaximalProPQuotient.symm⟩

end Product

end TauCeti
