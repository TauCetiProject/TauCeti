/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.ExactSequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Twist
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Quotients of inner twists in continuous nonabelian cohomology

Let `p : A →ₜ* B` be equivariant and let `c` be a continuous cocycle of `G` in `A`. Write
`K` for the kernel of the induced map of twists and `Q = ₍c₎A / K`. The action on `Q`
descends from the inner action on `₍c₎A`. The projection is part of a short exact sequence
of `G`-groups even if `p` misses elements of `B`.

For surjective `p`, the first isomorphism theorem identifies `Q` with `₍p ∘ c₎B` equivariantly.
The inverse is continuous precisely when `p` is a quotient map. This distinction matters
for passing from group isomorphisms to bijections of continuous cocycles and their classes.

Use `Twist.isGroupExtension_quotient` with `IsGroupExtension.map_eq_one_iff_mem_range_map`
to identify the image of `H¹(G, K)` with the neutral fibre of the projection. For surjective
`p`, `map_quotient_eq_one_iff` identifies this same fibre, after translation by `c`, with
the fibre of `H¹(G, A) → H¹(G, B)` over `[p ∘ c]`.

For a quotient map, apply `Cocycle.mapEquiv` or `NonabelianH1.mapEquiv` to
`Twist.quotientContinuousMulEquiv` with `Twist.quotientContinuousMulEquiv_smul`.
The resulting equivalences factor the maps on cocycles and classes through the projection
(`Cocycle.mapEquiv_quotient_map` and `mapEquiv_quotient_map`).

## References

* M. Kim, *The motivic fundamental group of `P¹ ∖ {0, 1, ∞}` and the theorem of Siegel*,
  Invent. Math. 161 (2005), §1, Proposition 1 and the discussion of central quotients.
-/

public section

open Topology

namespace TauCeti.NonabelianH1

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [Group A] [TopologicalSpace A] [MulDistribMulAction G A]
  [Group B] [TopologicalSpace B] [MulDistribMulAction G B]

namespace Twist

variable (c : Cocycle G A) (p : A →ₜ* B)
  (h : ∀ (g : G) (a : A), p (ContinuousMonoidHom.id G g • a) = g • p a)

/-- The inner action descends to cosets of the twisted kernel. -/
instance : MulAction.QuotientAction G (ker c p h) :=
  MulAction.quotientAction_of_smul_mem smul_mem_ker

/-- The action on the quotient preserves its multiplication. -/
instance : MulDistribMulAction G (Twist c ⧸ ker c p h) :=
  (QuotientGroup.mk'_surjective _).mulDistribMulAction (QuotientGroup.mk' _)
    fun g x ↦ (MulAction.Quotient.smul_mk _ g x).symm

/-- Joint continuity descends along the open projection, with no separation condition on
the quotient. -/
instance [IsTopologicalGroup A] [ContinuousSMul G A] :
    ContinuousSMul G (Twist c ⧸ ker c p h) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := ker c p h))).continuous_comp_iff]
    exact QuotientGroup.continuous_mk.comp continuous_smul

/-- The twisted kernel and its quotient form an extension of `G`-groups for every `p`.
In particular, `IsGroupExtension.map_eq_one_iff_mem_range_map` gives exactness on `H¹`. -/
theorem isGroupExtension_quotient :
    IsGroupExtension G (ContinuousMonoidHom.subgroupSubtype (ker c p h))
      (QuotientTopGroup.mk (ker c p h)) where
  map_smul_left := coe_smul_ker
  map_smul_right g x := (MulAction.Quotient.smul_mk _ g x).symm
  isEmbedding := IsEmbedding.subtypeVal
  surjective := QuotientGroup.mk_surjective
  mulExact x := by
    simp [Set.mem_range, QuotientGroup.eq_one_iff]

section Surjective

variable (hp : Function.Surjective p)

/-- For a surjective coefficient map, the quotient by the twisted kernel is isomorphic to
the twist of the target by the image cocycle. -/
noncomputable def quotientEquiv :
    (Twist c ⧸ ker c p h) ≃* Twist (c.map (ContinuousMonoidHom.id G) p h) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_def c p h)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      ((map_surjective_iff c (ContinuousMonoidHom.id G) p h).mpr hp))

@[simp]
theorem quotientEquiv_apply_mk (x : Twist c) :
    quotientEquiv c p h hp x = map c (ContinuousMonoidHom.id G) p h x := by
  simp [quotientEquiv, QuotientGroup.quotientMulEquivOfEq_mk]

@[simp]
theorem quotientEquiv_symm_apply_map (x : Twist c) :
    (quotientEquiv c p h hp).symm (map c (ContinuousMonoidHom.id G) p h x) =
      (x : Twist c ⧸ ker c p h) :=
  (quotientEquiv c p h hp).symm_apply_eq.mpr (quotientEquiv_apply_mk c p h hp x).symm

/-- The quotient isomorphism intertwines the two inner actions. -/
theorem quotientEquiv_smul (g : G) (q : Twist c ⧸ ker c p h) :
    quotientEquiv c p h hp (g • q) = g • quotientEquiv c p h hp q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  simp only [MulAction.Quotient.smul_mk, quotientEquiv_apply_mk]
  exact map_smul (ContinuousMonoidHom.id G) p h g x

/-- The inverse is equivariant even when it need not be continuous. -/
theorem quotientEquiv_symm_smul (g : G) (y : Twist (c.map (ContinuousMonoidHom.id G) p h)) :
    (quotientEquiv c p h hp).symm (g • y) = g • (quotientEquiv c p h hp).symm y := by
  apply (quotientEquiv c p h hp).injective
  simp [quotientEquiv_smul]

/-- The forward isomorphism is always continuous for the quotient topology. -/
@[continuity, fun_prop]
theorem continuous_quotientEquiv : Continuous (quotientEquiv c p h hp) := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
  simpa only [Function.comp_def, quotientEquiv_apply_mk] using
    map_continuous (map c (ContinuousMonoidHom.id G) p h)

/-- The inverse of the first isomorphism is continuous exactly when the topology on `B`
is the quotient topology from `A`. -/
theorem continuous_quotientEquiv_symm_iff :
    Continuous (quotientEquiv c p h hp).symm ↔ IsQuotientMap p := by
  let e := (quotientEquiv c p h hp).toEquiv
  have he : ⇑(map c (ContinuousMonoidHom.id G) p h) = e ∘ QuotientGroup.mk :=
    funext fun x ↦ (quotientEquiv_apply_mk c p h hp x).symm
  rw [← isQuotientMap_map_iff c (ContinuousMonoidHom.id G) p h, he,
    (QuotientGroup.isQuotientMap_mk _).of_comp_iff]
  have hc : Continuous e := continuous_quotientEquiv c p h hp
  have heq := e.isHomeomorph_iff.symm
  simp only [isHomeomorph_iff_isQuotientMap_injective, e.injective, and_true, hc, true_and] at heq
  exact heq

end Surjective

section QuotientMap

variable (hp : IsQuotientMap p)

/-- The first isomorphism of twists as an isomorphism of topological groups, for a quotient
map on coefficients. -/
noncomputable def quotientContinuousMulEquiv :
    (Twist c ⧸ ker c p h) ≃ₜ* Twist (c.map (ContinuousMonoidHom.id G) p h) :=
  .mk (quotientEquiv c p h hp.surjective) (continuous_quotientEquiv c p h hp.surjective)
    ((continuous_quotientEquiv_symm_iff c p h hp.surjective).mpr hp)

@[simp]
theorem quotientContinuousMulEquiv_toMulEquiv :
    (quotientContinuousMulEquiv c p h hp : (Twist c ⧸ ker c p h) ≃*
      Twist (c.map (ContinuousMonoidHom.id G) p h)) = quotientEquiv c p h hp.surjective :=
  (rfl)

@[simp]
theorem coe_quotientContinuousMulEquiv :
    ⇑(quotientContinuousMulEquiv c p h hp) = quotientEquiv c p h hp.surjective :=
  ContinuousMulEquiv.coe_mk _ _ _

@[simp]
theorem coe_quotientContinuousMulEquiv_symm :
    ⇑(quotientContinuousMulEquiv c p h hp).symm = (quotientEquiv c p h hp.surjective).symm :=
  (rfl)

/-- Equivariance of the topological comparison for use with `Cocycle.mapEquiv` and
`NonabelianH1.mapEquiv`. -/
theorem quotientContinuousMulEquiv_smul (g : G) (q : Twist c ⧸ ker c p h) :
    quotientContinuousMulEquiv c p h hp (g • q) = g • quotientContinuousMulEquiv c p h hp q := by
  rw [coe_quotientContinuousMulEquiv, quotientEquiv_smul]

end QuotientMap

end Twist

open Twist (ker quotientEquiv quotientContinuousMulEquiv quotientContinuousMulEquiv_smul
  isGroupExtension_quotient)

variable (c : Cocycle G A) (p : A →ₜ* B)
  (h : ∀ (g : G) (a : A), p (ContinuousMonoidHom.id G g • a) = g • p a)

section Comparison

variable (hp : IsQuotientMap p)

/-- Projecting a twisted cocycle to the quotient and comparing with the target twist
is the same as applying the twisted coefficient homomorphism directly. -/
@[simp]
theorem Cocycle.mapEquiv_quotient_map (d : Cocycle G (Twist c)) :
    Cocycle.mapEquiv (quotientContinuousMulEquiv c p h hp)
      (quotientContinuousMulEquiv_smul c p h hp)
      (d.map (ContinuousMonoidHom.id G) (QuotientTopGroup.mk (ker c p h))
        (isGroupExtension_quotient c p h).compatible_right) =
      d.map (ContinuousMonoidHom.id G) (Twist.map c (ContinuousMonoidHom.id G) p h)
        (Twist.map_smul (ContinuousMonoidHom.id G) p h) := by
  ext g
  simp

/-- The map of twisted cohomology sets factors through the quotient by the twisted kernel
and the pointed comparison with the cohomology of the target twist. -/
@[simp]
theorem mapEquiv_quotient_map (x : NonabelianH1 G (Twist c)) :
    mapEquiv (quotientContinuousMulEquiv c p h hp) (quotientContinuousMulEquiv_smul c p h hp)
      (map (ContinuousMonoidHom.id G) (QuotientTopGroup.mk (ker c p h))
        (isGroupExtension_quotient c p h).compatible_right x) =
      map (ContinuousMonoidHom.id G) (Twist.map c (ContinuousMonoidHom.id G) p h)
        (Twist.map_smul (ContinuousMonoidHom.id G) p h) x := by
  induction x using induction_on with | mk d =>
  rw [map_mk, mapEquiv_mk, Cocycle.mapEquiv_quotient_map, map_mk]

/-- Translating the comparison back to the original coefficients recovers the map induced
by `p` after translation by `c`. -/
theorem ofTwistEquiv_mapEquiv_quotient_map [IsTopologicalGroup A] [IsTopologicalGroup B]
    (x : NonabelianH1 G (Twist c)) :
    ofTwistEquiv (c.map (ContinuousMonoidHom.id G) p h)
      (mapEquiv (quotientContinuousMulEquiv c p h hp) (quotientContinuousMulEquiv_smul c p h hp)
        (map (ContinuousMonoidHom.id G) (QuotientTopGroup.mk (ker c p h))
          (isGroupExtension_quotient c p h).compatible_right x)) =
      map (ContinuousMonoidHom.id G) p h (ofTwistEquiv c x) := by
  rw [mapEquiv_quotient_map, map_ofTwistEquiv]

end Comparison

/-- For a surjective coefficient map the quotient detects the fibre over `[p ∘ c]`.
Only the algebraic comparison is needed here, since a gauge is a single element. -/
theorem map_quotient_eq_one_iff [IsTopologicalGroup A] (hp : Function.Surjective p)
    (x : NonabelianH1 G (Twist c)) :
    map (ContinuousMonoidHom.id G) (QuotientTopGroup.mk (ker c p h))
      (isGroupExtension_quotient c p h).compatible_right x = 1 ↔
    map (ContinuousMonoidHom.id G) p h (ofTwistEquiv c x) =
      mk (c.map (ContinuousMonoidHom.id G) p h) := by
  induction x using induction_on with | mk d =>
  rw [map_mk, mk_eq_one_iff, ofTwistEquiv_mk, map_mk]
  conv_rhs => rw [eq_comm, mk_eq_mk_iff]
  -- Compare gauge witnesses before cancelling the final factor p (c g).
  let e := quotientEquiv c p h hp
  refine (e.toEquiv.trans (Twist.continuousMulEquiv _).toEquiv).exists_congr fun a ↦ ?_
  refine forall_congr' fun g ↦ ?_
  rw [← e.injective.eq_iff, Twist.ext_iff]
  simp [e, Twist.quotientEquiv_smul, ← mul_assoc, eq_mul_inv_iff_mul_eq]

end TauCeti.NonabelianH1
