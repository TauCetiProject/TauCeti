/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Level.Algebra
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Basic
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Group-algebra operators away from the level

For subgroups `K` (the level) and `D` (the allowed supports) of a group `G`, the spherical
subalgebra of `R[D]` consists of the elements that preserve `K`-fixed vectors in every
representation of `G`. One can test membership on just the vector of the identity coset in
`R[G ⧸ K]`: every fixed vector is the image of that vector under an intertwining map.

The image on a family of level spaces is a Hecke algebra of simultaneous operators. Taking
one image into the product, rather than a product of separate images, ensures that an operator
on every member of the family is realized by the *same* element supported in `D`.

The spherical subalgebra and its joint image are the constructions `New.Data.sphericalAlgebra`
and `New.Data.heckeAlgebra` in `grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), revision `72fead1`.
-/

public section

namespace Subgroup

open Representation
open scoped Pointwise

universe u v

variable {R : Type u} {G : Type v} [CommRing R] [Group G] {K D : Subgroup G}
variable {V : Type*} [AddCommGroup V] [Module R V]

private theorem mapsTo_invariants_of_cosetVector (ρ : Representation R G V)
    {a : MonoidAlgebra R G}
    (ha : (ofMulAction R G (G ⧸ K)).asAlgebraHom a
      (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) ∈
        invariants ((ofMulAction R G (G ⧸ K)).comp K.subtype)) :
    Set.MapsTo (ρ.asAlgebraHom a) (invariants (ρ.comp K.subtype))
      (invariants (ρ.comp K.subtype)) := by
  intro v hv
  let f := (ρ.ofMulActionQuotientMapEquiv K).symm ⟨v, hv⟩
  have hf : f (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) = v := by
    simp [f]
  rw [← hf, ← f.apply_asAlgebraHom]
  refine (mem_invariants _ _).2 fun k ↦ ?_
  rw [MonoidHom.comp_apply, ← f.isIntertwining]
  exact congrArg f ((mem_invariants _ _).1 ha k)

/-- The subalgebra of `R[D]` whose elements preserve `K`-fixed vectors in every representation
of `G`. Neither subgroup need be normal, and no finiteness of either subgroup is required. -/
noncomputable def sphericalSubalgebra (K : Subgroup G) (R : Type*) [CommRing R]
    (D : Subgroup G) : Subalgebra R (MonoidAlgebra R D) := by
  let ρ := ofMulAction R G (G ⧸ K)
  let A := ρ.asAlgebraHom.comp (MonoidAlgebra.mapDomainAlgHom R R D.subtype)
  let P := invariants (ρ.comp K.subtype)
  exact {
    carrier := {a | ∀ x ∈ P, A a x ∈ P}
    mul_mem' := fun ha hb x hx ↦ by simpa only [map_mul, mul_apply_eq_comp] using ha _ (hb x hx)
    add_mem' := fun ha hb x hx ↦ by
      simpa only [map_add, LinearMap.add_apply] using P.add_mem (ha x hx) (hb x hx)
    algebraMap_mem' := fun r x hx ↦ by
      simpa only [AlgHom.commutes, Module.algebraMap_end_apply] using P.smul_mem r hx
    zero_mem' := fun x _ ↦ by simpa only [map_zero, LinearMap.zero_apply] using P.zero_mem
    one_mem' := fun x hx ↦ by simpa only [map_one, one_apply_eq_self] using hx }

/-- Test sphericality by the image of the single basis vector of the identity coset. -/
theorem mem_sphericalSubalgebra_iff {a : MonoidAlgebra R D} :
    a ∈ K.sphericalSubalgebra R D ↔
      (ofMulAction R G (G ⧸ K)).asAlgebraHom (MonoidAlgebra.mapDomainAlgHom R R D.subtype a)
        (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) ∈
          invariants ((ofMulAction R G (G ⧸ K)).comp K.subtype) := by
  let ρ := ofMulAction R G (G ⧸ K)
  refine ⟨fun h ↦ h _ ?_, fun h x hx ↦ mapsTo_invariants_of_cosetVector ρ h hx⟩
  simpa only [coe_ofMulActionQuotientMapEquiv_apply, IntertwiningMap.id_apply] using
    ((ρ.ofMulActionQuotientMapEquiv K) (IntertwiningMap.id ρ)).property

/-- An element of `R[D]` is spherical exactly when its pushforward to `R[G]` lies in the universal
level algebra of `K`. -/
theorem mem_sphericalSubalgebra_iff_mapDomainAlgHom_mem_universalLevelAlgebra
    {a : MonoidAlgebra R D} :
    a ∈ K.sphericalSubalgebra R D ↔
      MonoidAlgebra.mapDomainAlgHom R R D.subtype a ∈ K.toSubmonoid.universalLevelAlgebra R := by
  rw [mem_sphericalSubalgebra_iff, mem_universalLevelAlgebra_toSubmonoid_iff, weightSpace_one]

/-- A single group element with nonzero coefficient is spherical exactly when its inverse
conjugates the level into itself. This needs an inclusion, not equality of the subgroups. -/
theorem single_mem_sphericalSubalgebra_iff (d : D) (r : R) (hr : r ≠ 0) :
    MonoidAlgebra.single d r ∈ K.sphericalSubalgebra R D ↔
      ∀ k ∈ K, (d : G)⁻¹ * k * d ∈ K := by
  suffices (∀ k ∈ K, (d : G)⁻¹ * k⁻¹ * d ∈ K) ↔ ∀ k ∈ K, (d : G)⁻¹ * k * d ∈ K by
    simpa [mem_sphericalSubalgebra_iff, MulAction.Quotient.smul_mk,
      MonoidAlgebra.single_left_inj hr, QuotientGroup.eq] using this
  exact ⟨fun h k hk ↦ by simpa using h k⁻¹ (K.inv_mem hk),
    fun h k hk ↦ h k⁻¹ (K.inv_mem hk)⟩

/-- A spherical element preserves level invariants in any representation, even if their
ambient module is in a different universe from the coset representation. -/
theorem mapsTo_invariants_of_mem_sphericalSubalgebra {a : MonoidAlgebra R D}
    (ha : a ∈ K.sphericalSubalgebra R D) (ρ : Representation R G V) :
    Set.MapsTo (ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom R R D.subtype a))
      (invariants (ρ.comp K.subtype)) (invariants (ρ.comp K.subtype)) :=
  mapsTo_invariants_of_cosetVector ρ (mem_sphericalSubalgebra_iff.mp ha)

/-- An element is spherical exactly when it preserves the level invariants of every
representation in the universe containing the coset representation. -/
theorem mem_sphericalSubalgebra_iff_forall {a : MonoidAlgebra R D} :
    a ∈ K.sphericalSubalgebra R D ↔
      ∀ (W : Type (max u v)) [AddCommGroup W] [Module R W] (ρ : Representation R G W),
        Set.MapsTo (ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom R R D.subtype a))
          (invariants (ρ.comp K.subtype)) (invariants (ρ.comp K.subtype)) := by
  refine ⟨fun h _ _ _ ρ ↦ mapsTo_invariants_of_mem_sphericalSubalgebra h ρ, fun h x hx ↦ ?_⟩
  exact h _ (ofMulAction R G (G ⧸ K)) hx

/-- The action of spherical elements on one level space. -/
noncomputable def sphericalAction (K D : Subgroup G) (ρ : Representation R G V) :
    K.sphericalSubalgebra R D →ₐ[R] Module.End R (invariants (ρ.comp K.subtype)) :=
  (ρ.asAlgebraHom.comp ((MonoidAlgebra.mapDomainAlgHom R R D.subtype).comp
    (K.sphericalSubalgebra R D).val)).restrictEnd (invariants (ρ.comp K.subtype))
      fun a _ hv ↦ mapsTo_invariants_of_mem_sphericalSubalgebra a.property ρ hv

/-- Evaluate the spherical action by the ambient group-algebra action. -/
@[simp] theorem coe_sphericalAction_apply (K : Subgroup G) (ρ : Representation R G V)
    (a : K.sphericalSubalgebra R D) (v : invariants (ρ.comp K.subtype)) :
    (K.sphericalAction D ρ a v : V) =
      ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom R R D.subtype a.val) v := by
  unfold sphericalAction
  exact AlgHom.coe_restrictEnd_apply _ _ _ a v

/-- Suppose `K` is generated by its intersections with `D` and with the centralizer of `D`.
If the index of `L ∩ dLd⁻¹` in `L = K ∩ D` is a unit in `R`, the translate by `d : D`
has a spherical lift supported in `D`. On `K`-fixed vectors the lift and the translate agree
when tested against any linear map invariant under `L`.

This is the averaging step of `New.Data.exists_heckeAlgebra_inner_eq_inner_translate` in
[grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Multiplicities/EqualMultiplicities.lean
-/
theorem exists_apply_sphericalAction_eq_apply_translate (K : Subgroup G) {D : Subgroup G}
    (hK : K ≤ (K ⊓ D) ⊔ (K ⊓ centralizer (D : Set G))) (d : D)
    (hidx : IsUnit ((ConjAct.toConjAct d • K.subgroupOf D).relIndex (K.subgroupOf D) : R)) :
    ∃ a : K.sphericalSubalgebra R D, ∀ {V W : Type*} [AddCommGroup V] [Module R V]
      [AddCommMonoid W] [Module R W] (ρ : Representation R G V)
      (x : invariants (ρ.comp K.subtype)) (f : V →ₗ[R] W),
      (∀ k : ↥(K ⊓ D), ∀ v : V, f (ρ (k : G) v) = f v) →
      f (K.sphericalAction D ρ a x : V) = f (ρ (d : G) x) := by
  let L := K.subgroupOf D
  obtain ⟨a, _, ha⟩ := exists_spherical_lift_of_translate L d hidx
  -- Use the same universal fixed vector to test sphericality and to transfer evaluations.
  let τ := ofMulAction R G (G ⧸ K)
  let e := MonoidAlgebra.single ((1 : G) : G ⧸ K) (1 : R)
  have heK : K ≤ τ.stabilizer e := le_stabilizer_ofMulAction_single_one R K
  have heL : e ∈ invariants ((τ.comp D.subtype).comp L.subtype) := by
    rw [invariants_comp_comp_subtype, subgroupOf_map_subtype]
    exact invariants_comp_subtype_antitone (ρ := τ) inf_le_left
      (mem_invariants_comp_subtype_iff.mpr heK)
  have havg := ha (τ.comp D.subtype) ((mem_invariants _ _).mp heL)
  have hmem : a ∈ K.sphericalSubalgebra R D := by
    rw [mem_sphericalSubalgebra_iff, MonoidAlgebra.mapDomainAlgHom_apply, asAlgebraHom_mapDomain,
      mem_invariants_comp_subtype_iff]
    refine hK.trans (sup_le ?_ ?_)
    · intro k hk
      obtain ⟨hkK, hkD⟩ := mem_inf.mp hk
      exact mem_stabilizer.mpr (havg.1 ⟨⟨k, hkD⟩, mem_subgroupOf.mpr hkK⟩)
    · intro k hk
      obtain ⟨hkK, hkC⟩ := mem_inf.mp hk
      have hcomm (l : D) : Commute k (l : G) :=
        (mem_centralizer_iff.mp hkC l l.property).symm
      have hmap := commute_asAlgebraHom_of_forall_commute (τ.comp D.subtype) (x := τ k)
        (fun l ↦ (hcomm l).map τ) a
      have he := LinearMap.congr_fun hmap.eq e
      simp only [mul_apply_eq_comp] at he
      exact mem_stabilizer.mpr (he.trans (congrArg _ (mem_stabilizer.mp (heK hkK))))
  refine ⟨⟨a, hmem⟩, ?_⟩
  intro U W _ _ _ _ ρ x f hf
  let φ : IntertwiningMap τ ρ := (ρ.ofMulActionQuotientMapEquiv K).symm x
  have hφ : φ e = (x : U) := by
    rw [← coe_ofMulActionQuotientMapEquiv_apply]
    simp [φ]
  have h := havg.2 (f ∘ₗ φ.toLinearMap) fun k w ↦ by
    simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, MonoidHom.comp_apply,
      coe_subtype, φ.isIntertwining]
    exact hf ⟨k, mem_inf.mpr ⟨mem_subgroupOf.mp k.property, k.val.property⟩⟩ _
  rw [← asAlgebraHom_mapDomain] at h
  simpa only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, φ.apply_asAlgebraHom,
    φ.isIntertwining, hφ, MonoidHom.comp_apply, coe_subtype, coe_sphericalAction_apply,
    MonoidAlgebra.mapDomainAlgHom_apply] using h

/-- A level-preserving operator that commutes with the action of `D` also commutes on the
level space with each spherical operator supported in `D`. -/
theorem _root_.Representation.commute_restrict_sphericalAction (ρ : Representation R G V)
    {T : Module.End R V}
    (hT : ∀ x ∈ invariants (ρ.comp K.subtype), T x ∈ invariants (ρ.comp K.subtype))
    (hD : ∀ d : D, Commute T (ρ (d : G))) (a : K.sphericalSubalgebra R D) :
    Commute (T.restrict hT) (K.sphericalAction D ρ a) := by
  have h := commute_asAlgebraHom_of_forall_commute (ρ.comp D.subtype : Representation R D V) hD
    a.val
  rw [asAlgebraHom_def, ← MonoidAlgebra.lift_mapDomain] at h
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  -- Expose composition on the subtype before rewriting its coercions to the ambient space.
  change T (K.sphericalAction D ρ a x : V) = (K.sphericalAction D ρ a (T.restrict hT x) : V)
  rw [coe_sphericalAction_apply, coe_sphericalAction_apply, LinearMap.coe_restrict_apply]
  exact LinearMap.congr_fun h.eq (x : V)

/-- The simultaneous Hecke algebra on a family of level spaces. -/
noncomputable def heckeAlgebraAwayFromLevel (K D : Subgroup G) {ι : Type*}
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (ρ : ∀ i, Representation R G (W i)) :
    Subalgebra R (∀ i, Module.End R (invariants ((ρ i).comp K.subtype))) :=
  (AlgHom.pi fun i ↦ K.sphericalAction D (ρ i)).range

/-- A family belongs to the simultaneous algebra precisely when a single spherical element
realizes all its components. -/
theorem mem_heckeAlgebraAwayFromLevel_iff {ι : Type*} {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    {ρ : ∀ i, Representation R G (W i)}
    {T : ∀ i, Module.End R (invariants ((ρ i).comp K.subtype))} :
    T ∈ K.heckeAlgebraAwayFromLevel D ρ ↔
      ∃ a : K.sphericalSubalgebra R D, ∀ i, K.sphericalAction D (ρ i) a = T i := by
  simp only [heckeAlgebraAwayFromLevel, AlgHom.mem_range, funext_iff, AlgHom.pi_apply]

end Subgroup
