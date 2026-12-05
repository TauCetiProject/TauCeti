/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.AwayFromLevel
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Realization
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Hecke operators from series of translates

A projection onto the subgroup of allowed supports lets one average translates without
introducing support outside that subgroup. For a finite family of finite-dimensional level
spaces, a convergent series of the resulting matrix coefficients is realized by a single
spherical operator, simultaneously on all the spaces.

This combines `Subgroup.exists_spherical_lift_of_translate` and
`LinearMap.exists_of_hasSum_inner_apply` for the away-from-level algebra. The application
is the Hecke realization of the Rallis series in `New/Spanning/Multiplicities/EqualMultiplicities`
of [grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open Representation
open scoped InnerProductSpace Pointwise

namespace Subgroup

universe u v

variable {G : Type u} [Group G]

/-- A translate in `D` admits a spherical lift supported in `D` if there is a projection onto
`D` preserving the level `K` whose removed part on `K` centralizes `D`. Its evaluation against
any `K`-invariant linear map agrees with that of the translate on level vectors. -/
theorem exists_sphericalAction_eq_translate {R : Type v} [CommRing R]
    (K D : Subgroup G) (π : G →* D)
    (hK : ∀ k : K, (π k : G) ∈ K) (hC : ∀ k : K, (π k : G)⁻¹ * k ∈ centralizer (D : Set G))
    (g : D) (hπ : π g = g) (hindex : IsUnit ((ConjAct.toConjAct (g : G) • K).relIndex K : R)) :
    ∃ a : K.sphericalSubalgebra R D,
      ∀ {V : Type*} [AddCommGroup V] [Module R V] (ρ : Representation R G V)
        (x : invariants (ρ.comp K.subtype)) {W : Type*} [AddCommMonoid W] [Module R W]
        (f : V →ₗ[R] W),
        (∀ k : K, ∀ y, f (ρ k y) = f y) →
        f (K.sphericalAction D ρ a x : V) = f (ρ g x) := by
  obtain ⟨b, _, hb⟩ := exists_spherical_lift_of_translate K (g : G) hindex
  let a := MonoidAlgebra.mapDomain π b
  let ρ₀ := ofMulAction R G (G ⧸ K)
  let x₀ := MonoidAlgebra.single ((1 : G) : G ⧸ K) (1 : R)
  have hx₀ (k : K) : ρ₀ k x₀ = x₀ :=
    mem_stabilizer.mp (le_stabilizer_ofMulAction_single_one R K k.property)
  have hπx : ∀ k : K, (ρ₀.comp (D.subtype.comp π)) k x₀ = x₀ :=
    fun k ↦ hx₀ ⟨_, hK k⟩
  have ha : a ∈ K.sphericalSubalgebra R D := by
    let A := Representation.asAlgebraHom (ρ₀.comp D.subtype) a
    suffices h : ∀ k : K, ρ₀ k (A x₀) = A x₀ by
      refine mem_sphericalSubalgebra_iff.mpr ((mem_invariants _ _).mpr fun k ↦ ?_)
      rw [MonoidAlgebra.mapDomainAlgHom_apply, asAlgebraHom_mapDomain]
      exact h k
    intro k
    let c : K := ⟨(π k : G)⁻¹ * k, K.mul_mem (K.inv_mem (hK k)) k.property⟩
    have hk : (k : G) = (π k : G) * c := by simp [c]
    have hcd (d : D) : Commute (c : G) (d : G) :=
      ((mem_centralizer_iff.mp (hC k)) d d.property).symm
    have hc : Commute (ρ₀ c) A :=
      commute_asAlgebraHom_of_forall_commute (ρ₀.comp D.subtype) (fun d ↦ (hcd d).map ρ₀) a
    have hcomm := LinearMap.congr_fun hc.eq x₀
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hx₀ c] at hcomm
    calc
      ρ₀ k (A x₀) = ρ₀ (π k : G) (ρ₀ c (A x₀)) :=
        (congrArg (fun z : G ↦ ρ₀ z (A x₀)) hk).trans (by rw [map_mul, mul_apply_eq_comp])
      _ = ρ₀ (π k : G) (A x₀) := congrArg (ρ₀ (π k : G)) hcomm
      _ = A x₀ := by
        simp only [A, a, asAlgebraHom_mapDomain, MonoidHom.comp_assoc]
        exact (hb (ρ₀.comp (D.subtype.comp π)) hπx).1 k
  refine ⟨⟨a, ha⟩, ?_⟩
  intro V _ _ ρ x W _ _ f hf
  let F : IntertwiningMap ρ₀ ρ := (ρ.ofMulActionQuotientMapEquiv K).symm x
  have hFx : F x₀ = x := by
    rw [← coe_ofMulActionQuotientMapEquiv_apply]
    simp [F]
  have ht := (hb (ρ₀.comp (D.subtype.comp π)) hπx).2 (f ∘ₗ F.toLinearMap) (fun k y ↦ by
    simp only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply, MonoidHom.comp_apply,
      coe_subtype]
    rw [F.isIntertwining]
    exact hf ⟨_, hK k⟩ (F y))
  simp only [coe_sphericalAction_apply, MonoidAlgebra.mapDomainAlgHom_apply, a,
    asAlgebraHom_mapDomain, MonoidHom.comp_assoc]
  simpa only [LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
    ← asAlgebraHom_mapDomain, F.apply_asAlgebraHom, F.isIntertwining, hFx,
    MonoidHom.comp_apply, coe_subtype, hπ] using ht

/-- A series of weighted translates in `D` whose matrix coefficients converge on each member
of a finite family of finite-dimensional level spaces is realized by one simultaneous Hecke
operator supported in `D`. The common weights `w` may have a separate scalar normalization `c`
on each representation. -/
theorem exists_hecke_operator_of_hasSum_translates {𝕜 : Type*} [RCLike 𝕜]
    (K D : Subgroup G) (π : G →* D) (hK : ∀ k : K, (π k : G) ∈ K)
    (hC : ∀ k : K, (π k : G)⁻¹ * k ∈ centralizer (D : Set G))
    {J I : Type*} [Finite J] {V : J → Type*} [∀ j, NormedAddCommGroup (V j)]
    [∀ j, InnerProductSpace 𝕜 (V j)] (ρ : ∀ j, Representation 𝕜 G (V j))
    [∀ j, FiniteDimensional 𝕜 (invariants ((ρ j).comp K.subtype))]
    (hρ : ∀ j (y : invariants ((ρ j).comp K.subtype)) (k : K) (z : V j),
      ⟪(y : V j), ρ j k z⟫_𝕜 = ⟪(y : V j), z⟫_𝕜)
    (g : I → D) (hπ : ∀ i, π (g i) = g i)
    (hg : ∀ i, (ConjAct.toConjAct (g i : G) • K).relIndex K ≠ 0)
    (w : I → 𝕜) (c : J → 𝕜)
    {B : ∀ j, invariants ((ρ j).comp K.subtype) → invariants ((ρ j).comp K.subtype) → 𝕜}
    (hB : ∀ j (x y : invariants ((ρ j).comp K.subtype)),
      HasSum (fun i ↦ c j * w i * ⟪(y : V j), ρ j (g i) x⟫_𝕜) (B j x y)) :
    ∃ T : K.heckeAlgebraAwayFromLevel D ρ, ∀ j x y, c j * ⟪y, T.val j x⟫_𝕜 = B j x y := by
  classical
  have hlift i := exists_sphericalAction_eq_translate K D π hK hC (g i) (hπ i)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (hg i)) :
      IsUnit ((ConjAct.toConjAct (g i : G) • K).relIndex K : 𝕜))
  choose a ha using hlift
  let L : K.sphericalSubalgebra 𝕜 D →ₗ[𝕜] _ :=
    LinearMap.pi fun j ↦ c j • (K.sphericalAction D (ρ j)).toLinearMap
  have hL (b : K.sphericalSubalgebra 𝕜 D) j x y :
      ⟪y, L b j x⟫_𝕜 = c j * ⟪y, K.sphericalAction D (ρ j) b x⟫_𝕜 := by
    simp [L, inner_smul_right]
  have hs : ∀ j x y, HasSum (fun i ↦ ⟪y, L (w i • a i) j x⟫_𝕜) (B j x y) := by
    intro j x y
    convert hB j x y using 1
    funext i
    rw [hL, map_smul, LinearMap.smul_apply, inner_smul_right, ← mul_assoc]
    exact congrArg (c j * w i * ·) (ha i (ρ j) x (innerₛₗ 𝕜 (y : V j)) (hρ j y))
  obtain ⟨b, hb⟩ := L.exists_of_hasSum_inner_apply hs
  refine ⟨⟨fun j ↦ K.sphericalAction D (ρ j) b,
    mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨b, fun _ ↦ rfl⟩⟩, fun j x y ↦ ?_⟩
  exact (hL b j x y).symm.trans (hb j x y)

end Subgroup
