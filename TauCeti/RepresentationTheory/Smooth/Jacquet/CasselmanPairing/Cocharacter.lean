/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.ContractingLevel
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Topology
import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Basic

/-!
# Casselman's pairing for the parabolic pair of a cocharacter

Let `G` be a smooth affine group over the valuation ring of a nonarchimedean local field `E` of
residue characteristic `p`, let `λ` be a cocharacter of `G`, and let `V` be an admissible
representation of `G(E)` over a field in which `p ≠ 0`, or more generally over a commutative
artinian ring in which `p` is a unit. The cocharacter defines the opposite
subgroups `P(λ)` and `P(-λ)`, with unipotent parts `U(λ)` and `U(-λ)` and common Levi factor `Z(λ)`;
if `G` is reductive these are opposite parabolic subgroups.

There is a unique pairing between the Jacquet modules of `V` along `U(λ)(E)` and of `V^∨` along
`U(-λ)(E)` such that `⟨λ(t) v, f⟩ = f (λ(t) v)` for all `v` and `f` and all sufficiently small `t`.
It is invariant under `Z(λ)(E)`, and it is nondegenerate if the Jacquet module of `V` is projective,
in particular over a field. The statement does not refer to a choice of
uniformizer.

## Main results

* `Representation.IntertwiningMap.exists_nondegenerate_pairing_of_cocharacter`,
  `Representation.IntertwiningMap.pairing_ext_of_cocharacter`: existence and uniqueness, for any
  models of the two Jacquet modules.
* `Representation.exists_nondegenerate_jacquet_pairing`: existence for the spaces of coinvariants,
  over a field.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.2.
-/

public section

open Filter Topology Module WithConv TauCeti TauCeti.Cocharacter
open scoped ValuativeRel TauCeti.PointTopology

namespace Representation

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {H : Type*} [CommRing H] [HopfAlgebra 𝒪[E] H] [Algebra.Smooth 𝒪[E] H]
  {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

omit [IsNonarchimedeanLocalField E] [Algebra.Smooth 𝒪[E] H] [TopologicalSpace E] in
/-- The kernel of the projection onto the Jacquet module along `U(λ)(E)`. -/
private theorem ker_jacquetMk_unipotent {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) W) (l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E])
    {M : Type*} [Group M] (φ : M →* parabolic E l) :
    LinearMap.ker (σ.jacquetMk ((unipotent E l).subgroupOf (parabolic E l)) φ).toLinearMap =
      Coinvariants.ker (σ.comp (unipotent E l).subtype) := by
  have h := σ.ker_jacquetMk ((unipotent E l).subgroupOf (parabolic E l)) φ
  rwa [Subgroup.map_subgroupOf_eq_of_le unipotent_le_parabolic] at h

namespace IntertwiningMap

variable {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]}
  {ρ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) V} [IsAdmissible ρ]
  {J : Representation k (levi E l) W} {J' : Representation k (levi E l) W'}
  (pr : IntertwiningMap (ρ.comp (levi E l).subtype) J) (hsurj : Function.Surjective pr)
  (hker : LinearMap.ker pr.toLinearMap = Coinvariants.ker (ρ.comp (unipotent E l).subtype))
  (pr' : IntertwiningMap (ρ.smoothDual.comp (levi E l).subtype) J')
  (hsurj' : Function.Surjective pr')
  (hker' : LinearMap.ker pr'.toLinearMap = Coinvariants.ker (V := ρ.dual.smoothVectors.toSubmodule)
    (ρ.smoothDual.comp (unipotent E l.oppositeCocharacter).subtype))

/-- Casselman's pairing for `λ(ϖ)` computes the matrix coefficients at `λ(t)` for all small `t`. -/
private theorem exists_forall_casselmanPairing_pointsHom_apply_eq [IsArtinianRing k]
    (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k)) {ϖ : 𝒪[E]} (hϖ : Irreducible ϖ)
    {t₀ : Eˣ} (ht₀ : algebraMap 𝒪[E] E ϖ = t₀)
    (hφ : IsClosedEmbedding (levi E l).subtype)
    (hl : HasContractingLevels k (unipotent E l) (unipotent E l.oppositeCocharacter)
      (levi E l).subtype ⟨pointsHom E l t₀, pointsHom_mem_levi t₀⟩)
    (v : V) (f : ρ.dual.smoothVectors.toSubmodule) :
    ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
      pr.casselmanPairing hsurj hker hφ (l.pointsHom_mem_center_levi t₀) hl pr' hker' hsurj'
        (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) (pr' f) =
          (f : Dual k V) (ρ (pointsHom E l t) v) := by
  obtain ⟨K, r, hr, hKr, hKc, hK, hKU⟩ :=
    HopfAlgebra.exists_openSubgroup_eq_map_congruenceSubgroup p
    (inter_mem ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) f).mem_nhds (one_mem _)))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : SeparatelyContinuousMul K := K.toSubgroup.toSubmonoid.separatelyContinuousMul
  have hKl := isContractingLevel_map_congruenceSubgroup (H := H) (l := l)
    ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit) ht₀ hr
  rw [← hKr] at hKl
  obtain ⟨c, hc⟩ := pr.exists_forall_casselmanPairing_apply_eq hsurj hker hφ
    (l.pointsHom_mem_center_levi t₀) hl pr' hker' hsurj' K hKc (hK.hasUnitProOrder hp) hKl
  refine ⟨c, fun x hx t hxt ↦ ?_⟩
  -- Write `x = ϖ ^ c * y`; then `λ(t) = λ(ϖ) ^ c * λ(y)`, and `λ(y)⁻¹` maps `K ∩ U(-λ)` to `K`.
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  let s : Eˣ := (t₀ ^ c)⁻¹ * t
  have hs : algebraMap 𝒪[E] E y = s := by
    simp [s, ← hxt, ht₀]
  have hts : (⟨pointsHom E l t₀, pointsHom_mem_levi t₀⟩ : levi E l) ^ c *
      ⟨pointsHom E l s, pointsHom_mem_levi s⟩ = ⟨pointsHom E l t, pointsHom_mem_levi t⟩ :=
    Subtype.ext (by simp [s])
  have h := hc ⟨pointsHom E l s, pointsHom_mem_levi s⟩
    (fun m hm ↦ (Subgroup.mem_normalizer_iff''.1
      (Subgroup.center_le_normalizer _ (l.pointsHom_mem_center_levi s)) m).1 hm)
    (fun n hn ↦ by
      rw [hKr] at hn
      rw [← OpenSubgroup.mem_toSubgroup, hKr]
      exact (inv_conj_mem_map_congruenceSubgroup_integer hs hn).1)
    v (fun u hu ↦ (hKU hu).1) f (fun u hu ↦ (hKU hu).2)
  rwa [hts] at h

include hsurj hker hsurj' hker' in
/-- **Casselman's pairing for the parabolic pair of a cocharacter.** Let `V` be admissible over an
artinian ring in which the residue characteristic is a unit. Let `W` and `W'` be models of the
Jacquet modules of `V` along `U(λ)(E)` and of `V^∨` along `U(-λ)(E)`, and let `W` be projective,
which is automatic over a field. There is a nondegenerate
pairing between them, invariant under `Z(λ)(E)`, whose value at `λ(t) (pr v)` and `pr' f` is
`f (λ(t) v)` for every `t` in a power of the maximal ideal depending on `v` and `f`. -/
theorem exists_nondegenerate_pairing_of_cocharacter [IsArtinianRing k]
    [Module.Projective k W] (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k)) :
    ∃ B : W →ₗ[k] W' →ₗ[k] k, B.Nondegenerate ∧ (∀ m w w', B (J m w) (J' m w') = B w w') ∧
      ∀ v (f : ρ.dual.smoothVectors.toSubmodule), ∃ c : ℕ,
        ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
          B (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) (pr' f) =
            (f : Dual k V) (ρ (pointsHom E l t) v) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨t₀, ht₀⟩ := ((map_ne_zero_iff _ (IsFractionRing.injective 𝒪[E] E)).2 hϖ.ne_zero).isUnit
  have hφ : IsClosedEmbedding (levi E l).subtype := l.isClosed_levi.isClosedEmbedding_subtypeVal
  have hl := hasContractingLevels_unipotent (A := k) (l := l) p hp
    ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit) ht₀.symm
  have ha := l.pointsHom_mem_center_levi t₀
  exact ⟨pr.casselmanPairing hsurj hker hφ ha hl pr' hker' hsurj',
    pr.nondegenerate_casselmanPairing hsurj hker hφ ha hl pr' hker' hsurj',
    pr.casselmanPairing_apply_apply_apply hsurj hker hφ ha hl pr' hker' hsurj',
    pr.exists_forall_casselmanPairing_pointsHom_apply_eq hsurj hker pr' hsurj' hker' p hp hϖ
      ht₀.symm hφ hl⟩

include hsurj hsurj' in
/-- **Uniqueness of Casselman's pairing.** Let `pr` be a surjection that kills the vectors `n v - v`
with `n` in `U(λ)(E)`, and `pr'` a surjection from `V^∨`, both intertwining for `Z(λ)(E)`. Two
pairings of their targets over a noetherian ring in which the residue characteristic is a unit are
equal if they agree at `λ(t) (pr v)` and `pr' f` for every `t` in a power of the maximal ideal
depending on `v` and `f`. -/
theorem pairing_ext_of_cocharacter [IsNoetherianRing k]
    (hN : Coinvariants.ker (ρ.comp (unipotent E l).subtype) ≤ LinearMap.ker pr.toLinearMap)
    (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k))
    {B B' : W →ₗ[k] W' →ₗ[k] k}
    (h : ∀ v (f : ρ.dual.smoothVectors.toSubmodule), ∃ c : ℕ,
      ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
        B (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) (pr' f) =
          B' (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) (pr' f)) : B = B' := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  obtain ⟨t₀, ht₀⟩ := ((map_ne_zero_iff _ (IsFractionRing.injective 𝒪[E] E)).2 hϖ.ne_zero).isUnit
  have hϖm : ϖ ∈ 𝓂[E] := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  have hl := hasContractingLevels_unipotent (A := k) (l := l) p hp hϖm ht₀.symm
  refine LinearMap.flip_inj (LinearMap.ext fun w' ↦ ?_)
  obtain ⟨f, rfl⟩ := hsurj' w'
  refine pr.eq_of_forall_eventually_apply_eq hsurj hN (l.pointsHom_mem_center_levi t₀) hl
    fun v ↦ ?_
  obtain ⟨c, hc⟩ := h v f
  filter_upwards [eventually_ge_atTop c] with n hn
  have hpow : (⟨pointsHom E l t₀, pointsHom_mem_levi t₀⟩ : levi E l) ^ n =
      ⟨pointsHom E l (t₀ ^ n), pointsHom_mem_levi (t₀ ^ n)⟩ := Subtype.ext (by simp)
  rw [hpow]
  exact hc (ϖ ^ n) (Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hϖm n)) (t₀ ^ n) (by simp [ht₀])

end IntertwiningMap

/-- **Casselman's pairing** between the Jacquet module of an admissible representation along
`U(λ)(E)` and that of its smooth dual along `U(-λ)(E)`, on the spaces of coinvariants: a
nondegenerate pairing, invariant under `Z(λ)(E)`, whose value at the classes of `λ(t) v` and `f` is
`f (λ(t) v)` for every `t` in a power of the maximal ideal depending on `v` and `f`. -/
theorem exists_nondegenerate_jacquet_pairing {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (p : ℕ) [CharP 𝓀[E] p] (hp : (p : k) ≠ 0)
    (l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E])
    (ρ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) V) [IsAdmissible ρ] :
    ∃ B : Coinvariants ((ρ.comp (parabolic E l).subtype).comp
          ((unipotent E l).subgroupOf (parabolic E l)).subtype) →ₗ[k]
        Coinvariants (V := ρ.dual.smoothVectors.toSubmodule)
          ((ρ.smoothDual.comp (parabolic E l.oppositeCocharacter).subtype).comp
            ((unipotent E l.oppositeCocharacter).subgroupOf
              (parabolic E l.oppositeCocharacter)).subtype) →ₗ[k] k,
      B.Nondegenerate ∧
      (∀ m ∈ levi E l, ∀ v f, B (Coinvariants.mk _ (ρ m v)) (Coinvariants.mk _ (ρ.smoothDual m f)) =
        B (Coinvariants.mk _ v) (Coinvariants.mk _ f)) ∧
      ∀ v f, ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
        B (Coinvariants.mk _ (ρ (pointsHom E l t) v)) (Coinvariants.mk _ f) =
          (f : Dual k V) (ρ (pointsHom E l t) v) := by
  let φ : levi E l →* parabolic E l := Subgroup.inclusion levi_le_parabolic
  let φ' : levi E l →* parabolic E l.oppositeCocharacter :=
    Subgroup.inclusion ((levi_oppositeCocharacter l).ge.trans levi_le_parabolic)
  obtain ⟨B, hB, hm, ht⟩ := IntertwiningMap.exists_nondegenerate_pairing_of_cocharacter
    (ρ := ρ) (l := l) (ρ.jacquetMk _ φ) (ρ.jacquetMk_surjective _ φ)
    (ker_jacquetMk_unipotent ρ l φ)
    (jacquetMk (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ')
    (jacquetMk_surjective (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ')
    (ker_jacquetMk_unipotent (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ') p hp.isUnit
  -- The two projections send a vector to its class, and `Z(λ)(E)` acts on classes through `ρ`.
  have hpr v : _ = Coinvariants.mk _ v :=
    ρ.jacquetMk_apply ((unipotent E l).subgroupOf (parabolic E l)) φ v
  have hpr' f : _ = Coinvariants.mk _ f :=
    jacquetMk_apply (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual
      ((unipotent E l.oppositeCocharacter).subgroupOf (parabolic E l.oppositeCocharacter)) φ' f
  refine ⟨B, hB, fun m hm' v f ↦ ?_, fun v f ↦ ?_⟩
  · simpa only [MonoidHom.comp_apply, toCoinvariants_mk, Subgroup.coe_subtype,
      Subgroup.coe_inclusion, φ, φ'] using hm ⟨m, hm'⟩ (Coinvariants.mk _ v) (Coinvariants.mk _ f)
  · obtain ⟨c, hc⟩ := ht v f
    refine ⟨c, fun x hx t hxt ↦ ?_⟩
    have h := congrArg₂ (fun w w' ↦ B (toCoinvariants (ρ.comp (parabolic E l).subtype) _
      (φ ⟨pointsHom E l t, pointsHom_mem_levi t⟩) w) w') (hpr v) (hpr' f)
    simp only [toCoinvariants_mk, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.coe_inclusion, φ] at h
    exact h.symm.trans (hc x hx t hxt)

end Representation
