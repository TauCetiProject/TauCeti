/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.ContractingLevel
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Topology
public import TauCeti.RepresentationTheory.Smooth.Jacquet.CasselmanPairing.Basic
public import TauCeti.Topology.Algebra.PointTopology.Dynamic.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Contraction
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.RepresentationTheory.Intertwining.Restriction
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.Length

/-!
# Casselman's pairing for the parabolic pair of a cocharacter

Let `G` be a smooth affine group over the valuation ring of a nonarchimedean local field `E` of
residue characteristic `p`, let `λ` be a cocharacter of `G`, and let `V` be an admissible
representation of `G(E)` over a field in which `p ≠ 0`, or more generally over a commutative
artinian ring in which `p` is a unit, in which case linear forms are assumed to separate the points
of the Jacquet module of `V` along `U(λ)(E)`. The cocharacter defines the opposite subgroups `P(λ)`
and `P(-λ)`, with unipotent parts `U(λ)` and `U(-λ)` and common Levi factor `Z(λ)`; if `G` is
reductive these are opposite parabolic subgroups.

There is a unique pairing between the Jacquet modules of `V` along `U(λ)(E)` and of `V^∨` along
`U(-λ)(E)` such that `⟨λ(t) v, f⟩ = f (λ(t) v)` for all `v` and `f` and all small `t` (depending on
`v` and `f`). It is nondegenerate and invariant under `Z(λ)(E)`. Uniqueness holds over noetherian
rings and does not need this assumption on the Jacquet module. The statement does not refer to a
choice of uniformizer. By uniqueness the pairing is
`Representation.IntertwiningMap.casselmanPairing` for `λ(ϖ)`, for every element `ϖ ≠ 0` of the
maximal ideal, and the corresponding identification of the Jacquet module of `V^∨` with the smooth
dual of that of `V` is `Representation.IntertwiningMap.casselmanEquiv`. Their hypotheses are
supplied by `BialgHom.isClosed_levi`, `BialgHom.pointsHom_mem_center_levi`,
`TauCeti.Cocharacter.hasCofinalContractingLevels_unipotent` and
`TauCeti.Cocharacter.tendsto_inv_pow_conj_nhds_one`.

## Main results

* `Representation.IntertwiningMap.exists_nondegenerate_pairing_of_cocharacter`,
  `Representation.IntertwiningMap.pairing_ext_of_cocharacter`: existence and uniqueness, for any
  models of the two Jacquet modules, where existence assumes that linear forms separate the points
  of the model for `V`.
* `Representation.IntertwiningMap.exists_forall_casselmanPairing_pointsHom_apply_eq`: Casselman's
  pairing for `λ(ϖ)`, where `ϖ ≠ 0` is any element of the maximal ideal, computes matrix
  coefficients at `λ(t)` for all small `t` (depending on the vector and the linear form), without
  this assumption.
* `Representation.exists_nondegenerate_jacquet_pairing`: existence for the spaces of coinvariants,
  under the same assumptions; over a field it suffices that `p ≠ 0`.
* `Representation.jacquet_pairing_ext`: uniqueness for the spaces of coinvariants.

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

/-- **Casselman's pairing for a cocharacter computes matrix coefficients at small elements.** Let
`ϖ ≠ 0` be an element of the maximal ideal, let `V` be admissible over an artinian ring in which the
residue characteristic is a unit, and let `pr` and `pr'` be models of the Jacquet modules of `V`
along `U(λ)(E)` and of `V^∨` along `U(-λ)(E)`. The value of Casselman's pairing for the central
element `λ(ϖ)` at `λ(t) (pr v)` and `pr' f` is `f (λ(t) v)` for every `t` in a power of the maximal
ideal depending on `v` and `f`. -/
theorem exists_forall_casselmanPairing_pointsHom_apply_eq [IsArtinianRing k]
    (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k)) {ϖ : 𝒪[E]} (hϖ : ϖ ∈ 𝓂[E])
    {t₀ : Eˣ} (ht₀ : algebraMap 𝒪[E] E ϖ = t₀)
    (v : V) (f : ρ.dual.smoothVectors.toSubmodule) :
    ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
      pr.casselmanPairing hsurj hker l.isClosed_levi.isClosedEmbedding_subtypeVal
        (l.pointsHom_mem_center_levi t₀) (hasCofinalContractingLevels_unipotent p hp hϖ ht₀)
        (fun _ ↦ tendsto_inv_pow_conj_nhds_one hϖ ht₀) pr' hker' hsurj'
        (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) (pr' f) =
          (f : Dual k V) (ρ (pointsHom E l t) v) := by
  obtain ⟨K, r, hr, hKr, hKc, hK, hKU⟩ :=
    HopfAlgebra.exists_openSubgroup_eq_map_congruenceSubgroup p
    (inter_mem ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem _))
      ((IsSmooth.isOpen_stabilizer (ρ := ρ.smoothDual) f).mem_nhds (one_mem _)))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have : SeparatelyContinuousMul K := K.toSubgroup.toSubmonoid.separatelyContinuousMul
  have hKl := isContractingLevel_map_congruenceSubgroup (H := H) (l := l) hϖ ht₀ hr
  rw [← hKr] at hKl
  obtain ⟨c, hc⟩ := pr.exists_forall_mem_center_casselmanPairing_apply_eq hsurj hker
    l.isClosed_levi.isClosedEmbedding_subtypeVal (l.pointsHom_mem_center_levi t₀)
    (hasCofinalContractingLevels_unipotent p hp hϖ ht₀)
    (fun _ ↦ tendsto_inv_pow_conj_nhds_one hϖ ht₀) pr' hker' hsurj' K hKc
    (hK.hasUnitProOrder hp) hKl
  -- Every element of a high enough power of the maximal ideal is divisible by `ϖ ^ c`.
  have hϖ₀ : ϖ ≠ 0 := by
    rintro rfl
    exact t₀.ne_zero (ht₀.symm.trans (map_zero _))
  have := isArtinianRing_quotient_span_singleton 𝒪[E] (pow_ne_zero c hϖ₀)
  obtain ⟨n, hn⟩ :=
    IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient (Ideal.span {ϖ ^ c})
  refine ⟨n, fun x hx t hxt ↦ ?_⟩
  -- Write `x = ϖ ^ c * y`; then `λ(t) = λ(ϖ) ^ c * λ(y)`, and `λ(y)⁻¹` maps `K ∩ U(-λ)` to `K`.
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 (hn hx)
  let s : Eˣ := (t₀ ^ c)⁻¹ * t
  have hs : algebraMap 𝒪[E] E y = s := by
    simp [s, ← hxt, ht₀]
  have hts : (⟨pointsHom E l t₀, pointsHom_mem_levi t₀⟩ : levi E l) ^ c *
      ⟨pointsHom E l s, pointsHom_mem_levi s⟩ = ⟨pointsHom E l t, pointsHom_mem_levi t⟩ :=
    Subtype.ext (by simp [s])
  have h := hc ⟨pointsHom E l s, pointsHom_mem_levi s⟩
    (l.pointsHom_mem_center_levi s)
    (fun n hn ↦ by
      rw [hKr] at hn
      rw [← OpenSubgroup.mem_toSubgroup, hKr]
      exact (inv_conj_mem_map_congruenceSubgroup_inf_unipotent_oppositeCocharacter_self
        (IsFractionRing.injective 𝒪[E] E) hs hn).1)
    v (fun u hu ↦ (hKU hu).1) f (fun u hu ↦ (hKU hu).2)
  rwa [hts] at h

include hsurj hker hsurj' hker' in
/-- **Casselman's pairing for the parabolic pair of a cocharacter.** Let `V` be admissible over an
artinian ring in which the residue characteristic is a unit. Let `W` and `W'` be models of the
Jacquet modules of `V` along `U(λ)(E)` and of `V^∨` along `U(-λ)(E)`, and let linear forms separate
the points of `W`, as they do when `W` is projective. There is a nondegenerate pairing between them,
invariant under `Z(λ)(E)`, whose value at `λ(t) (pr v)` and `pr' f` is `f (λ(t) v)` for every `t` in
a power of the maximal ideal depending on `v` and `f`. -/
theorem exists_nondegenerate_pairing_of_cocharacter [IsArtinianRing k]
    (hW : Function.Injective (Dual.eval k W)) (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k)) :
    ∃ B : W →ₗ[k] W' →ₗ[k] k, B.Nondegenerate ∧ (∀ m w w', B (J m w) (J' m w') = B w w') ∧
      ∀ v (f : ρ.dual.smoothVectors.toSubmodule), ∃ c : ℕ,
        ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
          B (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) (pr' f) =
            (f : Dual k V) (ρ (pointsHom E l t) v) := by
  obtain ⟨ϖ, t₀, hϖ, ht₀⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[E] E
  have hφ : IsClosedEmbedding (levi E l).subtype := l.isClosed_levi.isClosedEmbedding_subtypeVal
  have hϖm : ϖ ∈ 𝓂[E] := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  have hl := hasCofinalContractingLevels_unipotent (A := k) (l := l) p hp hϖm ht₀
  have ha := l.pointsHom_mem_center_levi t₀
  have hN' : ∀ n ∈ unipotent E l.oppositeCocharacter, _ := fun _ ↦
    tendsto_inv_pow_conj_nhds_one hϖm ht₀
  exact ⟨pr.casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj',
    pr.nondegenerate_casselmanPairing hsurj hker hφ ha hl hN' pr' hker' hsurj' hW,
    pr.casselmanPairing_map_map hsurj hker hφ ha hl hN' pr' hker' hsurj',
    pr.exists_forall_casselmanPairing_pointsHom_apply_eq hsurj hker pr' hsurj' hker' p hp hϖm
      ht₀⟩

include hsurj in
/-- **Uniqueness of Casselman's pairing.** Let `V` be admissible over a noetherian ring in which the
residue characteristic is a unit, and let `pr : V → W` be a surjection that kills the vectors
`n v - v` with `n` in `U(λ)(E)` and intertwines the actions of `Z(λ)(E)`. Two pairings of `W` with a
module `W'` are equal if they agree at `λ(t) (pr v)` and `w'` for every `t` in a power of the
maximal ideal depending on `v` and `w'`. -/
theorem pairing_ext_of_cocharacter [IsNoetherianRing k]
    (hN : Coinvariants.ker (ρ.comp (unipotent E l).subtype) ≤ LinearMap.ker pr.toLinearMap)
    (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k))
    {B B' : W →ₗ[k] W' →ₗ[k] k}
    (h : ∀ v w', ∃ c : ℕ,
      ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
        B (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) w' =
          B' (J ⟨pointsHom E l t, pointsHom_mem_levi t⟩ (pr v)) w') : B = B' := by
  obtain ⟨ϖ, t₀, hϖ, ht₀⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[E] E
  have hϖm : ϖ ∈ 𝓂[E] := (IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit
  have hl := hasCofinalContractingLevels_unipotent (A := k) (l := l) p hp hϖm ht₀
  refine LinearMap.flip_inj (LinearMap.ext fun w' ↦ ?_)
  refine pr.dual_ext_of_eventually_apply_eq hsurj hN (l.pointsHom_mem_center_levi t₀) hl
    fun v ↦ ?_
  obtain ⟨c, hc⟩ := h v w'
  filter_upwards [eventually_ge_atTop c] with n hn
  have hpow : (⟨pointsHom E l t₀, pointsHom_mem_levi t₀⟩ : levi E l) ^ n =
      ⟨pointsHom E l (t₀ ^ n), pointsHom_mem_levi (t₀ ^ n)⟩ := Subtype.ext (by simp)
  rw [hpow]
  exact hc (ϖ ^ n) (Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow hϖm n)) (t₀ ^ n) (by simp [ht₀])

end IntertwiningMap

/-- **Casselman's pairing** on the spaces of coinvariants. Let `V` be admissible over an artinian
ring in which the residue characteristic is a unit, and let linear forms separate the points of the
Jacquet module of `V` along `U(λ)(E)`. Over a field these conditions say that the residue
characteristic is nonzero in it, by `Module.eval_apply_injective`. There is a nondegenerate pairing
between this Jacquet module and that of `V^∨` along `U(-λ)(E)`, invariant under `Z(λ)(E)`, whose
value at the classes of `λ(t) v` and `f` is `f (λ(t) v)` for every `t` in a power of the maximal
ideal depending on `v` and `f`. -/
theorem exists_nondegenerate_jacquet_pairing [IsArtinianRing k]
    (ρ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) V) [IsAdmissible ρ]
    (l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E])
    (hW : Function.Injective (Dual.eval k (Coinvariants ((ρ.comp (parabolic E l).subtype).comp
      ((unipotent E l).subgroupOf (parabolic E l)).subtype))))
    (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k)) :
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
  -- The composites of `φ` and `φ'` with the inclusions of the two parabolic subgroups are the
  -- inclusion of `Z(λ)(E)` by definition. So the two projections, which intertwine the restrictions
  -- of `ρ` and `ρ^∨` along these composites, are maps out of the restrictions to `Z(λ)(E)`.
  obtain ⟨B, hB, hm, ht⟩ := IntertwiningMap.exists_nondegenerate_pairing_of_cocharacter
    (ρ := ρ) (l := l) (ρ.jacquetMk _ φ) (ρ.jacquetMk_surjective _ φ)
    (ρ.ker_jacquetMk_subgroupOf φ unipotent_le_parabolic)
    (jacquetMk (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ')
    (jacquetMk_surjective (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual _ φ')
    (ker_jacquetMk_subgroupOf (W := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual φ'
      unipotent_le_parabolic) hW p hp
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
    -- `J m` in `hc` is the action of `φ m` on the coinvariants by definition only, so `hpr` and
    -- `hpr'` are applied to that action first instead of being rewritten in `hc`.
    have h := congrArg₂ (fun w w' ↦ B (toCoinvariants (ρ.comp (parabolic E l).subtype) _
      (φ ⟨pointsHom E l t, pointsHom_mem_levi t⟩) w) w') (hpr v) (hpr' f)
    simp only [toCoinvariants_mk, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.coe_inclusion, φ] at h
    exact h.symm.trans (hc x hx t hxt)

/-- **Uniqueness of Casselman's pairing** on the spaces of coinvariants. Let `V` be admissible over
a noetherian ring in which the residue characteristic is a unit. Two pairings of the Jacquet module
of `V` along `U(λ)(E)` with a module `W'`, for instance the Jacquet module of `V^∨` along
`U(-λ)(E)`, are equal if they agree at the class of `λ(t) v` and `w'` for every `t` in a power of
the maximal ideal depending on `v` and `w'`. -/
theorem jacquet_pairing_ext [IsNoetherianRing k] {W' : Type*} [AddCommGroup W'] [Module k W']
    (ρ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) V) [IsAdmissible ρ]
    (l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]) (p : ℕ) [CharP 𝓀[E] p] (hp : IsUnit (p : k))
    {B B' : Coinvariants ((ρ.comp (parabolic E l).subtype).comp
      ((unipotent E l).subgroupOf (parabolic E l)).subtype) →ₗ[k] W' →ₗ[k] k}
    (h : ∀ v w', ∃ c : ℕ, ∀ x ∈ 𝓂[E] ^ c, ∀ t : Eˣ, algebraMap 𝒪[E] E x = t →
      B (Coinvariants.mk _ (ρ (pointsHom E l t) v)) w' =
        B' (Coinvariants.mk _ (ρ (pointsHom E l t) v)) w') : B = B' := by
  let φ : levi E l →* parabolic E l := Subgroup.inclusion levi_le_parabolic
  -- As in `exists_nondegenerate_jacquet_pairing`, the composite of `φ` with the inclusion of
  -- `P(λ)(E)` is the inclusion of `Z(λ)(E)` by definition.
  refine IntertwiningMap.pairing_ext_of_cocharacter (ρ := ρ) (l := l) (ρ.jacquetMk _ φ)
    (ρ.jacquetMk_surjective _ φ) (ρ.ker_jacquetMk_subgroupOf φ unipotent_le_parabolic).ge p hp
    fun v w' ↦ (h v w').imp fun c hc x hx t hxt ↦ ?_
  have hpr := ((ρ.jacquetMk ((unipotent E l).subgroupOf (parabolic E l)) φ).apply_map_apply
    ⟨pointsHom E l t, pointsHom_mem_levi t⟩ v).symm.trans (ρ.jacquetMk_apply _ φ _)
  exact (congrArg (B · w') hpr).trans ((hc x hx t hxt).trans (congrArg (B' · w') hpr).symm)

end Representation
