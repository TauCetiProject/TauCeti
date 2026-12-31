/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.Valued.WithVal
public import TauCeti.Algebra.GroupWithZero.Range
public import TauCeti.RingTheory.Valuation.Integers
public import TauCeti.RingTheory.Valuation.RingEquiv
public import TauCeti.Topology.Algebra.UniformRing

import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# Valued rings and their completions

If `O` is a ring of integers for a valuation `v` on `R`, the same algebra map identifies `O`
with the integers for the canonical valuation on `WithVal v` (`Valuation.Integers.withVal`).

Let `σ : K ≃+* K'` be a ring isomorphism carrying a valuation `v` on `K` to a valuation `w`
on `K'`, in the sense that `w (σ x) = v x`. Then `σ` is uniformly continuous for the uniform
structures that `v` and `w` define, so it extends to an isomorphism of the completions
`v.Completion ≃+* w.Completion`. This is how an automorphism of a field fixing a place acts on the
completion at that place.

The completion `q.Completion` of a field at a valuation `q` carries two descriptions of its
valuation: the completed valuation `Valued.v` of the `Valued` structure, and Mathlib's valuative
relation `UniformSpace.Completion.valuativeRel`, induced by the extension of the valuation of
`WithVal q`. They are the same valuation, so `Valued.v` is compatible with the valuative relation.
This lets results about fields with a valuative relation, such as nonarchimedean local fields, be
read through the concrete completed valuation.

The uniform-continuity and completion-transport arguments are extracted and generalized from
`IsDedekindDomain.HeightOneSpectrum.uniformContinuous_withValCongr` and
`IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr` in
`TauCeti/RingTheory/DedekindDomain/AdicValuation/Transport.lean`.

## Main definitions

* `Valuation.valuationSubringEquivWithValInteger`: identifies `v.valuationSubring` with the
  `ValuativeRel` integer ring of `WithVal v`.
* `ValuationRing.equivIntegerWithVal`: identifies a valuation domain with the integer subring in
  its fraction field equipped with the canonical valuation.

* `Valuation.Completion.congr`: the isomorphism of completions `v.Completion ≃+* w.Completion`
  extending `σ`.

## Main results

* `WithVal.uniformContinuous_congr`: the map
  `WithVal.congr v w σ : WithVal v ≃+* WithVal w` is uniformly continuous.
* `Valuation.Completion.continuous_valued`: if every value of `v` is attained, the completed
  valuation on `v.Completion` is continuous.
* `Valuation.Completion.congr_coe`: `Valuation.Completion.congr` extends `σ`.
* `Valuation.Completion.eq_congr_of_continuous`: it is the only continuous ring homomorphism
  extending `σ`.
* `Valuation.Completion.valued_congr`: it preserves the completed valuations.
* `Valuation.exists_ne_zero_le_of_dense`: if `ι : K →+* L` approximates every nonzero `r : L` to
  precision `w r`, then the values of `ι` at nonzero elements are coinitial among the nonzero
  values of `w`.
* `Valuation.hasBasis_nhds_zero_withVal`, `Valuation.hasBasis_nhds_zero_subgroups_basis`: the sets
  `{x | v x < v b}`, `b ≠ 0`, form a basis of neighbourhoods of zero for the topology of a valuation
  `v` on a division ring, stated on `WithVal v` and on the ring itself.
* `Valuation.denseRange_withValMap_of_dense`: a ring map to a valued division ring that
  approximates every element to any precision `w r` with `r ≠ 0` has dense range.
* `Valuation.isUniformInducing_withValMap`: a map of valued division rings with compatible
  valuations and coinitial values is uniformly inducing.
* `Valuation.isUniformInducing_withValMap_of_isTopologicallyNilpotent`: a map of valued division
  rings with compatible valuations is uniformly inducing if some nonzero element maps to a
  topologically nilpotent element.
* `Valuation.isTopologicallyNilpotent_of_withValMap`: a map of valued division rings with compatible
  valuations reflects topological nilpotence.
* `Valuation.IsEquiv.isEquiv_comap_completionMapRingHom`: a continuous map of valued fields with
  compatible valuations induces a map of completions compatible with the extended valuations.
* `Valuation.coe_valuationSubringEquivWithValInteger` and
  `Valuation.coe_valuationSubringEquivWithValInteger_symm`: on underlying elements,
  `Valuation.valuationSubringEquivWithValInteger` and its inverse are `WithVal.toVal v` and
  `WithVal.ofVal`.
* `Valuation.Completion.congr_refl`, `Valuation.Completion.congr_trans` and
  `Valuation.Completion.congr_symm`: functoriality.
* `Valuation.Completion.valued_eq_extension`: the completed valuation is the extension
  `Valuation.extension` of the valuation of `WithVal q`.
* `Valuation.Completion.compatible_valued`: the completed valuation is compatible with the
  valuative relation of `q.Completion`.
-/

public section

open Filter WithZeroTopology MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀

/-- A ring of integers for `v` is also a ring of integers for the canonical valuation on
`WithVal v`. -/
theorem Valuation.Integers.withVal {O R Γ₀ : Type*} [CommRing O] [CommRing R] [Algebra O R]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀} (hv : v.Integers O) :
    (Valued.v (R := WithVal v)).Integers O where
  hom_inj := WithVal.algebraMap_right_injective v hv.hom_inj
  map_le_one := hv.map_le_one
  exists_of_le_one := fun {x} hx ↦ by
    obtain ⟨a, ha⟩ := hv.exists_of_le_one (r := x.ofVal) hx
    exact ⟨a, WithVal.ofVal_injective v ha⟩

namespace Valuation

/-- Identify `v.valuationSubring` with the `ValuativeRel` integer ring of `WithVal v`. -/
noncomputable def valuationSubringEquivWithValInteger {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) :
    v.valuationSubring ≃+* (ValuativeRel.valuation (WithVal v)).integer :=
  (WithVal.equiv v).symm.restrict v.valuationSubring
    (ValuativeRel.valuation (WithVal v)).integer fun x ↦ by
      rw [Valuation.mem_valuationSubring_iff, Valuation.mem_integer_iff,
        WithVal.equiv_symm_apply]
      have h := (ValuativeRel.isEquiv (WithVal.valuation v)
        (ValuativeRel.valuation (WithVal v))).le_one_iff_le_one (x := WithVal.toVal v x)
      simpa only [WithVal.valuation_apply_eq_ofVal, WithVal.ofVal_toVal] using h

/-- On underlying elements, `Valuation.valuationSubringEquivWithValInteger` is
`WithVal.toVal v`. -/
@[simp]
theorem coe_valuationSubringEquivWithValInteger {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (x : v.valuationSubring) :
    (v.valuationSubringEquivWithValInteger x : WithVal v) = WithVal.toVal v (x : K) :=
  (RingEquiv.restrict_apply_coe _ _ _ _ x).trans (WithVal.equiv_symm_apply v x)

/-- On underlying elements, `(Valuation.valuationSubringEquivWithValInteger v).symm` is
`WithVal.ofVal`. -/
@[simp]
theorem coe_valuationSubringEquivWithValInteger_symm {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    (x : (ValuativeRel.valuation (WithVal v)).integer) :
    (v.valuationSubringEquivWithValInteger.symm x : K) = (x : WithVal v).ofVal :=
  (RingEquiv.restrict_symm_apply_coe _ _ _ _ x).trans (WithVal.equiv_apply v x)

end Valuation

namespace ValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
  (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]

variable (O) in
/-- The canonical ring isomorphism from `O` to the valuation subring `(Valued.v).integer` of
`WithVal (ValuationRing.valuation O K)`. -/
noncomputable def equivIntegerWithVal :
    O ≃+* (Valued.v : Valuation (WithVal (ValuationRing.valuation O K)) _).integer :=
  (ValuationRing.integers O K).withVal.equivInteger

@[simp]
theorem coe_equivIntegerWithVal (a : O) :
    ((equivIntegerWithVal O K a :
      (Valued.v : Valuation (WithVal (ValuationRing.valuation O K)) _).integer) :
        WithVal (ValuationRing.valuation O K)) =
      algebraMap O (WithVal (ValuationRing.valuation O K)) a :=
  (ValuationRing.integers O K).withVal.coe_equivInteger_apply a

end ValuationRing

namespace WithVal

variable {K K' : Type*} [Ring K] [Ring K'] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} {w : Valuation K' Γ₀}

/-- **A valuation-preserving isomorphism is uniformly continuous.** If `σ : K ≃+* K'` carries the
valuation `v` to `w`, then `σ` is uniformly continuous as a map `WithVal v → WithVal w`. -/
theorem uniformContinuous_congr (σ : K ≃+* K')
    (hσ : ∀ x, w (σ x) = v x) : UniformContinuous (WithVal.congr v w σ) := by
  refine uniformContinuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _)]
  intro γ _
  -- Transport a representative quotient for the target value-group radius back along `σ`.
  have hγ : (WithVal.valueGroupOrderIso₀ w γ.val) ≠ 0 := by simp
  obtain ⟨a, b, ha, hb, hab⟩ :=
    (WithVal.valueGroupOrderIso₀ w γ.val).zero_or_exists_mk.resolve_left hγ
  have hva : v (σ.symm a) ≠ 0 := by simpa [← hσ]
  have hvb : v (σ.symm b) ≠ 0 := by simpa [← hσ]
  let δ : v.ValueGroup₀ := valueGroup.mk (v : K →*₀ Γ₀) (σ.symm a) (σ.symm b) hva hvb
  have hδ : δ ≠ 0 := by simp [δ]
  let γ' : (Valued.v (R := WithVal v)).ValueGroup₀ˣ :=
    Units.mk0 ((WithVal.valueGroupOrderIso₀ v).symm δ) (by simp [hδ])
  refine ⟨γ', trivial, ?_⟩
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  apply (WithVal.strictMono_valueGroupOrderIso₀ w).lt_iff_lt.mp
  -- `Valued.v` on `WithVal w` is `WithVal.valuation w` by definition of the instance, and
  -- `rw` does not see through the instance, so restate the goal before rewriting.
  change (WithVal.valueGroupOrderIso₀ w) ((WithVal.valuation w).restrict _) < _
  rw [WithVal.valueGroupOrderIso₀_restrict, hab, Valuation.restrict_lt_iff_lt_embedding]
  have hx' := (WithVal.strictMono_valueGroupOrderIso₀ v).lt_iff_lt.mpr hx
  -- As above, for `Valued.v` on `WithVal v`.
  change (WithVal.valueGroupOrderIso₀ v) ((WithVal.valuation v).restrict x) < _ at hx'
  rw [WithVal.valueGroupOrderIso₀_restrict, Units.val_mk0, OrderMonoidIso.apply_symm_apply,
    Valuation.restrict_lt_iff_lt_embedding] at hx'
  simpa [δ, WithVal.congr_apply, hσ, Valuation.apply_symm_eq_of_apply_eq hσ] using hx'

end WithVal

section

open Topology

namespace Valuation

/-- If every nonzero `r : L` is approximated by some `ι a` with `w (ι a - r) < w r`, then every
nonzero `r` bounds the value of `ι a` from above for some nonzero `a`. This is the coinitiality
hypothesis of `Valuation.isUniformInducing_withValMap`. -/
theorem exists_ne_zero_le_of_dense {K L Λ₀ : Type*} [NonAssocSemiring K] [Ring L]
    [LinearOrderedCommMonoidWithZero Λ₀] (w : Valuation L Λ₀) (ι : K →+* L)
    (hd : ∀ r : L, r ≠ 0 → ∃ a, w (ι a - r) < w r) (r : L) (hr : r ≠ 0) :
    ∃ a, a ≠ 0 ∧ w (ι a) ≤ w r := by
  obtain ⟨a, ha⟩ := hd r hr
  refine ⟨a, ?_, (Valuation.map_eq_of_sub_lt _ ha).le⟩
  rintro rfl
  simp at ha

variable {K Γ₀ : Type*} [DivisionRing K] [LinearOrderedCommGroupWithZero Γ₀]

private theorem hasBasis_nhds_zero_of_restrict (v : Valuation K Γ₀) {F : Filter K}
    (h : F.HasBasis (fun _ ↦ True) (fun γ : v.ValueGroup₀ˣ ↦ {x | v.restrict x < γ.val})) :
    F.HasBasis (fun b : K ↦ b ≠ 0) (fun b ↦ {x | v x < v b}) := by
  refine h.to_hasBasis (fun γ _ ↦ ?_) fun b hb ↦ ?_
  · obtain ⟨b, hb⟩ := ValueGroup₀.restrict₀_surjective (v : K →*₀ Γ₀) γ.val
    rw [← Valuation.restrict_def] at hb
    refine ⟨b, fun h ↦ γ.ne_zero (by rw [← hb, h, map_zero]), fun x hx ↦ ?_⟩
    simpa only [Set.mem_ofPred_eq, ← hb, Valuation.restrict_lt_iff] using hx
  · have hb' : v.restrict b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
    refine ⟨Units.mk0 _ hb', trivial, fun x hx ↦ ?_⟩
    simpa only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] using hx

/-- The neighbourhoods of zero in `WithVal v` are cut out by the values of nonzero elements. -/
theorem hasBasis_nhds_zero_withVal (v : Valuation K Γ₀) :
    (𝓝 (0 : WithVal v)).HasBasis (fun y : WithVal v ↦ y ≠ 0)
      (fun y ↦ {x | v x.ofVal < v y.ofVal}) := by
  simpa only [← WithVal.apply_ofVal] using
    hasBasis_nhds_zero_of_restrict (Valued.v (R := WithVal v))
      (Valued.hasBasis_nhds_zero (WithVal v) Γ₀)

/-- For the topology of a valuation `v` on a division ring, the sets `{x | v x < v b}` with `b ≠ 0`
form a basis of neighbourhoods of zero. -/
theorem hasBasis_nhds_zero_subgroups_basis (v : Valuation K Γ₀) :
    (@nhds K v.subgroups_basis.topology 0).HasBasis (fun b : K ↦ b ≠ 0)
      fun b ↦ {x | v x < v b} := by
  apply hasBasis_nhds_zero_of_restrict v
  simpa only [coe_ltAddSubgroup, Units.coe_map, MonoidHom.coe_ofClass,
    ← restrict_lt_iff_lt_embedding] using v.subgroups_basis.hasBasis_nhds_zero

/-- A ring map to a valued division ring whose image approximates every element to any precision
has dense range for the valuation topologies. -/
theorem denseRange_withValMap_of_dense {K L Γ₀ Λ₀ : Type*} [Ring K] [DivisionRing L]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
    (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    DenseRange (WithVal.map v w ι) := by
  intro l
  refine (mem_closure_iff_nhds_basis ((hasBasis_nhds_zero_withVal w).nhds_of_zero l)).mpr
    fun r hr ↦ ?_
  obtain ⟨a, ha⟩ := hd l.ofVal r.ofVal ((WithVal.ofVal_eq_zero w r).not.mpr hr)
  refine ⟨_, Set.mem_range_self (WithVal.toVal v a), ?_⟩
  simpa only [Set.mem_ofPred_eq, WithVal.ofVal_sub, WithVal.map_apply, WithVal.ofVal_toVal] using ha

/-- A map of valued division rings with compatible valuations is uniformly inducing when every
nonzero value of `w` bounds the value of some nonzero element of `K` from above. -/
theorem isUniformInducing_withValMap {K L Γ₀ Λ₀ : Type*} [DivisionRing K] [DivisionRing L]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
    (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L) (h : (w.comap ι).IsEquiv v)
    (hc : ∀ r : L, r ≠ 0 → ∃ a, a ≠ 0 ∧ w (ι a) ≤ w r) :
    IsUniformInducing (WithVal.map v w ι) := by
  refine AddMonoidHom.isUniformInducing_of_isInducing (f := WithVal.map v w ι)
    (IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_)
  refine (hasBasis_nhds_zero_withVal v).ext ((hasBasis_nhds_zero_withVal w).comap _)
    (fun y hy ↦ ⟨WithVal.map v w ι y, (map_ne_zero _).mpr hy, fun x hx ↦ ?_⟩) fun r hr ↦ ?_
  · rw [Set.mem_preimage, Set.mem_ofPred_eq, WithVal.map_apply, WithVal.map_apply,
      WithVal.ofVal_toVal, WithVal.ofVal_toVal] at hx
    exact h.lt_iff_lt.mp hx
  · obtain ⟨a, ha, har⟩ := hc r.ofVal ((WithVal.ofVal_eq_zero w r).not.mpr hr)
    refine ⟨WithVal.toVal v a, (WithVal.toVal_eq_zero v a).not.mpr ha, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, WithVal.ofVal_toVal] at hx
    rw [Set.mem_preimage, Set.mem_ofPred_eq, WithVal.map_apply, WithVal.ofVal_toVal]
    exact (h.lt_iff_lt.mpr hx).trans_le har

/-- A map of valued division rings with compatible valuations is uniformly inducing as soon as some
nonzero element of `K` maps to a topologically nilpotent element of `WithVal w`. -/
theorem isUniformInducing_withValMap_of_isTopologicallyNilpotent
    {K L Γ₀ Λ₀ : Type*} [DivisionRing K] [DivisionRing L]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
    (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L) (h : (w.comap ι).IsEquiv v)
    {ϖ : K} (hϖ : ϖ ≠ 0) (hnil : IsTopologicallyNilpotent (WithVal.toVal w (ι ϖ))) :
    IsUniformInducing (WithVal.map v w ι) := by
  refine isUniformInducing_withValMap v w ι h fun r hr ↦ ?_
  have hmem : {z : WithVal w | w z.ofVal < w r} ∈ 𝓝 0 :=
    (hasBasis_nhds_zero_withVal w).mem_of_mem ((WithVal.toVal_eq_zero w r).not.mpr hr)
  obtain ⟨k, hk⟩ := hnil.exists_pow_mem_of_mem_nhds hmem
  rw [Set.mem_ofPred_eq, WithVal.ofVal_pow, WithVal.ofVal_toVal, ← map_pow] at hk
  exact ⟨ϖ ^ k, pow_ne_zero k hϖ, hk.le⟩

/-- A map of valued division rings with compatible valuations reflects topological nilpotence: if
`WithVal.map v w ι a` is topologically nilpotent in `WithVal w`, then `a` is topologically
nilpotent in `WithVal v`. -/
theorem isTopologicallyNilpotent_of_withValMap
    {K L Γ₀ Λ₀ : Type*} [DivisionRing K] [DivisionRing L]
    [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
    (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L) (h : (w.comap ι).IsEquiv v)
    {a : WithVal v} (ha : IsTopologicallyNilpotent (WithVal.map v w ι a)) :
    IsTopologicallyNilpotent a := by
  rcases eq_or_ne a.ofVal 0 with ha0 | ha0
  · rw [(WithVal.ofVal_eq_zero v a).mp ha0]
    exact IsTopologicallyNilpotent.zero
  · exact (isUniformInducing_withValMap_of_isTopologicallyNilpotent v w ι h ha0
      ha).isInducing.isTopologicallyNilpotent_map_iff.mp ha

end Valuation

end

namespace Valuation.Completion

variable {K K' K'' : Type*} [Ring K] [Ring K'] [Ring K''] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation K Γ₀} {w : Valuation K' Γ₀}
  {u : Valuation K'' Γ₀}

/-- **The completed valuation is continuous.** If every value of `v` is attained, the extension of
`v` to the completion `v.Completion` is continuous. -/
theorem continuous_valued {L : Type*} [Field L] {q : Valuation L Γ₀}
    (hq : Function.Surjective q) : Continuous (Valued.v : Valuation q.Completion Γ₀) :=
  Valued.continuous_valuation_of_surjective <|
    Valued.valuedCompletion_surjective_iff.mpr (.of_comp hq)

/-- **The isomorphism of completions extending `σ`**: an isomorphism `σ : K ≃+* K'` carrying the
valuation `v` to `w` extends by continuity to
`v.Completion ≃+* w.Completion`. -/
noncomputable def congr (σ : K ≃+* K') (hσ : ∀ x, w (σ x) = v x) :
    v.Completion ≃+* w.Completion :=
  UniformSpace.Completion.mapRingEquiv (WithVal.congr v w σ)
    (WithVal.uniformContinuous_congr σ hσ).continuous
    (WithVal.uniformContinuous_congr σ.symm (Valuation.apply_symm_eq_of_apply_eq hσ)).continuous

variable {σ : K ≃+* K'} (hσ : ∀ x, w (σ x) = v x)

/-- `Valuation.Completion.congr` is the completion of `WithVal.congr v w σ`. -/
theorem congr_apply (x : v.Completion) :
    congr σ hσ x = UniformSpace.Completion.map (WithVal.congr v w σ) x :=
  UniformSpace.Completion.mapRingEquiv_apply _ _ _ x

/-- `Valuation.Completion.congr` extends `σ`. -/
@[simp]
theorem congr_coe (x : K) : congr σ hσ (x : v.Completion) = (σ x : w.Completion) := by
  rw [congr_apply, UniformSpace.Completion.map_coe (WithVal.uniformContinuous_congr σ hσ),
    WithVal.congr_apply, WithVal.ofVal_toVal]

/-- `Valuation.Completion.congr` is continuous. -/
theorem continuous_congr : Continuous (congr σ hσ) :=
  UniformSpace.Completion.continuous_mapRingEquiv _ _ _

/-- **`Valuation.Completion.congr` is the only continuous extension of `σ`.** -/
theorem eq_congr_of_continuous {f : v.Completion →+* w.Completion} (hf : Continuous f)
    (hfK : ∀ x : K, f (x : v.Completion) = (σ x : w.Completion)) :
    f = (congr σ hσ).toRingHom :=
  DFunLike.coe_injective <| UniformSpace.Completion.ext hf (continuous_congr hσ) fun x ↦ by
    rw [← WithVal.toVal_ofVal _ x]
    exact (hfK x.ofVal).trans (congr_coe hσ x.ofVal).symm

/-- `Valuation.Completion.congr` preserves the completed valuations. -/
@[simp]
theorem valued_congr {L L' : Type*} [Field L] [Field L'] {q : Valuation L Γ₀}
    {q' : Valuation L' Γ₀} (hq : Function.Surjective q) {τ : L ≃+* L'}
    (hτ : ∀ x, q' (τ x) = q x) (x : q.Completion) : Valued.v (congr τ hτ x) = Valued.v x := by
  refine congrFun (UniformSpace.Completion.ext
    ((continuous_valued (.of_comp (g := τ) (by simpa [Function.comp_def, hτ]))).comp
      (continuous_congr hτ)) (continuous_valued hq) fun y ↦ ?_) x
  rw [← WithVal.toVal_ofVal _ y, Function.comp_apply, congr_coe, Valued.valuedCompletion_apply,
    Valued.valuedCompletion_apply, WithVal.valued_toVal, hτ, WithVal.apply_ofVal]

/-- `Valuation.Completion.congr` of the identity is the identity. -/
@[simp]
theorem congr_refl : congr (RingEquiv.refl K) (fun _ ↦ rfl) = RingEquiv.refl v.Completion :=
  RingEquiv.toRingHom_injective
    (eq_congr_of_continuous (fun _ ↦ rfl) (f := RingHom.id _) continuous_id fun _ ↦ rfl).symm

/-- `Valuation.Completion.congr` is compatible with composition. -/
@[simp]
theorem congr_trans {τ : K' ≃+* K''} (hτ : ∀ y, u (τ y) = w y) :
    (congr σ hσ).trans (congr τ hτ) =
      congr (σ.trans τ) (fun x ↦ by rw [RingEquiv.trans_apply, hτ, hσ]) := by
  refine RingEquiv.toRingHom_injective <| eq_congr_of_continuous _
    ((continuous_congr hτ).comp (continuous_congr hσ)) fun x ↦ ?_
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.trans_apply]
  rw [congr_coe, congr_coe, RingEquiv.trans_apply]

/-- The inverse of `Valuation.Completion.congr` is `Valuation.Completion.congr` of the inverse. -/
@[simp]
theorem congr_symm :
    (congr σ hσ).symm = congr σ.symm (Valuation.apply_symm_eq_of_apply_eq hσ) := by
  refine RingEquiv.toRingHom_injective <| eq_congr_of_continuous _
    (UniformSpace.Completion.continuous_mapRingEquiv_symm _ _ _) fun y ↦ ?_
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_eq, congr_coe,
    RingEquiv.apply_symm_apply]

section ValuativeRel

variable {L : Type*} [Field L] (q : Valuation L Γ₀)

/-- **The completed valuation is the extended valuation.** On the completion of a field `L` at a
valuation `q`, the completed valuation `Valued.v` of the `Valued` structure is the extension
`Valuation.extension` of the valuation of `WithVal q`, which defines Mathlib's valuative relation
on `q.Completion`. -/
theorem valued_eq_extension :
    (Valued.v : Valuation q.Completion Γ₀) = (WithVal.valuation q).extension := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  -- Away from `0` both valuations are locally constant, so they agree at `x` because they agree
  -- at a nearby element of `L`.
  obtain ⟨r, hr₁, hr₂⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds <|
    Filter.inter_mem (Valued.locally_const ((Valuation.ne_zero_iff _).2 hx))
      ((WithVal.valuation q).extension_locally_const hx)
  rw [← Set.mem_ofPred_eq.mp hr₁, ← Set.mem_ofPred_eq.mp hr₂, Valuation.extension_apply_coe]
  exact (Valued.valuedCompletion_apply r).trans
    ((WithVal.apply_ofVal q r).symm.trans (WithVal.valuation_apply_eq_ofVal q r).symm)

/-- The completed valuation of `q.Completion` is compatible with its valuative relation. -/
instance compatible_valued : (Valued.v : Valuation q.Completion Γ₀).Compatible := by
  rw [valued_eq_extension]
  infer_instance

end ValuativeRel

end Valuation.Completion

namespace Valuation

open UniformSpace

-- the valuation of a completion is available for fields only
variable {K L : Type*} [Field K] [Field L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
  {v : Valuation K Γ₀} {w : Valuation L Λ₀} {ι : K →+* L}

/-- A continuous map of valued fields with compatible valuations induces a map of completions
that is compatible with the extended valuations. -/
theorem IsEquiv.isEquiv_comap_completionMapRingHom (h : (w.comap ι).IsEquiv v)
    (hι : Continuous (WithVal.map v w ι)) :
    ((Valued.v : Valuation w.Completion Λ₀).comap
      (Completion.mapRingHom (WithVal.map v w ι) hι)).IsEquiv
      (Valued.v : Valuation v.Completion Γ₀) := by
  refine Valuation.isEquiv_of_val_le_one fun z ↦ ?_
  have hS : IsClopen {z : v.Completion | Valued.v z ≤ 1} := Valued.isClopen_integer _
  have hT : IsClopen {z : w.Completion | Valued.v z ≤ 1} := Valued.isClopen_integer _
  have hc : Continuous (Completion.mapRingHom (WithVal.map v w ι) hι) := by
    rw [Completion.coe_mapRingHom]
    exact Completion.continuous_map
  have hcl : IsClosed {z : v.Completion |
      Valued.v (Completion.mapRingHom (WithVal.map v w ι) hι z) ≤ 1 ↔ Valued.v z ≤ 1} :=
    (Homeomorph.refl _).isClosed_setOfPred_iff (hT.preimage hc) hS
  refine UniformSpace.Completion.induction_on z hcl fun a ↦ ?_
  rw [Valuation.comap_apply, Completion.mapRingHom_coe hι, Valued.valuedCompletion_apply,
    Valued.valuedCompletion_apply]
  rw [WithVal.map_apply, WithVal.valued_toVal, ← WithVal.apply_ofVal, ← Valuation.comap_apply]
  exact h.le_one_iff_le_one

end Valuation
