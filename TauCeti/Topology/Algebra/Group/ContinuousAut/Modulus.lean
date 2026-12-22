/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Ratio
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Group.SmoothCharacter

/-!
# The modulus of an automorphism of a locally profinite group

Let `N` be a topological group with a compact open subgroup, for instance a locally profinite
group. Any two compact open subgroups of `N` are commensurable, so a continuous automorphism `φ`
has a *modulus*, the positive rational number `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]`, which does not
depend on the compact open subgroup `U`. The modulus is multiplicative in `φ`. This file
constructs it as a homomorphism `TauCeti.ContinuousAut.modulus : ContinuousAut N →* ℚ≥0ˣ`.

If a topological group `M` acts on `N` by automorphisms and the action `M × N → N` is continuous,
then an open subgroup of `M` stabilizes `U`, so the modulus is a smooth character of `M`.

For a subgroup `N` of a topological group `G`, the case of interest is the action of the normalizer
of `N` by conjugation. This gives the conjugation modulus `Subgroup.conjModulus`. When `N` is the
unipotent radical of a parabolic subgroup `P`, its restriction to `P` is the modulus character of
`P`, by which parabolic induction and Jacquet modules are normalized.

The values are in `ℚ≥0ˣ` and no measure is used. That the modulus is the factor by which `φ`
scales a Haar measure is `TauCeti.ContinuousAut.mulEquivHaarChar_eq_modulus`, in
`TauCeti.MeasureTheory.Measure.Haar.Modulus`.

## Main definitions

* `TauCeti.ContinuousAut.modulus`: the modulus of a continuous automorphism.
* `Subgroup.conjModulus`: the conjugation modulus of a subgroup `N`, on the normalizer of `N`.

## Main results

* `TauCeti.CompactOpenSubgroup.commensurable`: compact open subgroups are commensurable.
* `TauCeti.ContinuousAut.coe_modulus`: the modulus is the index ratio of `φ(U)` and `U`, for every
  compact open subgroup `U`.
* `TauCeti.ContinuousAut.coe_modulus_of_le`: it is `[φ(U) : U]` when `U ≤ φ(U)`.
* `TauCeti.ContinuousAut.modulus_eq_one_of_smul_eq`: it is `1` when `φ(U) = U`.
* `TauCeti.ContinuousAut.modulus_conj_of_mem`: it is `1` for the inner automorphism by an element
  of a compact open subgroup.
* `TauCeti.ContinuousAut.isSmoothCharacter_modulus_comp`: the modulus of a continuous action is a
  smooth character.
* `Subgroup.coe_conjModulus`, `Subgroup.coe_conjModulus_of_le`: the index formulas for the
  conjugation modulus.
* `Subgroup.isSmoothCharacter_conjModulus`: the conjugation modulus is smooth.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1995, §1.5 and Lemma 1.5.1, p. 16. The modulus here is the factor for
  `u ↦ m u m⁻¹`.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335
  (2006), §3.3, p. 29, which uses the inverse character.
-/

public section

open scoped NNRat Pointwise

namespace TauCeti

/-- Any two compact open subgroups are commensurable. -/
theorem CompactOpenSubgroup.commensurable {N : Type*} [Group N] [TopologicalSpace N]
    [SeparatelyContinuousMul N] (U V : CompactOpenSubgroup N) :
    U.toSubgroup.Commensurable V.toSubgroup :=
  .of_isCompact_of_isOpen U.isCompact U.isOpen V.isCompact V.isOpen

namespace ContinuousAut

variable {N : Type*} [Group N] [TopologicalSpace N] [SeparatelyContinuousMul N]

section Modulus

variable [Nonempty (CompactOpenSubgroup N)]

/-- The modulus of a continuous automorphism `φ` of a group with a compact open subgroup: the
positive rational number `[φ(U) : φ(U) ∩ U] / [U : φ(U) ∩ U]` for any compact open subgroup `U`.
The formula, for every `U`, is `TauCeti.ContinuousAut.coe_modulus`. -/
noncomputable def modulus : ContinuousAut N →* ℚ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun φ := (φ • Classical.arbitrary (CompactOpenSubgroup N)).toSubgroup.indexRatio
        (Classical.arbitrary (CompactOpenSubgroup N)).toSubgroup
      map_one' := by rw [one_smul, Subgroup.indexRatio_self]
      map_mul' φ ψ := by
        let U := Classical.arbitrary (CompactOpenSubgroup N)
        have h : (φ • ψ • U).toSubgroup.indexRatio (φ • U).toSubgroup =
            (ψ • U).toSubgroup.indexRatio U.toSubgroup := by
          rw [smul_compactOpenSubgroup_toSubgroup φ, smul_compactOpenSubgroup_toSubgroup φ,
            Subgroup.indexRatio_map_map_of_injective _ _ φ.injective]
        rw [mul_smul, ← ((φ • ψ • U).commensurable (φ • U)).indexRatio_mul_indexRatio
          ((φ • U).commensurable U), h, mul_comm] }

/-- The modulus of `φ` is the index ratio of `φ(U)` and `U`, for every compact open subgroup
`U`. -/
theorem coe_modulus (φ : ContinuousAut N) (U : CompactOpenSubgroup N) :
    (modulus φ : ℚ≥0) = (φ • U).toSubgroup.indexRatio U.toSubgroup := by
  simp only [modulus, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
    smul_compactOpenSubgroup_toSubgroup]
  exact (CompactOpenSubgroup.commensurable _ U).indexRatio_map_self_eq φ.injective

/-- If `U ≤ φ(U)` for a compact open subgroup `U`, then the modulus of `φ` is the index of `U` in
`φ(U)`. -/
theorem coe_modulus_of_le {φ : ContinuousAut N} {U : CompactOpenSubgroup N} (h : U ≤ φ • U) :
    (modulus φ : ℚ≥0) = U.toSubgroup.relIndex (φ • U).toSubgroup := by
  rw [coe_modulus φ U, Subgroup.indexRatio_of_le h]

/-- An automorphism that maps a compact open subgroup onto itself has modulus `1`. -/
theorem modulus_eq_one_of_smul_eq {φ : ContinuousAut N} {U : CompactOpenSubgroup N}
    (h : φ • U = U) : modulus φ = 1 := by
  rw [Units.ext_iff, coe_modulus φ U, h, Subgroup.indexRatio_self, Units.val_one]

/-- The inner automorphism by an element of a compact open subgroup has modulus `1`. -/
theorem modulus_conj_of_mem {g : N} {U : CompactOpenSubgroup N} (hg : g ∈ U) :
    modulus (conj g) = 1 :=
  modulus_eq_one_of_smul_eq (conj_smul_compactOpenSubgroup_eq_self_of_mem hg)

/-- If a topological group `M` acts on `N` by automorphisms and the action `M × N → N` is
continuous, then the modulus is a smooth character of `M`. -/
theorem isSmoothCharacter_modulus_comp {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] (f : M →* ContinuousAut N)
    (hf : Continuous fun p : M × N ↦ f p.1 p.2) : IsSmoothCharacter (modulus.comp f) := by
  obtain ⟨U⟩ := ‹Nonempty (CompactOpenSubgroup N)›
  let _ : MulAction M N := MulAction.compHom N f
  have hsmul (m : M) (x : N) : m • x = f m x := smul_def N (f m) x
  have : ContinuousSMul M N := ⟨by simpa only [hsmul] using hf⟩
  refine isSmoothCharacter_iff.2 (Subgroup.isOpen_mono (fun m hm ↦ ?_)
    (U.isCompact.isOpen_stabilizer_of_continuousSMul (G := M) U.isOpen))
  refine modulus_eq_one_of_smul_eq (U := U) (SetLike.coe_injective ?_)
  rw [coe_smul_compactOpenSubgroup]
  exact (Set.image_congr fun x _ ↦ (hsmul m x).symm).trans
    (MulAction.mem_stabilizer_iff.1 hm)

end Modulus

end ContinuousAut

end TauCeti

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul G] (N : Subgroup G)

/-- The image in `G` of the conjugate of a compact open subgroup of `N` is the conjugate of the
image. -/
theorem map_subtype_normalizerConj_smul (g : normalizer (N : Set G)) (U : CompactOpenSubgroup N) :
    (N.normalizerConj g • U : CompactOpenSubgroup N).toSubgroup.map N.subtype =
      (U.toSubgroup.map N.subtype).map (MulAut.conj (g : G)).toMonoidHom := by
  rw [ContinuousAut.smul_compactOpenSubgroup_toSubgroup, map_map, map_map]
  congr 1
  ext u
  exact N.coe_normalizerConj_apply g u

variable [Nonempty (CompactOpenSubgroup N)]

/-- The conjugation modulus of a subgroup `N` with a compact open subgroup: the character of the
normalizer of `N` that sends `g` to the modulus of the automorphism `u ↦ g u g⁻¹` of `N`. -/
noncomputable def conjModulus : normalizer (N : Set G) →* ℚ≥0ˣ :=
  ContinuousAut.modulus.comp
    { toFun := N.normalizerConj
      map_one' := N.normalizerConj_one
      map_mul' := N.normalizerConj_mul }

/-- The conjugation modulus at `g` is the modulus of the automorphism `u ↦ g u g⁻¹` of `N`. -/
theorem conjModulus_apply (g : normalizer (N : Set G)) :
    N.conjModulus g = ContinuousAut.modulus (N.normalizerConj g) :=
  (rfl)

/-- For a compact open subgroup `U` of `N`, the conjugation modulus of `N` at `g` is
`[gUg⁻¹ : gUg⁻¹ ∩ U] / [U : gUg⁻¹ ∩ U]`, the indices being those of subgroups of `G`. -/
theorem coe_conjModulus (g : normalizer (N : Set G)) (U : CompactOpenSubgroup N) :
    (N.conjModulus g : ℚ≥0) =
      ((U.toSubgroup.map N.subtype).map (MulAut.conj (g : G)).toMonoidHom).indexRatio
        (U.toSubgroup.map N.subtype) := by
  rw [conjModulus_apply, ContinuousAut.coe_modulus _ U, ← map_subtype_normalizerConj_smul,
    indexRatio_map_map_of_injective _ _ N.subtype_injective]

/-- If `U ≤ gUg⁻¹` for a compact open subgroup `U` of `N`, then the conjugation modulus of `N` at
`g` is the index `[gUg⁻¹ : U]`. -/
theorem coe_conjModulus_of_le {g : normalizer (N : Set G)} {U : CompactOpenSubgroup N}
    (h : U.toSubgroup.map N.subtype ≤
      (U.toSubgroup.map N.subtype).map (MulAut.conj (g : G)).toMonoidHom) :
    (N.conjModulus g : ℚ≥0) = (U.toSubgroup.map N.subtype).relIndex
      ((U.toSubgroup.map N.subtype).map (MulAut.conj (g : G)).toMonoidHom) := by
  rw [coe_conjModulus N g U, indexRatio_of_le h]

/-- The conjugation modulus of `N` is trivial on every compact open subgroup of `N`. So it is
trivial on `N` when `N` is a union of compact open subgroups. -/
theorem conjModulus_of_mem {u : N} {U : CompactOpenSubgroup N} (hu : u ∈ U) :
    N.conjModulus ⟨u, le_normalizer u.property⟩ = 1 := by
  have h : N.normalizerConj ⟨u, le_normalizer u.property⟩ = ContinuousAut.conj u :=
    ContinuousMulEquiv.ext fun v ↦ Subtype.ext (by simp)
  rw [conjModulus_apply, h, ContinuousAut.modulus_conj_of_mem hu]

end SeparatelyContinuousMul

/-- The conjugation modulus of a subgroup of a topological group is a smooth character of the
normalizer. -/
theorem isSmoothCharacter_conjModulus [IsTopologicalGroup G] (N : Subgroup G)
    [Nonempty (CompactOpenSubgroup N)] : IsSmoothCharacter N.conjModulus := by
  refine ContinuousAut.isSmoothCharacter_modulus_comp _ (continuous_induced_rng.2 ?_)
  have h : Continuous fun p : normalizer (N : Set G) × N ↦ (p.1 : G) * p.2 * (p.1 : G)⁻¹ := by
    fun_prop
  exact h.congr fun p ↦ (N.coe_normalizerConj_apply p.1 p.2).symm

end Subgroup
