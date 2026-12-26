/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Group.Compact.CharacterEmbedding

/-!
# The tame character of a group acting on a valued field

Let a group `G` act on a field `L` with a valuation `v`, such that `G` preserves `v` and acts
trivially on the residue field `l`. Then `(g, x) ↦ g x / x` modulo the maximal ideal is a pairing
of `G` with the value group `Γ` of `v`, with values in `lˣ`. No uniformizer is needed, so the
value group can be divisible. The kernel of `G → Hom(Γ, lˣ)` consists of the `g` that act trivially
on leading terms, that is, on `Lˣ` modulo the units congruent to `1`.

If `G` is compact and its action is continuous, the values are roots of unity, and the quotient of
`G` by the kernel is a closed subgroup of the group of characters of `Γ / Γ_K`, for each field `K`
of invariants.

## Main definitions

* `Valuation.tameCharacter`: the homomorphism `G →* (v.valueGroup →* lˣ)`.

## Main results

* `Valuation.mem_ker_tameCharacter_iff`: the kernel is the subgroup that acts trivially on leading
  terms.
* `Valuation.tameCharacter_apply_eq_one_of_mem_valueGroup_comap`: the characters are trivial on the
  values of a field of invariants.
* `Valuation.exists_isClosedEmbedding_tameCharacter`: for a compact group, the closed embedding
  into the characters of `Γ / Γ_K` with values in the roots of unity of `l`.
* `Valuation.exists_isClosedEmbedding_tameCharacter_of_isSepClosed`: the same with values in the
  roots of unity of a separably closed subfield of `l`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 21.16.
-/

public section

open IsLocalRing Topology Filter

namespace Valuation

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
  [Group G] [MulSemiringAction G L]

private theorem map_smul_div_le_one (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) (x : L) :
    v (g • x / x) ≤ 1 := by
  rw [map_div₀, hv]
  exact div_self_le_one _

private theorem smul_div_mem (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) (x : L) :
    g • x / x ∈ v.valuationSubring :=
  (v.mem_valuationSubring_iff _).mpr (map_smul_div_le_one v hv g x)

private theorem residue_eq_one_iff {y : L} (h : y ∈ v.valuationSubring) :
    residue v.valuationSubring ⟨y, h⟩ = 1 ↔ v (y - 1) < 1 := by
  rw [← map_one (residue v.valuationSubring)]
  exact v.residue_eq_residue_iff_sub_lt_one

/-- The map `x ↦ g x / x` from `Lˣ` to the units of the valuation ring. -/
private noncomputable def smulDiv (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) :
    Lˣ →* v.valuationSubring.unitGroup :=
  (Units.map (MulSemiringAction.toRingHom G L g : L →* L) / MonoidHom.id Lˣ).codRestrict _
    fun x ↦ by
      refine v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mp ?_
      simp [hv]

private theorem coe_smulDiv (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) (x : Lˣ) :
    ((smulDiv v hv g x : Lˣ) : L) = g • (x : L) / x := by
  -- `codRestrict` and the quotient of the two homomorphisms unfold at `x`;
  -- `simp` does not pass `codRestrict`.
  change g • (x : L) * ((x⁻¹ : Lˣ) : L) = g • (x : L) / x
  rw [Units.val_inv_eq_inv_val, div_eq_mul_inv]

private theorem coe_unitGroupToResidueFieldUnits_smulDiv
    (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) (x : Lˣ)
    (h : g • (x : L) / x ∈ v.valuationSubring) :
    (v.valuationSubring.unitGroupToResidueFieldUnits (smulDiv v hv g x) :
      ResidueField v.valuationSubring) = residue _ ⟨g • (x : L) / x, h⟩ := by
  rw [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply]
  refine congrArg (residue v.valuationSubring) (Subtype.ext ?_)
  rw [ValuationSubring.coe_unitGroupMulEquiv_apply, coe_smulDiv]

private theorem ker_unitsToValueGroup_le (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) (g : G) :
    v.unitsToValueGroup.ker ≤
      (v.valuationSubring.unitGroupToResidueFieldUnits.comp (smulDiv v hv g)).ker := by
  intro x hx
  have hx1 : v (x : L) = 1 := (v.coe_unitsToValueGroup x).symm.trans <| by
    rw [MonoidHom.mem_ker.mp hx, OneMemClass.coe_one, Units.val_one]
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Units.ext_iff, Units.val_one,
    coe_unitGroupToResidueFieldUnits_smulDiv v hv g x (smul_div_mem v hv g x), residue_eq_one_iff,
    div_sub_one x.ne_zero, map_div₀, hx1, div_one]
  exact hres g x hx1.le

/-- The character of the value group that `g` defines. -/
private noncomputable def tameCharacterAux (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) (g : G) :
    v.valueGroup →* (ResidueField v.valuationSubring)ˣ :=
  v.unitsToValueGroup.liftOfSurjective v.unitsToValueGroup_surjective
    ⟨_, ker_unitsToValueGroup_le v hv hres g⟩

private theorem coe_tameCharacterAux (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) (g : G) (x : Lˣ)
    (h : g • (x : L) / x ∈ v.valuationSubring) :
    (tameCharacterAux v hv hres g (v.unitsToValueGroup x) : ResidueField v.valuationSubring) =
      residue _ ⟨g • (x : L) / x, h⟩ := by
  rw [← coe_unitGroupToResidueFieldUnits_smulDiv v hv g x h]
  exact congrArg Units.val (v.unitsToValueGroup.liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv v.unitsToValueGroup_surjective)
    ⟨_, ker_unitsToValueGroup_le v hv hres g⟩ x)

/-- **The tame character.** Let `G` act on a field `L` such that it preserves the valuation `v` and
acts trivially on the residue field. The tame character sends `g` to the character of the value
group of `v` that maps `v x` to the residue class of `g x / x`
(`Valuation.coe_tameCharacter_apply`). -/
noncomputable def tameCharacter (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) :
    G →* v.valueGroup →* (ResidueField v.valuationSubring)ˣ :=
  MonoidHom.mk' (tameCharacterAux v hv hres) fun g h ↦ by
    refine MonoidHom.ext fun γ ↦ Units.ext ?_
    obtain ⟨x, rfl⟩ := v.unitsToValueGroup_surjective γ
    rw [mul_apply, Units.val_mul,
      coe_tameCharacterAux v hv hres (g * h) x (smul_div_mem v hv _ _),
      coe_tameCharacterAux v hv hres g x (smul_div_mem v hv _ _),
      coe_tameCharacterAux v hv hres h x (smul_div_mem v hv _ _), ← map_mul]
    refine v.residue_eq_residue_iff_sub_lt_one.mpr ?_
    -- `g h x / x - (g x / x) (h x / x) = (g x / x) (g u - u)` for the unit `u = h x / x`.
    have hgx : g • (x : L) ≠ 0 := (smul_ne_zero_iff_ne g).mpr x.ne_zero
    have key : (g * h) • (x : L) / x - g • (x : L) / x * (h • (x : L) / x) =
        g • (x : L) / x * (g • (h • (x : L) / x) - h • (x : L) / x) := by
      rw [smul_div₀', mul_smul, mul_sub, mul_comm (g • (x : L) / x) (_ / g • (x : L)),
        div_mul_div_cancel₀ hgx]
    simp only [MulMemClass.coe_mul]
    rw [key, map_mul]
    exact (mul_le_of_le_one_left zero_le (map_smul_div_le_one v hv g x)).trans_lt
      (hres g _ (map_smul_div_le_one v hv h x))

variable {v} (hv : ∀ (g : G) (x : L), v (g • x) = v x)
  (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1)

/-- The value of the tame character of `g` at `γ = v x` is the residue class of `g x / x`. -/
theorem coe_tameCharacter_apply (g : G) {x : L} {γ : v.valueGroup}
    (hγ : ((γ : Γ₀ˣ) : Γ₀) = v x) (h : g • x / x ∈ v.valuationSubring) :
    (v.tameCharacter hv hres g γ : ResidueField v.valuationSubring) =
      residue v.valuationSubring ⟨g • x / x, h⟩ := by
  have hx : x ≠ 0 := fun h0 ↦
    (γ : Γ₀ˣ).ne_zero (hγ.trans (by rw [h0, map_zero]))
  obtain rfl : v.unitsToValueGroup (Units.mk0 x hx) = γ :=
    Subtype.ext (Units.ext ((v.coe_unitsToValueGroup _).trans hγ.symm))
  exact coe_tameCharacterAux v hv hres g (Units.mk0 x hx) h

/-- The tame character of `g` is trivial at `v x` exactly when `g` fixes the leading term
of `x`. -/
theorem tameCharacter_apply_eq_one_iff (g : G) {x : L} {γ : v.valueGroup}
    (hγ : ((γ : Γ₀ˣ) : Γ₀) = v x) :
    v.tameCharacter hv hres g γ = 1 ↔ v (g • x / x - 1) < 1 := by
  rw [Units.ext_iff, coe_tameCharacter_apply hv hres g hγ (smul_div_mem v hv g x), Units.val_one,
    residue_eq_one_iff]

/-- The kernel of the tame character consists of the elements that act trivially on leading terms.
In particular, these elements form a normal subgroup with a commutative quotient. -/
theorem mem_ker_tameCharacter_iff {g : G} :
    g ∈ (v.tameCharacter hv hres).ker ↔ ∀ x : L, x ≠ 0 → v (g • x / x - 1) < 1 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ MonoidHom.ext fun γ ↦ ?_⟩
  · have h1 : v.tameCharacter hv hres g (v.unitsToValueGroup (Units.mk0 x hx)) = 1 := by
      rw [h, one_apply]
    exact (tameCharacter_apply_eq_one_iff hv hres g (x := x)
      (γ := v.unitsToValueGroup (Units.mk0 x hx))
      (v.coe_unitsToValueGroup _)).mp h1
  · obtain ⟨x, rfl⟩ := v.unitsToValueGroup_surjective γ
    exact (tameCharacter_apply_eq_one_iff hv hres g (x := (x : L))
      (v.coe_unitsToValueGroup x)).mpr (h x x.ne_zero)

/-- The tame character is trivial on the values of a field `K` that `G` fixes. -/
theorem tameCharacter_apply_eq_one_of_mem_valueGroup_comap {K : Type*} [Field K] [Algebra K L]
    [SMulCommClass G K L] (g : G) {γ : v.valueGroup}
    (hγ : (γ : Γ₀ˣ) ∈ (v.comap (algebraMap K L)).valueGroup) :
    v.tameCharacter hv hres g γ = 1 := by
  rw [MonoidWithZeroHom.valueGroup_eq_range_unitsMap] at hγ
  obtain ⟨c, hc⟩ := hγ
  have hc0 : algebraMap K L c ≠ 0 := (map_ne_zero _).mpr c.ne_zero
  rw [tameCharacter_apply_eq_one_iff hv hres g (x := algebraMap K L c)
    (congrArg Units.val hc).symm, smul_algebraMap, div_self hc0, sub_self, map_zero]
  exact zero_lt_one

/-- If the orbit map of `x ≠ 0` is continuous at `1` for the valuation topology, then the elements
near `1` fix the leading term of `x`. -/
theorem eventually_map_smul_div_sub_one_lt_one [Valued L Γ₀] [TopologicalSpace G] {x : L}
    (hx : x ≠ 0) (hcont : ContinuousAt (fun g : G ↦ g • x) 1) :
    ∀ᶠ g in 𝓝 (1 : G), Valued.v (g • x / x - 1) < (1 : Γ₀) := by
  have hf : ContinuousAt (fun g : G ↦ g • x / x - 1) 1 :=
    (hcont.div_const x).sub continuousAt_const
  have hball : {y : L | Valued.v.restrict y < 1} ∈ 𝓝 ((1 : G) • x / x - 1) :=
    (Valued.isOpen_ball L 1).mem_nhds (by simp [hx])
  filter_upwards [hf.eventually_mem hball] with g hg
  simpa using hg

private theorem eventually_tameCharacter_apply_eq_one [TopologicalSpace G]
    (hloc : ∀ x : L, x ≠ 0 → ∀ᶠ g in 𝓝 (1 : G), v (g • x / x - 1) < 1)
    (γ : v.valueGroup) :
    ∀ᶠ g in 𝓝 (1 : G), v.tameCharacter hv hres g γ = 1 := by
  obtain ⟨x, rfl⟩ := v.unitsToValueGroup_surjective γ
  filter_upwards [hloc x x.ne_zero] with g hg
  exact (tameCharacter_apply_eq_one_iff hv hres g (x := (x : L))
    (v.coe_unitsToValueGroup x)).mpr hg

section Compact

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]

variable (K : Type*) [Field K] [Algebra K L] [SMulCommClass G K L]
  [TopologicalSpace (v.valueGroup ⧸
    (v.comap (algebraMap K L)).valueGroup.subgroupOf v.valueGroup)]
  [DiscreteTopology (v.valueGroup ⧸
    (v.comap (algebraMap K L)).valueGroup.subgroupOf v.valueGroup)]

/-- **The tame character embedding.** Let a compact group `G` act on a valued field `L` over `K`
such that it preserves the valuation, acts trivially on the residue field `l`, and for each
`x ≠ 0` the elements near `1` fix the leading term of `x`. Then the tame character has values in
the roots of unity of `l`, and it is a closed embedding of the quotient of `G` by the elements that
act trivially on leading terms into the group of characters of `Γ_L / Γ_K`, with the topology of
pointwise convergence. -/
theorem exists_isClosedEmbedding_tameCharacter
    [TopologicalSpace (CommGroup.torsion (ResidueField v.valuationSubring)ˣ)]
    [DiscreteTopology (CommGroup.torsion (ResidueField v.valuationSubring)ˣ)]
    (hloc : ∀ x : L, x ≠ 0 → ∀ᶠ g in 𝓝 (1 : G), v (g • x / x - 1) < 1) :
    ∃ φ : G ⧸ (v.tameCharacter hv hres).ker →*
        ((v.valueGroup ⧸
          (v.comap (algebraMap K L)).valueGroup.subgroupOf v.valueGroup) →ₜ*
          CommGroup.torsion (ResidueField v.valuationSubring)ˣ),
      (∀ (g : G) (γ : v.valueGroup),
        (φ g γ : (ResidueField v.valuationSubring)ˣ) = v.tameCharacter hv hres g γ) ∧
      IsClosedEmbedding φ :=
  MonoidHom.exists_isClosedEmbedding_of_eventually_eq_one _
    (eventually_tameCharacter_apply_eq_one hv hres hloc) _
    (fun g _ hγ ↦ tameCharacter_apply_eq_one_of_mem_valueGroup_comap hv hres g
      (Subgroup.mem_subgroupOf.mp hγ))
    (CommGroup.torsion _).subtype Subtype.val_injective (Subgroup.range_subtype _).ge

/-- **The tame character embedding over a separably closed residue field.** In
`Valuation.exists_isClosedEmbedding_tameCharacter`, let `k` be a separably closed subfield of
the residue field `l`, for example the residue field of `K`. Then the characters have values in the
roots of unity of `k`. -/
theorem exists_isClosedEmbedding_tameCharacter_of_isSepClosed (k : Type*) [Field k] [IsSepClosed k]
    [Algebra k (ResidueField v.valuationSubring)]
    [TopologicalSpace (CommGroup.torsion kˣ)] [DiscreteTopology (CommGroup.torsion kˣ)]
    (hloc : ∀ x : L, x ≠ 0 → ∀ᶠ g in 𝓝 (1 : G), v (g • x / x - 1) < 1) :
    ∃ φ : G ⧸ (v.tameCharacter hv hres).ker →*
        ((v.valueGroup ⧸
          (v.comap (algebraMap K L)).valueGroup.subgroupOf v.valueGroup) →ₜ* CommGroup.torsion kˣ),
      (∀ (g : G) (γ : v.valueGroup),
        algebraMap k (ResidueField v.valuationSubring) (φ g γ : kˣ) =
          v.tameCharacter hv hres g γ) ∧
      IsClosedEmbedding φ := by
  let ι : kˣ →* (ResidueField v.valuationSubring)ˣ :=
    Units.map (algebraMap k (ResidueField v.valuationSubring) : k →* _)
  have hι : Function.Injective ι :=
    Units.map_injective (algebraMap k (ResidueField v.valuationSubring)).injective
  have hrange : CommGroup.torsion (ResidueField v.valuationSubring)ˣ ≤
      (ι.comp (CommGroup.torsion kˣ).subtype).range := by
    intro t ht
    obtain ⟨c, hc⟩ := (Units.isOfFinOrder_val.mpr ht).mem_range_algebraMap_of_isSepClosed k
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact t.ne_zero (hc.symm.trans (map_zero _))
    have hct : ι (Units.mk0 c hc0) = t := Units.ext hc
    exact ⟨⟨Units.mk0 c hc0, hι.isOfFinOrder_iff.mp (by rw [hct]; exact ht)⟩, hct⟩
  obtain ⟨φ, hφ, hemb⟩ := MonoidHom.exists_isClosedEmbedding_of_eventually_eq_one _
    (eventually_tameCharacter_apply_eq_one hv hres hloc) _
    (fun g _ hγ ↦ tameCharacter_apply_eq_one_of_mem_valueGroup_comap (K := K) hv hres g
      (Subgroup.mem_subgroupOf.mp hγ))
    (ι.comp (CommGroup.torsion kˣ).subtype) (hι.comp Subtype.val_injective) hrange
  exact ⟨φ, fun g γ ↦ congrArg Units.val (hφ g γ), hemb⟩

end Compact

end Valuation
