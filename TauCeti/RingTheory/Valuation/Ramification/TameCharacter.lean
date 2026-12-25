/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Valued.ValuedField
import TauCeti.Algebra.GroupWithZero.Range

/-!
# The tame character of a group acting on a valued field

Let a group `G` act on a field `L` with a valuation `v`, such that `G` preserves `v` and acts
trivially on the residue field `l`. Then `(g, x) ↦ g x / x` modulo the maximal ideal is a pairing
of `G` with the value group `Γ` of `v`, with values in `lˣ`. No uniformizer is needed, so the
value group can be divisible. The kernel of `G → Hom(Γ, lˣ)` consists of the `g` that act trivially
on leading terms, that is, on `Lˣ` modulo the units congruent to `1`.

If `G` is compact and its action is continuous, the values are roots of unity, and the quotient of
`G` by the kernel is a closed subgroup of the group of characters of `Γ / Γ_K`, for each field `K`
of invariants. This bounds the cohomological dimension of tame inertia by the rational rank of
`Γ / Γ_K`.

## Main definitions

* `Valuation.tameCharacter`: the homomorphism `G →* (v.valueGroup →* lˣ)`.

## Main results

* `Valuation.mem_ker_tameCharacter_iff`: the kernel is the subgroup that acts trivially on leading
  terms.
* `Valuation.tameCharacter_eq_one_of_mem_valueGroup_comap`: the characters are trivial on the
  values of a field of invariants.
* `Valuation.exists_isClosedEmbedding_tameCharacter`: for a compact group, the closed embedding
  into the characters of `Γ / Γ_K` with values in the roots of unity of `l`.
* `Valuation.exists_isClosedEmbedding_tameCharacter_of_isAlgClosed`: the same with values in the
  roots of unity of an algebraically closed subfield of `l`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 21.16.
-/

public section

open IsLocalRing Topology Filter

namespace Valuation

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)
  [Group G] [MulSemiringAction G L]

private theorem residue_eq_residue_iff (a b : v.valuationSubring) :
    residue v.valuationSubring a = residue v.valuationSubring b ↔ v ((a : L) - b) < 1 := by
  rw [← sub_eq_zero, ← _root_.map_sub, residue_eq_zero_iff]
  exact (v.valuationSubring.valuation_lt_one_iff _).trans
    v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm

/-- The map `x ↦ g x / x` from `Lˣ` to the units of the valuation ring. -/
private noncomputable def smulDiv (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) :
    Lˣ →* v.valuationSubring.unitGroup :=
  (Units.map (MulSemiringAction.toRingHom G L g : L →* L) / MonoidHom.id Lˣ).codRestrict _
    fun x ↦ by
      refine v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mp ?_
      -- Unfold the quotient of the two homomorphisms at `x`.
      change v (g • (x : L) * ((x⁻¹ : Lˣ) : L)) = 1
      rw [map_mul, hv, ← map_mul, Units.mul_inv, map_one]

/-- The valuation as a homomorphism from `Lˣ` onto the value group. -/
private def toValueGroup : Lˣ →* v.valueGroup :=
  (Units.map v.toMonoidWithZeroHom.toMonoidHom).codRestrict _
    fun x ↦ MonoidWithZeroHom.mem_valueGroup _ ⟨(x : L), rfl⟩

private theorem toValueGroup_surjective : Function.Surjective (toValueGroup v) := by
  rintro ⟨γ, hγ⟩
  rw [MonoidWithZeroHom.valueGroup_eq_range_unitsMap] at hγ
  obtain ⟨x, hx⟩ := hγ
  exact ⟨x, Subtype.ext hx⟩

private theorem ker_toValueGroup_le (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) (g : G) :
    (toValueGroup v).ker ≤
      (v.valuationSubring.unitGroupToResidueFieldUnits.comp (smulDiv v hv g)).ker := by
  intro x hx
  have hx0 : toValueGroup v x = 1 := MonoidHom.mem_ker.mp hx
  have hx1 : v (x : L) = 1 := congrArg (fun γ : v.valueGroup ↦ ((γ : Γ₀ˣ) : Γ₀)) hx0
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, ← map_one (residue v.valuationSubring)]
  refine (residue_eq_residue_iff v _ 1).mpr ?_
  -- Unfold `smulDiv` at `x`.
  change v (g • (x : L) * ((x⁻¹ : Lˣ) : L) - 1) < 1
  have h : g • (x : L) * ((x⁻¹ : Lˣ) : L) - 1 = (g • (x : L) - x) * ((x⁻¹ : Lˣ) : L) := by
    rw [sub_mul, Units.mul_inv]
  rw [h, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hx1, inv_one, mul_one]
  exact hres g x hx1.le

/-- The character of the value group that `g` defines. -/
private noncomputable def tameCharacterAux (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) (g : G) :
    v.valueGroup →* (ResidueField v.valuationSubring)ˣ :=
  (toValueGroup v).liftOfSurjective (toValueGroup_surjective v)
    ⟨_, ker_toValueGroup_le v hv hres g⟩

private theorem coe_tameCharacterAux (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) (g : G) (x : Lˣ)
    (h : g • (x : L) / x ∈ v.valuationSubring) :
    (tameCharacterAux v hv hres g (toValueGroup v x) : ResidueField v.valuationSubring) =
      residue _ ⟨g • (x : L) / x, h⟩ := by
  have := (toValueGroup v).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (toValueGroup_surjective v))
    ⟨_, ker_toValueGroup_le v hv hres g⟩ x
  refine (congrArg Units.val this).trans ?_
  -- Both sides are residue classes; unfold the map from units to units of the residue field.
  change residue v.valuationSubring
    (v.valuationSubring.unitGroupMulEquiv (smulDiv v hv g x) : v.valuationSubring) = _
  refine congrArg _ (Subtype.ext ?_)
  change g • (x : L) * ((x⁻¹ : Lˣ) : L) = g • (x : L) / x
  rw [Units.val_inv_eq_inv_val, div_eq_mul_inv]

private theorem map_smul_div_le_one (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) (x : L) :
    v (g • x / x) ≤ 1 := by
  rw [map_div₀, hv]
  exact div_self_le_one _

private theorem smul_div_mem (hv : ∀ (g : G) (x : L), v (g • x) = v x) (g : G) (x : L) :
    g • x / x ∈ v.valuationSubring :=
  (v.mem_valuationSubring_iff _).mpr (map_smul_div_le_one v hv g x)

/-- **The tame character.** Let `G` act on a field `L` such that it preserves the valuation `v` and
acts trivially on the residue field. The tame character sends `g` to the character of the value
group of `v` that maps `v x` to the residue class of `g x / x`
(`Valuation.coe_tameCharacter_apply`). -/
noncomputable def tameCharacter (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (hres : ∀ (g : G) (x : L), v x ≤ 1 → v (g • x - x) < 1) :
    G →* v.valueGroup →* (ResidueField v.valuationSubring)ˣ :=
  MonoidHom.mk' (tameCharacterAux v hv hres) fun g h ↦ by
    refine MonoidHom.ext fun γ ↦ Units.ext ?_
    obtain ⟨x, rfl⟩ := toValueGroup_surjective v γ
    rw [mul_apply, Units.val_mul,
      coe_tameCharacterAux v hv hres (g * h) x (smul_div_mem v hv _ _),
      coe_tameCharacterAux v hv hres g x (smul_div_mem v hv _ _),
      coe_tameCharacterAux v hv hres h x (smul_div_mem v hv _ _), ← map_mul]
    refine (residue_eq_residue_iff v _ _).mpr ?_
    -- `g h x / x - (g x / x) (h x / x) = (g x / x) (g u - u)` for the unit `u = h x / x`.
    have hgx : g • (x : L) ≠ 0 := (smul_ne_zero_iff_ne g).mpr x.ne_zero
    have key : (g * h) • (x : L) / x - g • (x : L) / x * (h • (x : L) / x) =
        g • (x : L) / x * (g • (h • (x : L) / x) - h • (x : L) / x) := by
      rw [smul_div₀', mul_smul, mul_sub, mul_comm (g • (x : L) / x) (_ / g • (x : L)),
        div_mul_div_cancel₀ hgx]
    change v ((g * h) • (x : L) / x - g • (x : L) / x * (h • (x : L) / x)) < 1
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
  obtain rfl : toValueGroup v (Units.mk0 x hx) = γ := Subtype.ext (Units.ext hγ.symm)
  exact coe_tameCharacterAux v hv hres g (Units.mk0 x hx) h

/-- The tame character of `g` is trivial at `v x` exactly when `g` fixes the leading term
of `x`. -/
theorem tameCharacter_apply_eq_one_iff (g : G) {x : L} {γ : v.valueGroup}
    (hγ : ((γ : Γ₀ˣ) : Γ₀) = v x) :
    v.tameCharacter hv hres g γ = 1 ↔ v (g • x / x - 1) < 1 := by
  rw [Units.ext_iff, coe_tameCharacter_apply hv hres g hγ (smul_div_mem v hv g x), Units.val_one,
    ← map_one (residue v.valuationSubring)]
  exact residue_eq_residue_iff v _ 1

/-- The kernel of the tame character consists of the elements that act trivially on leading terms.
In particular, these elements form a normal subgroup with a commutative quotient. -/
theorem mem_ker_tameCharacter_iff {g : G} :
    g ∈ (v.tameCharacter hv hres).ker ↔ ∀ x : L, x ≠ 0 → v (g • x / x - 1) < 1 := by
  rw [MonoidHom.mem_ker]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ MonoidHom.ext fun γ ↦ ?_⟩
  · have h1 : v.tameCharacter hv hres g (toValueGroup v (Units.mk0 x hx)) = 1 := by
      rw [h, one_apply]
    exact (tameCharacter_apply_eq_one_iff hv hres g (x := x)
      (γ := toValueGroup v (Units.mk0 x hx)) rfl).mp h1
  · obtain ⟨x, rfl⟩ := toValueGroup_surjective v γ
    exact (tameCharacter_apply_eq_one_iff hv hres g (x := (x : L)) rfl).mpr (h x x.ne_zero)

/-- The tame character is trivial on the values of a field `K` that `G` fixes. -/
theorem tameCharacter_eq_one_of_mem_valueGroup_comap {K : Type*} [Field K] [Algebra K L]
    [SMulCommClass G K L] (g : G) {γ : v.valueGroup}
    (hγ : (γ : Γ₀ˣ) ∈ (v.comap (algebraMap K L)).valueGroup) :
    v.tameCharacter hv hres g γ = 1 := by
  rw [MonoidWithZeroHom.valueGroup_eq_range_unitsMap] at hγ
  obtain ⟨c, hc⟩ := hγ
  have hc0 : algebraMap K L c ≠ 0 := (map_ne_zero _).mpr c.ne_zero
  rw [tameCharacter_apply_eq_one_iff hv hres g (x := algebraMap K L c)
    (congrArg Units.val hc).symm, smul_algebraMap, div_self hc0, sub_self, map_zero]
  exact zero_lt_one

/-- If the orbit map of `x ≠ 0` is continuous for the valuation topology, then the elements near `1`
fix the leading term of `x`. -/
theorem eventually_smul_div_sub_one_lt_one [Valued L Γ₀] [TopologicalSpace G] {x : L}
    (hx : x ≠ 0) (hcont : Continuous fun g : G ↦ g • x) :
    ∀ᶠ g in 𝓝 (1 : G), Valued.v (g • x / x - 1) < (1 : Γ₀) := by
  have hf : Continuous fun g : G ↦ g • x / x - 1 := (hcont.div_const x).sub continuous_const
  have hmem : (1 : G) ∈ (fun g : G ↦ g • x / x - 1) ⁻¹' {y | Valued.v.restrict y < 1} := by
    change Valued.v.restrict ((1 : G) • x / x - 1) < 1
    rw [one_smul, div_self hx, sub_self, map_zero]
    exact zero_lt_one
  filter_upwards [((Valued.isOpen_ball L 1).preimage hf).mem_nhds hmem] with g hg
  exact (restrict_lt_one_iff _).mp hg

private theorem eventually_tameCharacter_eq_one [TopologicalSpace G]
    (hloc : ∀ x : L, x ≠ 0 → ∀ᶠ g in 𝓝 (1 : G), v (g • x / x - 1) < 1)
    (γ : v.valueGroup) :
    ∀ᶠ g in 𝓝 (1 : G), v.tameCharacter hv hres g γ = 1 := by
  obtain ⟨x, rfl⟩ := toValueGroup_surjective v γ
  filter_upwards [hloc x x.ne_zero] with g hg
  exact (tameCharacter_apply_eq_one_iff hv hres g (x := (x : L)) rfl).mpr hg

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- A compact group of characters of a commutative group `A`, trivial on `N`, whose evaluations are
locally constant, is a closed subgroup of the characters of `A ⧸ N` with values in `M`, if `M`
contains all roots of unity. -/
private theorem exists_isClosedEmbedding_of_eventually_eq_one {A T M : Type*} [CommGroup A]
    [CommGroup T] [CommGroup M] [TopologicalSpace M] [DiscreteTopology M] (χ : G →* A →* T)
    (hχ : ∀ a, ∀ᶠ g in 𝓝 (1 : G), χ g a = 1) (N : Subgroup A) (hN : ∀ g, ∀ a ∈ N, χ g a = 1)
    [TopologicalSpace (A ⧸ N)] [DiscreteTopology (A ⧸ N)] (i : M →* T)
    (hi : Function.Injective i) (hrange : CommGroup.torsion T ≤ i.range) :
    ∃ φ : G ⧸ χ.ker →* ((A ⧸ N) →ₜ* M),
      (∀ (g : G) (a : A), i (φ g a) = χ g a) ∧ IsClosedEmbedding φ := by
  have htors (g : G) (a : A) : χ g a ∈ i.range := by
    let ψ : G →* T := (MonoidHom.eval a).comp χ
    have hopen : IsOpen (ψ.ker : Set G) := Subgroup.isOpen_of_mem_nhds _
      (mem_of_superset (hχ a) fun _ hg ↦ MonoidHom.mem_ker.mpr hg)
    have : Finite (G ⧸ ψ.ker) := ψ.ker.quotient_finite_of_isOpen hopen
    have : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    obtain ⟨n, hn, -, hg⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (H := ψ.ker) Subgroup.FiniteIndex.index_ne_zero g
    refine hrange (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
    exact (map_pow ψ g n).symm.trans (MonoidHom.mem_ker.mp hg)
  choose m hm using htors
  let Φ : G →* ((A ⧸ N) →ₜ* M) := MonoidHom.mk'
    (fun g ↦ ⟨QuotientGroup.lift N
      (MonoidHom.mk' (m g) fun a b ↦ hi (by simp only [map_mul, hm]))
      fun a ha ↦ MonoidHom.mem_ker.mpr
        (hi ((hm g a).trans ((hN g a ha).trans (map_one i).symm))),
      continuous_of_discreteTopology⟩)
    fun g h ↦ by
      refine DFunLike.ext _ _ fun b ↦ ?_
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
      refine hi ?_
      change i (m (g * h) a) = i (m g a * m h a)
      simp only [map_mul, hm, mul_apply]
  have hΦ (g : G) (a : A) : i (Φ g a) = χ g a := hm g a
  have hker : χ.ker ≤ Φ.ker := fun g hg ↦ by
    refine MonoidHom.mem_ker.mpr (DFunLike.ext _ _ fun b ↦ ?_)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
    refine hi ((hΦ g a).trans ?_)
    rw [MonoidHom.mem_ker.mp hg, one_apply]
    exact (map_one i).symm
  refine ⟨QuotientGroup.lift _ Φ hker, hΦ, Continuous.isClosedEmbedding ?_ ?_⟩
  · have hcont : Continuous Φ := by
      refine ContinuousMonoidHom.isClosedEmbedding_coe.isInducing.continuous_iff.mpr
        (continuous_pi fun b ↦ ?_)
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
      let f : G →* M := MonoidHom.mk' (fun g ↦ Φ g (a : A ⧸ N)) fun g h ↦
        DFunLike.congr_fun (map_mul Φ g h) (a : A ⧸ N)
      have h1 : ContinuousAt (fun _ : G ↦ (1 : M)) 1 := continuousAt_const
      refine continuous_of_continuousAt_one f (h1.congr ?_)
      filter_upwards [hχ a] with g hg
      exact hi ((map_one i).trans (hg.symm.trans (hΦ g a).symm))
    exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hcont
  · refine (injective_iff_map_eq_one _).mpr fun q hq ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine (QuotientGroup.eq_one_iff g).mpr (MonoidHom.mem_ker.mpr (MonoidHom.ext fun a ↦ ?_))
    have : Φ g = 1 := hq
    rw [← hΦ, this]
    exact map_one i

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
  exists_isClosedEmbedding_of_eventually_eq_one _
    (eventually_tameCharacter_eq_one hv hres hloc) _
    (fun g _ hγ ↦ tameCharacter_eq_one_of_mem_valueGroup_comap hv hres g
      (Subgroup.mem_subgroupOf.mp hγ))
    (CommGroup.torsion _).subtype Subtype.val_injective (Subgroup.range_subtype _).ge

/-- **The tame character embedding over an algebraically closed residue field.** In
`Valuation.exists_isClosedEmbedding_tameCharacter`, let `k` be an algebraically closed subfield of
the residue field `l`, for example the residue field of `K`. Then the characters have values in the
roots of unity of `k`. -/
theorem exists_isClosedEmbedding_tameCharacter_of_isAlgClosed (k : Type*) [Field k] [IsAlgClosed k]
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
  -- A root of unity of `l` is algebraic over `k`, so it lies in `k`.
  have hrange : CommGroup.torsion (ResidueField v.valuationSubring)ˣ ≤
      (ι.comp (CommGroup.torsion kˣ).subtype).range := by
    intro t ht
    obtain ⟨n, hn, htn⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    have hint : IsIntegral k (t : ResidueField v.valuationSubring) :=
      IsIntegral.of_pow hn (by rw [← Units.val_pow_eq_pow_val, htn]; exact isIntegral_one)
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k _
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact t.ne_zero (hc.symm.trans (map_zero _))
    have hct : ι (Units.mk0 c hc0) = t := Units.ext hc
    exact ⟨⟨Units.mk0 c hc0, isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, hι (by rw [map_pow, hct, htn, map_one])⟩⟩, hct⟩
  obtain ⟨φ, hφ, hemb⟩ := exists_isClosedEmbedding_of_eventually_eq_one _
    (eventually_tameCharacter_eq_one hv hres hloc) _
    (fun g _ hγ ↦ tameCharacter_eq_one_of_mem_valueGroup_comap (K := K) hv hres g
      (Subgroup.mem_subgroupOf.mp hγ))
    (ι.comp (CommGroup.torsion kˣ).subtype) (hι.comp Subtype.val_injective) hrange
  exact ⟨φ, fun g γ ↦ congrArg Units.val (hφ g γ), hemb⟩

end Compact

end Valuation
