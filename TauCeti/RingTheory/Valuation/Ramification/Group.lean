/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.FunLike.Fintype
import TauCeti.FieldTheory.Galois.GaloisClosure

/-!
# The action of a decomposition group on its valuation subring

For a valuation subring `A` of a field `L` and a subfield `K`, Mathlib's
`ValuationSubring.decompositionSubgroup K A` acts on `A` by restricting its action on `L`.
This file records that the restricted action is computed in `L`, that it is faithful
because `L` is the field of fractions of `A`, that an element of the decomposition group maps
an element of `L` into `A` exactly when that element already lies in `A`, which characterizes the
decomposition group, and that Mathlib's `ValuationSubring.inertiaSubgroup` consists of the
elements acting trivially on residues, that is, moving every element of `A` by an element of the
maximal ideal. Decomposition and inertia groups move along a ring automorphism `c` of `L`, which
need not fix `K`: if `c ∘ g = g' ∘ c`, then `g'` lies in the decomposition (inertia) group of the
translate `c • A` exactly when `g` lies in that of `A`.

## Main results

* `ValuationSubring.coe_decompositionSubgroup_smul`: the action on `A` is the restriction of the
  action on `L`.
* `ValuationSubring.smulCommClass_decompositionSubgroup_comap`: the decomposition group acts on
  `A` by automorphisms over `A ∩ K`.
* `ValuationSubring.decompositionSubgroup_apply_mem_iff`: the decomposition group preserves `A`
  and its complement in `L`.
* `ValuationSubring.apply_mem_nonunits_iff_of_mem_decompositionSubgroup`: the decomposition group
  preserves the nonunits of `A`.
* `ValuationSubring.mem_decompositionSubgroup_iff`: an automorphism of `L` lies in the
  decomposition group exactly when it preserves `A` and its complement.
* `ValuationSubring.valuation_apply_le_apply_iff_of_mem_decompositionSubgroup`: an element of the
  decomposition group preserves the valuation preorder of `A`.
* `ValuationSubring.restrictScalars_mem_decompositionSubgroup_iff`: decomposition-group membership
  is unchanged by restricting scalars along a tower of fields `K ⊆ E ⊆ L`.
* `ValuationSubring.decompositionSubgroupRestrictScalars`: for `K ⊆ E ⊆ L`, restricting scalars
  maps the decomposition group of `A` over `E` to the one over `K`.
* `ValuationSubring.decompositionSubgroup.ext`: two elements of the decomposition group that agree
  on `A` are equal.
* `ValuationSubring.instFaithfulSMulDecompositionSubgroup`: the decomposition group acts
  faithfully on `A`.
* `ValuationSubring.mem_inertiaSubgroup_iff`: an element of the decomposition group lies in the
  inertia group exactly when it fixes the residue of every element of `A`.
* `ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal`: equivalently, when it moves
  every element of `A` by an element of the maximal ideal.
* `ValuationSubring.mem_decompositionSubgroup_smul_iff_of_semiconj`,
  `ValuationSubring.mem_map_inertiaSubgroup_smul_iff_of_semiconj`: if a ring automorphism `c` of
  `L`, not necessarily fixing `K`, intertwines `g` with `g'`, then `g'` lies in the decomposition
  (inertia) group of `c • A` exactly when `g` lies in that of `A`.
* `ValuationSubring.residue_smul_eq_pow_iff`: an element of the decomposition group acts on the
  residue of `x` as the `q`-th power exactly when `g x - x ^ q` is a nonunit of `A`.
* `ValuationSubring.map_restrictScalarsHom_inertiaSubgroup`: the inertia group of `A` over an
  intermediate field `E`, read as automorphisms over `K`, is the part of the inertia group over `K`
  that fixes `E` pointwise.
* `ValuationSubring.mem_map_inertiaSubgroup_iff`: the inertia group, read in `Gal(L/K)`, consists
  of the elements of the decomposition group moving every element of `A` by a nonunit.
* `ValuationSubring.finiteIndex_map_inertiaSubgroup`: with finite residue field, the inertia group
  has finite index in `Gal(L/K)` as soon as the decomposition group does.
* `ValuationSubring.restrictNormalHom_mem_decompositionSubgroup` and
  `ValuationSubring.restrictNormalHom_mem_map_inertiaSubgroup`: restriction to a normal
  intermediate field `E` carries the decomposition and inertia groups of `A` into those of `A ∩ E`.
* `ValuationSubring.decompositionSubgroup_eq_iInf_comap_restrictNormalHom` and
  `ValuationSubring.map_inertiaSubgroup_eq_iInf_comap_restrictNormalHom`: in a normal extension,
  the decomposition and inertia groups of `A` are determined by the restrictions to the finite
  Galois intermediate fields `M`, through the valuation subrings `A ∩ M`; this needs a power
  `x ^ q ^ n` of each element, `q` the exponential characteristic, in some such `M`.
* `Valuation.mem_decompositionSubgroup_valuationSubring` and
  `Valuation.mem_inertiaSubgroup_valuationSubring_iff`: the same criteria for the valuation subring
  of a valuation `v`, stated through `v`: an automorphism preserving `v` lies in the decomposition
  group, and it lies in the inertia group exactly when `v (g x - x) < 1` whenever `v x ≤ 1`.
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The action of a decomposition group on its valuation subring is the restriction of its
action on the fraction field. -/
@[simp]
theorem coe_decompositionSubgroup_smul (A : ValuationSubring L)
    (g : A.decompositionSubgroup K) (x : A) :
    ((g • x : A) : L) = (g : L ≃ₐ[K] L) (x : L) :=
  rfl

/-- The decomposition group of `A` acts on `A` by automorphisms over `A ∩ K`, for the algebra
structure `ValuationSubring.algebraComap`: its elements fix `K` pointwise. Scoped, like that algebra
structure. -/
scoped instance smulCommClass_decompositionSubgroup_comap (A : ValuationSubring L) :
    SMulCommClass (A.decompositionSubgroup K) (A.comap (algebraMap K L)) A :=
  ⟨fun g r x ↦ Subtype.ext <| by
    -- both actions on `A` are restrictions of those on `L`
    simp only [Algebra.smul_def, MulMemClass.coe_mul, coe_decompositionSubgroup_smul,
      coe_algebraMap_comap, map_mul, AlgEquiv.commutes]⟩

/-- An element of the decomposition group of a valuation subring `A` maps an element of the
ambient field into `A` exactly when that element lies in `A`. -/
@[simp]
theorem decompositionSubgroup_apply_mem_iff (A : ValuationSubring L)
    (g : A.decompositionSubgroup K) {x : L} : (g : L ≃ₐ[K] L) x ∈ A ↔ x ∈ A := by
  rw [← AlgEquiv.smul_def, ← smul_mem_pointwise_smul_iff (g := (g : L ≃ₐ[K] L)) (x := x),
    MulAction.mem_stabilizer_iff.mp g.property]

/-- Elements of the decomposition group of `A` preserve the nonunits of `A`. -/
theorem apply_mem_nonunits_iff_of_mem_decompositionSubgroup {A : ValuationSubring L}
    {g : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K) (x : L) :
    g x ∈ A.nonunits ↔ x ∈ A.nonunits := by
  have h := smul_mem_nonunits_pointwise_smul_iff (g := g) (A := A) (x := x)
  rwa [MulAction.mem_stabilizer_iff.1 hg, AlgEquiv.smul_def] at h

/-- **The decomposition group, elementwise**: an automorphism of `L` lies in the decomposition
group of a valuation subring `A` exactly when it maps an element of `L` into `A` precisely when
that element lies in `A`. -/
theorem mem_decompositionSubgroup_iff (A : ValuationSubring L) (σ : L ≃ₐ[K] L) :
    σ ∈ A.decompositionSubgroup K ↔ ∀ x : L, σ x ∈ A ↔ x ∈ A := by
  refine ⟨fun h x ↦ decompositionSubgroup_apply_mem_iff A ⟨σ, h⟩, fun h ↦ ?_⟩
  rw [← inv_mem_iff, MulAction.mem_stabilizer_iff]
  ext x
  rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, h]

/-- An element of the decomposition group of `A` preserves the valuation preorder of `A`. -/
theorem valuation_apply_le_apply_iff_of_mem_decompositionSubgroup (A : ValuationSubring L)
    {g : L ≃ₐ[K] L} (hg : g ∈ A.decompositionSubgroup K) (x y : L) :
    A.valuation (g x) ≤ A.valuation (g y) ↔ A.valuation x ≤ A.valuation y := by
  have hequiv : (A.valuation.comap g.toRingHom).IsEquiv A.valuation :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {z} ↦ by
      simp only [Valuation.comap_apply, valuation_le_one_iff]
      exact (mem_decompositionSubgroup_iff A g).mp hg z
  simpa [Valuation.comap_apply] using hequiv.le_iff_le (x := x) (y := y)

/-- **Decomposition-group membership is unchanged by restricting scalars**: for a tower of fields
`K ⊆ E ⊆ L`, an automorphism of `L` over `E` lies in the decomposition group of `A` over `E`
exactly when it lies in the decomposition group of `A` over `K`, read as an automorphism over
`K`. -/
theorem restrictScalars_mem_decompositionSubgroup_iff {E : Type*} [Field E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (A : ValuationSubring L) (τ : L ≃ₐ[E] L) :
    τ.restrictScalars K ∈ A.decompositionSubgroup K ↔ τ ∈ A.decompositionSubgroup E := by
  simp only [mem_decompositionSubgroup_iff, AlgEquiv.restrictScalars_apply]

variable (K) in
/-- For a tower of fields `K ⊆ E ⊆ L`, restricting scalars from `E` to `K` maps the
decomposition group of `A` over `E` into the decomposition group of `A` over `K`. -/
def decompositionSubgroupRestrictScalars {E : Type*} [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (A : ValuationSubring L) :
    A.decompositionSubgroup E →* A.decompositionSubgroup K where
  toFun τ := ⟨τ.val.restrictScalars K,
    (restrictScalars_mem_decompositionSubgroup_iff A τ.val).2 τ.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The restriction `decompositionSubgroupRestrictScalars` is `AlgEquiv.restrictScalars`. -/
@[simp]
theorem coe_decompositionSubgroupRestrictScalars_apply {E : Type*} [Field E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (A : ValuationSubring L) (τ : A.decompositionSubgroup E) :
    (A.decompositionSubgroupRestrictScalars K τ : L ≃ₐ[K] L) = τ.val.restrictScalars K :=
  (rfl)

/-- Two automorphisms in the decomposition group of a valuation subring that agree on the
valuation subring are equal, because its ambient field is its field of fractions. -/
@[ext]
theorem decompositionSubgroup.ext (A : ValuationSubring L)
    {g h : A.decompositionSubgroup K}
    (hgh : ∀ x : A, (g : L ≃ₐ[K] L) x = (h : L ≃ₐ[K] L) x) : g = h :=
  Subtype.ext <| AlgEquiv.ext fun y ↦ DFunLike.congr_fun
    (IsFractionRing.ringHom_ext (A := A) (f1 := ((g : L ≃ₐ[K] L) : L →+* L))
      (f2 := ((h : L ≃ₐ[K] L) : L →+* L)) hgh) y

/-- The decomposition group of a valuation subring acts faithfully on that subring. -/
instance instFaithfulSMulDecompositionSubgroup (A : ValuationSubring L) :
    FaithfulSMul (A.decompositionSubgroup K) A where
  eq_of_smul_eq_smul {g h} heq := decompositionSubgroup.ext A fun x ↦ by
    simpa only [coe_decompositionSubgroup_smul] using congrArg Subtype.val (heq x)

/-- **The inertia group, elementwise**: an element of the decomposition group of `A` lies in the
inertia group exactly when it acts trivially on the residue field of `A`, that is, when it fixes
the residue of every element of `A`. -/
@[simp]
theorem mem_inertiaSubgroup_iff (A : ValuationSubring L) (g : A.decompositionSubgroup K) :
    g ∈ A.inertiaSubgroup K ↔
      ∀ x : A, IsLocalRing.residue A (g • x) = IsLocalRing.residue A x := by
  simp [inertiaSubgroup, RingEquiv.ext_iff, IsLocalRing.residue_surjective.forall]

/-- An element of the decomposition group of `A` lies in the inertia group exactly when it moves
every element of `A` by an element of the maximal ideal of `A`. -/
theorem mem_inertiaSubgroup_iff_sub_mem_maximalIdeal (A : ValuationSubring L)
    (g : A.decompositionSubgroup K) :
    g ∈ A.inertiaSubgroup K ↔ ∀ x : A, g • x - x ∈ IsLocalRing.maximalIdeal A := by
  refine (mem_inertiaSubgroup_iff A g).trans <| forall_congr' fun x ↦ ?_
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]

/-- An element `g` of the decomposition group of `A` moves the residue of `x ∈ A` to its `q`-th
power exactly when `g x - x ^ q` is a nonunit of `A`. -/
theorem residue_smul_eq_pow_iff (A : ValuationSubring L) (g : A.decompositionSubgroup K) (x : A)
    (q : ℕ) :
    IsLocalRing.residue A (g • x) = IsLocalRing.residue A x ^ q ↔
      (g : L ≃ₐ[K] L) • (x : L) - (x : L) ^ q ∈ A.nonunits := by
  rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ← coe_mem_nonunits_iff]
  simp [AlgEquiv.smul_def]

/-- **The inertia group over an intermediate field**: the inertia group of `A` over an intermediate
field `E` of `L / K`, read as automorphisms over `K`, is the part of the inertia group of `A` over
`K` that fixes `E` pointwise. -/
theorem map_restrictScalarsHom_inertiaSubgroup (A : ValuationSubring L)
    (E : IntermediateField K L) :
    ((A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype).map
        (AlgEquiv.restrictScalarsHom K) =
      E.fixingSubgroup ⊓ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype := by
  let f : (L ≃ₐ[E] L) →* (L ≃ₐ[K] L) := AlgEquiv.restrictScalarsHom K
  -- Elements of the decomposition groups over `E` and over `K` acting alike on `L` are inertial
  -- together, since inertia is read on residues.
  have hiff {g₁ : A.decompositionSubgroup E} {g₂ : A.decompositionSubgroup K}
      (h : ∀ x, (g₁ : L ≃ₐ[E] L) x = (g₂ : L ≃ₐ[K] L) x) :
      g₁ ∈ A.inertiaSubgroup E ↔ g₂ ∈ A.inertiaSubgroup K := by
    have hx (x : A) : g₁ • x = g₂ • x := Subtype.ext <| by
      rw [coe_decompositionSubgroup_smul, coe_decompositionSubgroup_smul, h]
    simp only [mem_inertiaSubgroup_iff, hx]
  ext σ
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hZ : f g ∈ A.decompositionSubgroup K :=
      (restrictScalars_mem_decompositionSubgroup_iff A (g : L ≃ₐ[E] L)).mpr g.property
    exact ⟨(IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      fun x hx ↦ (g : L ≃ₐ[E] L).commutes ⟨x, hx⟩, ⟨f g, hZ⟩, (hiff fun _ ↦ rfl).mp hg, rfl⟩
  · rintro ⟨hE, g, hg, rfl⟩
    let τ := E.fixingSubgroupEquiv ⟨g, hE⟩
    have hτ (x : L) : τ x = (g : L ≃ₐ[K] L) x :=
      congrFun (IntermediateField.coe_fixingSubgroupEquiv_apply E ⟨g, hE⟩) x
    have hτg : τ.restrictScalars K = g := AlgEquiv.ext hτ
    have hZ : τ ∈ A.decompositionSubgroup E :=
      (restrictScalars_mem_decompositionSubgroup_iff A τ).mp (hτg ▸ g.property)
    exact ⟨τ, ⟨⟨τ, hZ⟩, (hiff hτ).mpr hg, rfl⟩, AlgEquiv.ext hτ⟩

/-! ### Decomposition and inertia at normal subextensions -/

/-- **The inertia group, read in the ambient Galois group**: an automorphism of `L` lies in the
image of the inertia group of `A` exactly when it lies in the decomposition group of `A` and moves
every element of `A` by a nonunit of `A`. -/
theorem mem_map_inertiaSubgroup_iff (A : ValuationSubring L) {σ : L ≃ₐ[K] L} :
    σ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype ↔
      σ ∈ A.decompositionSubgroup K ∧ ∀ x ∈ A, σ x - x ∈ A.nonunits := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g.property, fun x hx ↦ ?_⟩
    have h := (mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A g).mp hg ⟨x, hx⟩
    rw [← coe_mem_nonunits_iff] at h
    simpa using h
  · rintro ⟨hσ, h⟩
    refine ⟨⟨σ, hσ⟩, (mem_inertiaSubgroup_iff_sub_mem_maximalIdeal A _).mpr fun x ↦ ?_, rfl⟩
    rw [← coe_mem_nonunits_iff]
    simpa using h x x.property

/-- **An inertia group with finite residue field has finite index**: if the decomposition group of
`A` has finite index in `Gal(L/K)` and the residue field of `A` is finite, then the inertia group
of `A`, read in `Gal(L/K)`, has finite index. -/
theorem finiteIndex_map_inertiaSubgroup (A : ValuationSubring L)
    [hD : (A.decompositionSubgroup K).FiniteIndex] [Finite (IsLocalRing.ResidueField A)] :
    ((A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype).FiniteIndex := by
  -- The inertia group is the kernel of the action on the finite residue field.
  have : Finite (IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A) := DFunLike.finite _
  have hI : (A.inertiaSubgroup K).FiniteIndex := by
    rw [inertiaSubgroup]
    infer_instance
  exact ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hI.index_ne_zero hD.index_ne_zero⟩

section Normal

variable (A : ValuationSubring L) (E : IntermediateField K L) [Normal K E]

/-- **Restriction preserves decomposition groups**: the restriction of an element of the
decomposition group of `A` to a normal intermediate field `E` lies in the decomposition group of
the valuation subring `A ∩ E` of `E`. -/
theorem restrictNormalHom_mem_decompositionSubgroup {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ A.decompositionSubgroup K) :
    AlgEquiv.restrictNormalHom E σ ∈ (A.comap (algebraMap E L)).decompositionSubgroup K := by
  rw [mem_decompositionSubgroup_iff] at hσ ⊢
  intro x
  simpa [AlgEquiv.restrictNormalHom_apply] using hσ x

/-- **Restriction preserves inertia groups**: the restriction of an element of the inertia group
of `A`, read in `Gal(L/K)`, to a normal intermediate field `E` lies in the inertia group of the
valuation subring `A ∩ E` of `E`, read in `Gal(E/K)`. -/
theorem restrictNormalHom_mem_map_inertiaSubgroup {σ : L ≃ₐ[K] L}
    (hσ : σ ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype) :
    AlgEquiv.restrictNormalHom E σ ∈ ((A.comap (algebraMap E L)).inertiaSubgroup K).map
      ((A.comap (algebraMap E L)).decompositionSubgroup K).subtype := by
  rw [mem_map_inertiaSubgroup_iff] at hσ ⊢
  refine ⟨restrictNormalHom_mem_decompositionSubgroup A E hσ.1, fun x hx ↦ ?_⟩
  rw [mem_comap] at hx
  simpa [AlgEquiv.restrictNormalHom_apply] using hσ.2 _ hx

end Normal

section FiniteGalois

variable [Normal K L] (A : ValuationSubring L)

/-- **The decomposition group is determined at finite Galois levels.** In a normal extension
`L/K`, an automorphism of `L` lies in the decomposition group of a valuation subring `A` exactly
when, for every finite Galois intermediate field `M`, its restriction to `M` lies in the
decomposition group of `A ∩ M`. Every element of `L` has a power `x ^ q ^ n`, `q` the exponential
characteristic of `K`, in such an `M`, and `A` contains `x` once it contains that power. -/
theorem decompositionSubgroup_eq_iInf_comap_restrictNormalHom :
    A.decompositionSubgroup K = ⨅ M : FiniteGaloisIntermediateField K L,
      ((A.comap (algebraMap M L)).decompositionSubgroup K).comap
        (AlgEquiv.restrictNormalHom M.toIntermediateField) := by
  ext σ
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun hσ M ↦ restrictNormalHom_mem_decompositionSubgroup A M.toIntermediateField hσ,
    fun h ↦ ?_⟩
  rw [mem_decompositionSubgroup_iff]
  intro x
  obtain ⟨M, n, hx⟩ := FiniteGaloisIntermediateField.exists_pow_ringExpChar_pow_mem (k := K) x
  have hq : ringExpChar K ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero K _)
  have hM := (mem_decompositionSubgroup_iff _ _).mp (h M) ⟨_, hx⟩
  simp only [mem_comap, IntermediateField.algebraMap_apply,
    AlgEquiv.restrictNormalHom_apply, map_pow] at hM
  rwa [pow_mem_iff A hq, pow_mem_iff A hq] at hM

/-- **The inertia group is determined at finite Galois levels.** In a normal extension `L/K`, an
automorphism of `L` lies in the inertia group of a valuation subring `A`, read in `Gal(L/K)`,
exactly when, for every finite Galois intermediate field `M`, its restriction to `M` lies in the
inertia group of `A ∩ M`, read in `Gal(M/K)`. The `q`-th power map, `q` the exponential
characteristic of `K`, is additive, so `σ x - x` is a nonunit once `σ (x ^ q ^ n) - x ^ q ^ n` is,
and that power lies in a finite Galois intermediate field. -/
theorem map_inertiaSubgroup_eq_iInf_comap_restrictNormalHom :
    (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype =
      ⨅ M : FiniteGaloisIntermediateField K L,
        (((A.comap (algebraMap M L)).inertiaSubgroup K).map
          ((A.comap (algebraMap M L)).decompositionSubgroup K).subtype).comap
          (AlgEquiv.restrictNormalHom M.toIntermediateField) := by
  ext σ
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  refine ⟨fun hσ M ↦ restrictNormalHom_mem_map_inertiaSubgroup A M.toIntermediateField hσ,
    fun h ↦ ?_⟩
  have hD : σ ∈ A.decompositionSubgroup K := by
    rw [decompositionSubgroup_eq_iInf_comap_restrictNormalHom, Subgroup.mem_iInf]
    exact fun M ↦ ((mem_map_inertiaSubgroup_iff _).mp (h M)).1
  refine (mem_map_inertiaSubgroup_iff A).mpr ⟨hD, fun x hx ↦ ?_⟩
  obtain ⟨M, n, hxM⟩ := FiniteGaloisIntermediateField.exists_pow_ringExpChar_pow_mem (k := K) x
  have hq : ringExpChar K ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero K _)
  have : ExpChar L (ringExpChar K) := expChar_of_injective_algebraMap (algebraMap K L).injective _
  have hM := ((mem_map_inertiaSubgroup_iff _).mp (h M)).2 ⟨_, hxM⟩
    (by rw [mem_comap]; exact _root_.pow_mem hx _)
  simp only [mem_nonunits_comap, IntermediateField.algebraMap_apply, AddSubgroupClass.coe_sub,
    AlgEquiv.restrictNormalHom_apply, map_pow] at hM
  rwa [← sub_pow_expChar_pow, pow_mem_nonunits_iff A hq] at hM

end FiniteGalois

section Semiconj

variable {c : L ≃+* L} {g g' : L ≃ₐ[K] L}

/-- **Decomposition groups along a ring automorphism.** If a ring automorphism `c` of `L`
intertwines `g` with `g'`, that is `c ∘ g = g' ∘ c`, then `g'` lies in the decomposition group of
the translate `c • A` exactly when `g` lies in that of `A`. The automorphism `c` need not fix
`K`. -/
theorem mem_decompositionSubgroup_smul_iff_of_semiconj (h : Function.Semiconj c g g')
    (A : ValuationSubring L) :
    g' ∈ (c • A).decompositionSubgroup K ↔ g ∈ A.decompositionSubgroup K := by
  simp only [mem_decompositionSubgroup_iff]
  refine c.surjective.forall.trans (forall_congr' fun x ↦ ?_)
  rw [← h x, ← RingAut.smul_def, ← RingAut.smul_def, smul_mem_pointwise_smul_iff,
    smul_mem_pointwise_smul_iff]

/-- **Inertia groups along a ring automorphism.** If a ring automorphism `c` of `L` intertwines
`g` with `g'`, that is `c ∘ g = g' ∘ c`, then `g'` lies in the inertia group of the translate
`c • A` exactly when `g` lies in that of `A`. The automorphism `c` need not fix `K`. -/
theorem mem_map_inertiaSubgroup_smul_iff_of_semiconj (h : Function.Semiconj c g g')
    (A : ValuationSubring L) :
    g' ∈ ((c • A).inertiaSubgroup K).map ((c • A).decompositionSubgroup K).subtype ↔
      g ∈ (A.inertiaSubgroup K).map (A.decompositionSubgroup K).subtype := by
  rw [mem_map_inertiaSubgroup_iff, mem_map_inertiaSubgroup_iff,
    mem_decompositionSubgroup_smul_iff_of_semiconj h]
  refine and_congr_right fun _ ↦ ?_
  -- an element of `c • A` is `c x` with `x ∈ A`, moved by `g'` to `c (g x)`
  refine ⟨fun h' x hx ↦ ?_, fun h' y hy ↦ ?_⟩
  · have := h' (c x) (by rwa [← RingAut.smul_def, smul_mem_pointwise_smul_iff])
    rwa [← h x, ← map_sub, ← RingAut.smul_def, smul_mem_nonunits_pointwise_smul_iff] at this
  · obtain ⟨x, rfl⟩ := c.surjective y
    rw [← RingAut.smul_def, smul_mem_pointwise_smul_iff] at hy
    rw [← h x, ← map_sub, ← RingAut.smul_def, smul_mem_nonunits_pointwise_smul_iff]
    exact h' x hy

end Semiconj

end ValuationSubring

namespace Valuation

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

/-- An automorphism of `L` preserving a valuation `v` lies in the decomposition group of the
valuation subring of `v`. -/
theorem mem_decompositionSubgroup_valuationSubring (v : Valuation L Γ₀) {σ : L ≃ₐ[K] L}
    (hσ : ∀ x, v (σ x) = v x) : σ ∈ v.valuationSubring.decompositionSubgroup K :=
  (ValuationSubring.mem_decompositionSubgroup_iff _ σ).mpr fun x ↦ by
    rw [mem_valuationSubring_iff, mem_valuationSubring_iff, hσ]

/-- An element `g` of the decomposition group of the valuation subring of `v` lies in its inertia
group exactly when `v (g x - x) < 1` for every `x` with `v x ≤ 1`. -/
theorem mem_inertiaSubgroup_valuationSubring_iff (v : Valuation L Γ₀)
    (g : v.valuationSubring.decompositionSubgroup K) :
    g ∈ v.valuationSubring.inertiaSubgroup K ↔
      ∀ x, v x ≤ 1 → v ((g : L ≃ₐ[K] L) x - x) < 1 := by
  rw [ValuationSubring.mem_inertiaSubgroup_iff_sub_mem_maximalIdeal, Subtype.forall]
  refine forall₂_congr fun x hx ↦ ?_
  rw [mem_maximalIdeal_iff, AddSubgroupClass.coe_sub,
    ValuationSubring.coe_decompositionSubgroup_smul]

end Valuation
