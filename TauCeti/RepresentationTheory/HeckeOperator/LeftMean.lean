/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Algebra.Module.NatInt
import TauCeti.Algebra.Ring.Invertible
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Index.IsUnit

/-!
# The left mean of a right invariant function over a subgroup

Let `G` be a group, `K` a subgroup, `A` a semiring and `φ : G → A` a function. For a
subgroup `K'`, used only through `K' ∩ K` and in practice an open subgroup of `K` under which `φ`
is left invariant, the **left mean** of `φ` over `K` is
`φ^♭(g) = [K : K']⁻¹ ∑_{k ∈ K/K'} φ(k⁻¹ g)` (`Subgroup.leftMean K K' φ`), with the inverse taken
by `Ring.inverse`, so that `φ^♭ = 0` when `[K : K']` is infinite. It is the relative norm of `φ`
for the representation of `K` by left translation, divided by the index
(`Subgroup.leftMean_eq_inverse_smul_relNorm`).

For `φ` right `K`-invariant, supported on finitely many cosets `g K` and left `K'`-invariant:

* `φ^♭` is `K`-bi-invariant with finite coset support (`Subgroup.isHeckeFunction_leftMean`);
* when `[K : K']` is invertible, `φ^♭` does not depend on `K'` (`Subgroup.leftMean_eq_leftMean`),
  and `φ^♭ = φ` when `φ` is already left `K`-invariant (`Subgroup.leftMean_eq_self`);
* on `K`-invariant vectors of a representation `ρ`, the Hecke operator of `φ^♭` is the mean over
  `K/K'` of the translates of the Hecke operator of `φ`
  (`Representation.heckeOperator_leftMean_apply`); for a smooth representation of a compact `K`
  of invertible pro-order and `K' ∩ K` open in `K` this reads `e_K ∘ ρ(φ) = ρ(φ^♭)` on `W^K`,
  with `e_K` the averaging projector (`Representation.smoothAverage_heckeOperator_apply`); and
  `ρ(φ^♭) v = ρ(φ) v` when `[K : K']` is invertible and `ρ(φ) v` is `K`-invariant
  (`Representation.heckeOperator_leftMean_apply_of_mem`). For the double coset operators this
  becomes `[K g K] v = [K : K ∩ g K g⁻¹] • e_K (g v)`
  (`Representation.doubleCosetOperator_apply_eq_relIndex_smul_smoothAverage`).

For a compact open `U` of invertible pro-order and the Hecke algebra written as `End_G(A[G ⧸ U])`,
`TauCeti.HeckeAlgebraLevel.coe_rightAction_averageCoeff` writes the same average `e_U (ρ(x) v)` as
the action of the Hecke algebra element `TauCeti.HeckeAlgebraLevel.averageCoeff x`; here `φ^♭` is
an explicit function, and the identity holds without topology. Through these identities, facts
about the Hecke operators of the coset functions `a ⋆ 1_K` of elements `a` of the group algebra
can be passed to every right `K`-invariant `φ` via `φ^♭`; no such transfer is proved here.

## Main definitions

* `Subgroup.leftMean K K' φ`: the left mean `φ^♭`.

## Main results

* `Subgroup.isHeckeFunction_leftMean`: for `φ` right `K`-invariant, left `K'`-invariant and
  supported on finitely many cosets `g K`, `φ^♭` is a Hecke function for `K`.
* `Subgroup.leftMean_eq_leftMean`: two subgroups of invertible index in `K` under which `φ` is
  left invariant give the same `φ^♭`.
* `Subgroup.leftMean_eq_self`: `φ^♭ = φ` for `φ` left `K`-invariant and `[K : K']` invertible.
* `Representation.heckeOperator_leftMean_apply`: for `φ` right `K`-invariant with finite coset
  support and `v ∈ W^K`, `ρ(φ^♭) v = [K : K']⁻¹ ∑_{k ∈ K/K'} ρ(k) (ρ(φ) v)`.
* `Representation.smoothAverage_heckeOperator_apply`: for `K` compact of invertible pro-order,
  `ρ` smooth on `K`, `K' ∩ K` open in `K` and `φ` moreover left `K'`-invariant,
  `e_K ∘ ρ(φ) = ρ(φ^♭)` on `W^K`.
* `Representation.heckeOperator_leftMean_apply_of_mem`: `ρ(φ^♭) v = ρ(φ) v` when `[K : K']` is
  invertible and `ρ(φ) v ∈ W^K`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, as background work.
-/

public section

open Function Set

namespace Subgroup

variable {G A : Type*} [Group G] {K K' : Subgroup G} {φ : G → A}

section Semiring

variable [Semiring A]

variable (K K') in
/-- **The left mean** `φ^♭(g) = [K : K']⁻¹ ∑_{k ∈ K/K'} φ(k⁻¹ g)` of `φ : G → A` over `K`, summed
over the chosen representatives of `K ⧸ K'` (with `K'` read in `K` as `K' ∩ K`), and divided by
the index with `Ring.inverse`. The subgroup `K'` is one under which `φ` is left invariant; for `φ`
right `K`-invariant with finite coset support, `φ^♭` is then a Hecke function for `K`, and it does
not depend on `K'` when the index is invertible (`Subgroup.leftMean_eq_leftMean`). -/
noncomputable def leftMean (φ : G → A) (g : G) : A :=
  Ring.inverse (K'.relIndex K : A) * ∑ᶠ q : K ⧸ K'.subgroupOf K, φ ((q.out : G)⁻¹ * g)

variable (K K') in
/-- Unfolding lemma for `Subgroup.leftMean`. -/
theorem leftMean_apply (φ : G → A) (g : G) :
    K.leftMean K' φ g =
      Ring.inverse (K'.relIndex K : A) * ∑ᶠ q : K ⧸ K'.subgroupOf K, φ ((q.out : G)⁻¹ * g) :=
  (rfl)

variable (K K') in
/-- The left mean of the zero function is zero. -/
@[simp]
theorem leftMean_zero : K.leftMean K' (0 : G → A) = 0 := by
  ext
  simp [leftMean_apply]

/-- When `K' ∩ K` has infinite index in `K`, the left mean is zero. -/
theorem leftMean_eq_zero_of_relIndex_eq_zero (h : K'.relIndex K = 0) : K.leftMean K' φ = 0 := by
  ext
  simp [leftMean_apply, h]

/-- The left mean is the relative norm of `φ` for the representation of `K` by left translation,
`(k • φ)(g) = φ(k⁻¹ g)`, divided by the index. -/
theorem leftMean_eq_inverse_smul_relNorm [Fintype (K ⧸ K'.subgroupOf K)] :
    K.leftMean K' φ = Ring.inverse (K'.relIndex K : A) •
      Representation.relNorm ((Representation.funLeft (Representation.trivial A G A) G).comp
        K.subtype) (K'.subgroupOf K) φ := by
  ext g
  simp [leftMean_apply, Representation.relNorm_apply, finsum_eq_sum_of_fintype]


/-- The left mean is additive. -/
theorem leftMean_add (φ ψ : G → A) :
    K.leftMean K' (φ + ψ) = K.leftMean K' φ + K.leftMean K' ψ := by
  cases finite_or_infinite (K ⧸ K'.subgroupOf K) with
  | inr h => simp [leftMean_eq_zero_of_relIndex_eq_zero (index_eq_zero_iff_infinite.2 h)]
  | inl h =>
    let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
    simp only [leftMean_eq_inverse_smul_relNorm, map_add, smul_add]

/-- **Independence of the subgroup, along an inclusion.** If `K' ≤ K''`, `[K : K']` is invertible
and `φ` is left `K''`-invariant, the left means over `K'` and over `K''` agree. -/
theorem leftMean_eq_of_le {K'' : Subgroup G} (hle : K' ≤ K'') (hu : IsUnit (K'.relIndex K : A))
    (hφ : ∀ k ∈ K'', ∀ g, φ (k * g) = φ g) : K.leftMean K' φ = K.leftMean K'' φ := by
  nontriviality A
  have := isFiniteRelIndex_of_isUnit_relIndex hu
  have hle' := subgroupOf_mono K hle
  have : (K''.subgroupOf K).FiniteIndex := finiteIndex_of_le hle'
  let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  let := Fintype.ofFinite (K ⧸ K''.subgroupOf K)
  rw [leftMean_eq_inverse_smul_relNorm, leftMean_eq_inverse_smul_relNorm]
  exact Representation.inverse_index_smul_relNorm_apply_of_le _ hle' hu
    fun k ↦ Representation.funLeft_trivial_comp_apply_eq_self A K.subtype fun g ↦ by
      simpa using hφ _ (mem_subgroupOf.1 k.property) g

/-- **Independence of the subgroup.** Two subgroups `K₁`, `K₂` with `[K : K₁]` and `[K : K₂]`
invertible, under both of which `φ` is left invariant, give the same left mean: both agree with
the left mean over `K₁ ⊔ K₂`. -/
theorem leftMean_eq_leftMean {K₁ K₂ : Subgroup G} (h₁ : IsUnit (K₁.relIndex K : A))
    (h₂ : IsUnit (K₂.relIndex K : A)) (hφ₁ : ∀ k ∈ K₁, ∀ g, φ (k * g) = φ g)
    (hφ₂ : ∀ k ∈ K₂, ∀ g, φ (k * g) = φ g) : K.leftMean K₁ φ = K.leftMean K₂ φ := by
  -- the stabilizer of `φ` for left translation contains `K₁` and `K₂`, hence `K₁ ⊔ K₂`
  have hsup : ∀ k ∈ K₁ ⊔ K₂, ∀ g, φ (k * g) = φ g :=
    (Representation.le_stabilizer_funLeft_trivial_iff A).1 <| sup_le
      ((Representation.le_stabilizer_funLeft_trivial_iff A).2 hφ₁)
      ((Representation.le_stabilizer_funLeft_trivial_iff A).2 hφ₂)
  rw [leftMean_eq_of_le le_sup_left h₁ hsup, leftMean_eq_of_le le_sup_right h₂ hsup]

/-- **The left mean of a left `K`-invariant function** is the function itself, when `[K : K']` is
invertible. -/
theorem leftMean_eq_self (hu : IsUnit (K'.relIndex K : A)) (hφ : ∀ k ∈ K, ∀ g, φ (k * g) = φ g) :
    K.leftMean K' φ = φ := by
  nontriviality A
  have := isFiniteRelIndex_of_isUnit_relIndex hu
  let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  rw [leftMean_eq_inverse_smul_relNorm, Representation.relNorm_apply_of_forall_apply_eq
    ((Representation.funLeft (Representation.trivial A G A) G).comp K.subtype)
    fun k ↦ Representation.funLeft_trivial_comp_apply_eq_self A K.subtype fun g ↦ by
      simpa using hφ _ k.property g]
  exact Ring.inverse_natCast_smul_nsmul hu φ

variable (K') in
/-- The left mean over the trivial subgroup is the function itself. -/
@[simp]
theorem leftMean_bot_left (φ : G → A) : (⊥ : Subgroup G).leftMean K' φ = φ :=
  leftMean_eq_self (by simp) fun k hk g ↦ by rw [mem_bot.1 hk, one_mul]

/-- The left mean commutes with scalar multiplication. -/
theorem leftMean_smul (c : A) (φ : G → A) : K.leftMean K' (c • φ) = c • K.leftMean K' φ := by
  have hc : Commute c (Ring.inverse (K'.relIndex K : A)) :=
    (Nat.cast_commute _ c).symm.ringInverse_right
  cases finite_or_infinite (K ⧸ K'.subgroupOf K) with
  | inr h => simp [leftMean_eq_zero_of_relIndex_eq_zero (index_eq_zero_iff_infinite.2 h)]
  | inl h =>
    let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
    ext g
    simp only [leftMean_apply, Pi.smul_apply, smul_eq_mul, finsum_eq_sum_of_fintype,
      ← Finset.mul_sum, ← mul_assoc, hc.symm.eq]

end Semiring

variable [CommSemiring A]

/-- **The left mean is a Hecke function.** For `φ` right `K`-invariant, supported on finitely many
cosets `g K` and left `K'`-invariant, `φ^♭` is left and right `K`-invariant with finite coset
support. No condition on the index is needed: for infinite index `φ^♭ = 0`. -/
theorem isHeckeFunction_leftMean (hl : ∀ k ∈ K', ∀ g, φ (k * g) = φ g)
    (hr : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (hfin : {q : G ⧸ K | φ q.out ≠ 0}.Finite) :
    K.IsHeckeFunction (K.leftMean K' φ) := by
  cases finite_or_infinite (K ⧸ K'.subgroupOf K) with
  | inr h =>
    rw [leftMean_eq_zero_of_relIndex_eq_zero (index_eq_zero_iff_infinite.2 h)]
    exact isHeckeFunction_zero K
  | inl h =>
    let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
    refine isHeckeFunction_iff.2 ⟨?_, fun g k hk ↦ ⟨?_, ?_⟩⟩
    · -- a coset in the support of `φ^♭` is in the support of a translate of `φ`
      refine (Set.finite_iUnion fun q : K ⧸ K'.subgroupOf K ↦
        QuotientGroup.finite_support_comp_inv_mul hr hfin (q.out : G)).subset fun x hx ↦ ?_
      rw [Set.mem_ofPred_eq, leftMean_apply, finsum_eq_sum_of_fintype] at hx
      obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
      exact Set.mem_iUnion.2 ⟨q, hq⟩
    · -- the relative norm of a `K'`-fixed vector is `K`-fixed
      rw [leftMean_eq_inverse_smul_relNorm]
      have hfix := Representation.relNorm_apply_eq_self
        ((Representation.funLeft (Representation.trivial A G A) G).comp K.subtype)
        (H := K'.subgroupOf K)
        (fun k ↦ Representation.funLeft_trivial_comp_apply_eq_self A K.subtype fun g ↦ by
          simpa using hl _ (mem_subgroupOf.1 k.property) g) (⟨k, hk⟩⁻¹ : K)
      simpa using congrFun (congrArg (Ring.inverse (K'.relIndex K : A) • ·) hfix) g
    · simp only [leftMean_apply, ← mul_assoc, fun x ↦ hr x k hk]

end Subgroup

namespace Representation

variable {A G W : Type*} [Group G] {K K' : Subgroup G} {φ : G → A}

section CommSemiring

variable [CommSemiring A] [AddCommMonoid W] [Module A W] {ρ : Representation A G W} {v : W}

/-- **The Hecke operator of the left mean.** For `φ` right `K`-invariant and supported on finitely
many cosets, and `v` a `K`-invariant vector, `ρ(φ^♭) v = [K : K']⁻¹ ∑_{k ∈ K/K'} ρ(k) (ρ(φ) v)`:
the mean over `K/K'` of the translates of `ρ(φ) v`. -/
theorem heckeOperator_leftMean_apply (hr : ∀ g, ∀ k ∈ K, φ (g * k) = φ g)
    (hfin : (support fun q : G ⧸ K ↦ φ q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K (K.leftMean K' φ) v =
      Ring.inverse (K'.relIndex K : A) •
        ∑ᶠ q : K ⧸ K'.subgroupOf K, ρ q.out (ρ.heckeOperator K φ v) := by
  cases finite_or_infinite (K ⧸ K'.subgroupOf K) with
  | inr h =>
    have h0 : K'.relIndex K = 0 := Subgroup.index_eq_zero_iff_infinite.2 h
    simp [Subgroup.leftMean_eq_zero_of_relIndex_eq_zero h0, h0, heckeOperator_def]
  | inl h =>
    let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
    have hmean : K.leftMean K' φ = fun g ↦
        ∑ q : K ⧸ K'.subgroupOf K, Ring.inverse (K'.relIndex K : A) * φ ((q.out : G)⁻¹ * g) := by
      ext g
      rw [Subgroup.leftMean_apply, finsum_eq_sum_of_fintype, Finset.mul_sum]
    rw [hmean, heckeOperator_sum Finset.univ (fun _ ↦ Ring.inverse (K'.relIndex K : A))
      (fun (q : K ⧸ K'.subgroupOf K) g ↦ φ ((q.out : G)⁻¹ * g))
      fun q _ ↦ QuotientGroup.finite_support_comp_inv_mul hr hfin _, LinearMap.sum_apply,
      finsum_eq_sum_of_fintype, Finset.smul_sum]
    simp only [LinearMap.smul_apply, heckeOperator_apply_comp_inv_mul hr hv]

/-- **The left mean acts as the function on invariant images.** If `[K : K']` is invertible and
`ρ(φ) v` is `K`-invariant, for `φ` right `K`-invariant with finite coset support and `v`
`K`-invariant, then `ρ(φ^♭) v = ρ(φ) v`. -/
theorem heckeOperator_leftMean_apply_of_mem (hu : IsUnit (K'.relIndex K : A))
    (hr : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (hfin : (support fun q : G ⧸ K ↦ φ q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1)
    (hw : ρ.heckeOperator K φ v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.heckeOperator K (K.leftMean K' φ) v = ρ.heckeOperator K φ v := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · have := Module.subsingleton A W
    exact Subsingleton.elim _ _
  have := Subgroup.isFiniteRelIndex_of_isUnit_relIndex hu
  let := Fintype.ofFinite (K ⧸ K'.subgroupOf K)
  have hfix (k : K) : ρ k (ρ.heckeOperator K φ v) = ρ.heckeOperator K φ v := by
    simpa using mem_weightSpace.1 hw k
  rw [heckeOperator_leftMean_apply hr hfin hv, finsum_eq_sum_of_fintype]
  simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Ring.inverse_natCast_smul_nsmul hu _

end CommSemiring

section Smooth

variable [CommRing A] [AddCommGroup W] [Module A W] {ρ : Representation A G W} {v : W}
  [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace K] [IsSmooth (ρ.comp K.subtype)]

/-- **`e_K ∘ ρ(φ) = ρ(φ^♭)` on `W^K`.** Let `K` be a compact subgroup of invertible pro-order in
`A`, `ρ` smooth on `K`, `K'` a subgroup under which `φ` is left invariant with `K' ∩ K` open in
`K` (for instance `K'` open in `G`), and `φ` right `K`-invariant with finite coset support. For
`v` a `K`-invariant vector, the averaging projector `e_K` of `ρ` on `K` sends `ρ(φ) v` to
`ρ(φ^♭) v`. -/
theorem smoothAverage_heckeOperator_apply (hK : TauCeti.HasUnitProOrder A K)
    (hH : IsOpen ((K'.subgroupOf K : Subgroup K) : Set K)) (hl : ∀ k ∈ K', ∀ g, φ (k * g) = φ g)
    (hr : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (hfin : (support fun q : G ⧸ K ↦ φ q.out).Finite)
    (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    smoothAverage (ρ.comp K.subtype) hK (ρ.heckeOperator K φ v) =
      ρ.heckeOperator K (K.leftMean K' φ) v := by
  -- `ρ(φ) v` is fixed by `K'`, as `φ` is left `K'`-invariant
  have hw := heckeOperator_apply_mem_weightSpace (χ' := 1) hr
    (fun k g ↦ by simpa using hl k k.property g) hv
  have hfix : K'.subgroupOf K ≤ stabilizer (ρ.comp K.subtype) (ρ.heckeOperator K φ v) :=
    fun k hk ↦ by
      rw [mem_stabilizer]
      simpa using mem_weightSpace.1 hw ⟨k, Subgroup.mem_subgroupOf.1 hk⟩
  rw [smoothAverage_apply_of_le _ hK hH hfix, heckeOperator_leftMean_apply hr hfin hv]
  simp [Subgroup.relIndex]

open Pointwise in
/-- **A double coset operator is a multiple of an averaged translate**:
`[K g K] v = [K : K ∩ g K g⁻¹] • e_K (g v)` for a `K`-invariant vector `v`, where `e_K` is the
averaging projector of the compact subgroup `K`, of invertible pro-order. Both sides are `0` if the
index is infinite. -/
theorem doubleCosetOperator_apply_eq_relIndex_smul_smoothAverage
    (hK : TauCeti.HasUnitProOrder A K) (g : G) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1) :
    ρ.doubleCosetOperator K g v =
      (ConjAct.toConjAct g • K).relIndex K • smoothAverage (ρ.comp K.subtype) hK (ρ g v) := by
  have h := map_doubleCosetOperator_apply (smoothAverage (ρ.comp K.subtype) hK).toAddMonoidHom
    (fun k hk ↦ smoothAverage_apply_apply (ρ.comp K.subtype) hK ⟨k, hk⟩ (ρ g v)) hv
  rwa [LinearMap.toAddMonoidHom_coe, smoothAverage_apply_of_mem_invariants _ hK
    (weightSpace_one (ρ.comp K.subtype) ▸ ρ.doubleCosetOperator_apply_mem_weightSpace g hv)] at h

end Smooth

end Representation
