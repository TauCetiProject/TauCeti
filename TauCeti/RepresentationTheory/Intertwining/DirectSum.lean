/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RepresentationTheory.Intertwining

/-!
# Intertwining maps between direct sums of representations

For families of representations `ρ i` and `σ i` of a monoid `G`, Mathlib forms the direct-sum
representations `Representation.directSum ρ` and `Representation.directSum σ`. This file makes
the direct sum functorial in intertwining maps, and reindexes a direct sum of representations
along an equivalence of index types. It also projects the direct sum to each summand, includes each
summand into the direct sum, maps out of the direct sum by intertwining maps out of the summands,
and transports a direct-sum decomposition along an equivalence to an internal decomposition into
subrepresentations. None of these constructions involves the group algebra, so the scalars only need
to form a semiring.

## Main definitions

* `Representation.IntertwiningMap.directSumMap`: the direct sum of a family of intertwining maps,
  compatible with identities and composition.
* `Representation.directSumEquivCongrLeft`: reindexing a direct sum of representations along an
  equivalence of index types; its underlying linear equivalence is `DirectSum.lequivCongrLeft`.
* `Representation.IntertwiningMap.lof`: the inclusion of a summand into a direct sum of
  representations; its underlying linear map is `DirectSum.lof`.
* `Representation.IntertwiningMap.component`: the projection of a direct sum of representations to
  a summand; its underlying linear map is `DirectSum.component`.
* `Representation.IntertwiningMap.directSumToModule`: the intertwining map out of a direct sum of
  representations given by intertwining maps out of the summands; its underlying linear map is
  `DirectSum.toModule`.
* `Representation.IntertwiningMap.directSumComponentLinearEquiv`: over a commutative semiring, if
  all summands but one receive no nonzero intertwining map from `τ`, then the intertwining maps from
  `τ` into the direct sum are those into the remaining summand.

## Main results

* `Representation.Equiv.exists_isInternal`: a representation equivalent to a direct sum of
  representations `σ i` is the internal direct sum of subrepresentations equivalent to the `σ i`.
* `Representation.IntertwiningMap.finrank_directSum_eq_of_forall_ne`: if only the summand `σ i₀`
  receives nonzero intertwining maps from `τ`, the intertwining maps from `τ` into the direct sum
  have the same dimension as those into `σ i₀`.
-/

public section

open DirectSum

namespace Representation

variable {k G ι : Type*} [Semiring k] [Monoid G]
  {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]

section Naturality

variable {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}

/-- **The direct sum of a family of intertwining maps**, acting summand by summand. -/
noncomputable def IntertwiningMap.directSumMap (f : ∀ i, IntertwiningMap (ρ i) (σ i)) :
    IntertwiningMap (directSum ρ) (directSum σ) where
  toLinearMap := DirectSum.lmap fun i ↦ (f i).toLinearMap
  isIntertwining' g := by
    ext x i
    simp [directSum_apply, (f i).isIntertwining]

@[simp]
theorem IntertwiningMap.directSumMap_toLinearMap (f : ∀ i, IntertwiningMap (ρ i) (σ i)) :
    (directSumMap f).toLinearMap = DirectSum.lmap fun i ↦ (f i).toLinearMap :=
  (rfl)

@[simp]
theorem IntertwiningMap.directSumMap_apply (f : ∀ i, IntertwiningMap (ρ i) (σ i))
    (x : ⨁ i, V i) (i : ι) : directSumMap f x i = f i (x i) :=
  (rfl)

/-- The direct sum of intertwining maps sends `v` in summand `i` to `f i v` in summand `i`. -/
@[simp]
theorem IntertwiningMap.directSumMap_lof [DecidableEq ι] (f : ∀ i, IntertwiningMap (ρ i) (σ i))
    (i : ι) (v : V i) : directSumMap f (lof k ι V i v) = lof k ι W i (f i v) :=
  DirectSum.lmap_lof _ i v

/-- The direct sum of identity maps is the identity. -/
@[simp]
theorem IntertwiningMap.directSumMap_id :
    directSumMap (fun i ↦ IntertwiningMap.id (ρ i)) = IntertwiningMap.id (directSum ρ) := by
  ext x i
  simp

/-- The direct sum of composites is the composite of the direct sums. -/
@[simp]
theorem IntertwiningMap.directSumMap_comp {U : ι → Type*} [∀ i, AddCommMonoid (U i)]
    [∀ i, Module k (U i)] {τ : ∀ i, Representation k G (U i)}
    (f : ∀ i, IntertwiningMap (σ i) (τ i)) (g : ∀ i, IntertwiningMap (ρ i) (σ i)) :
    directSumMap (fun i ↦ (f i).comp (g i)) = (directSumMap f).comp (directSumMap g) := by
  ext x i
  simp

end Naturality

section Reindex

variable (ρ : ∀ i, Representation k G (V i)) {κ : Type*} (h : ι ≃ κ)

/-- **Reindexing a direct sum of representations** along an equivalence `h : ι ≃ κ`: the
summand of index `j` of the reindexed family is the summand of index `h.symm j` of the original
one. The underlying linear equivalence is `DirectSum.lequivCongrLeft`. -/
noncomputable def directSumEquivCongrLeft :
    (directSum ρ).Equiv (directSum fun j ↦ ρ (h.symm j)) :=
  .mk (DirectSum.lequivCongrLeft k h) fun g ↦ by
    ext x j
    simp [directSum_apply, DirectSum.lequivCongrLeft_apply]

@[simp]
theorem directSumEquivCongrLeft_toLinearEquiv :
    (directSumEquivCongrLeft ρ h).toLinearEquiv = DirectSum.lequivCongrLeft k h :=
  (rfl)

@[simp]
theorem directSumEquivCongrLeft_apply (x : ⨁ i, V i) (j : κ) :
    directSumEquivCongrLeft ρ h x j = x (h.symm j) :=
  (rfl)

/-- The inverse reindexing reads the summand of index `h.symm j` off the summand of index `j`. -/
@[simp]
theorem directSumEquivCongrLeft_symm_apply (y : ⨁ j, V (h.symm j)) (j : κ) :
    (directSumEquivCongrLeft ρ h).symm y (h.symm j) = y j := by
  rw [← directSumEquivCongrLeft_apply ρ h, Representation.Equiv.apply_symm_apply]

/-- Reindexing sends `v` in summand `h.symm j` to `v` in summand `j`. -/
@[simp]
theorem directSumEquivCongrLeft_lof [DecidableEq ι] [DecidableEq κ] (j : κ) (v : V (h.symm j)) :
    directSumEquivCongrLeft ρ h (lof k ι V (h.symm j) v) =
      lof k κ (fun j ↦ V (h.symm j)) j v :=
  DirectSum.lequivCongrLeft_lof _ rfl _ _ rfl

/-- The inverse reindexing sends `v` in summand `j` to `v` in summand `h.symm j`. -/
@[simp]
theorem directSumEquivCongrLeft_symm_lof [DecidableEq ι] [DecidableEq κ] (j : κ)
    (v : V (h.symm j)) :
    (directSumEquivCongrLeft ρ h).symm (lof k κ (fun j ↦ V (h.symm j)) j v) =
      lof k ι V (h.symm j) v :=
  DirectSum.lequivCongrLeft_symm_lof k

end Reindex

section Component

variable (ρ : ∀ i, Representation k G (V i))

/-- **The projection to a summand** of a direct sum of representations. The underlying linear map
is `DirectSum.component`. -/
def IntertwiningMap.component (i : ι) : IntertwiningMap (directSum ρ) (ρ i) where
  toLinearMap := DirectSum.component k ι V i
  isIntertwining' g := by
    ext x
    simp [directSum_apply, ← DirectSum.apply_eq_component]

@[simp]
theorem IntertwiningMap.component_toLinearMap (i : ι) :
    (IntertwiningMap.component ρ i).toLinearMap = DirectSum.component k ι V i :=
  (rfl)

@[simp]
theorem IntertwiningMap.component_apply (i : ι) (x : ⨁ i, V i) :
    IntertwiningMap.component ρ i x = x i :=
  (rfl)

/-- Projecting a direct sum of intertwining maps to summand `i` gives the map of index `i` after the
projection to summand `i`. -/
@[simp]
theorem IntertwiningMap.component_comp_directSumMap {ρ : ∀ i, Representation k G (V i)}
    {σ : ∀ i, Representation k G (W i)} (f : ∀ i, IntertwiningMap (ρ i) (σ i)) (i : ι) :
    (IntertwiningMap.component σ i).comp (directSumMap f) =
      (f i).comp (IntertwiningMap.component ρ i) :=
  ext <| LinearMap.ext fun x ↦ by
    simp only [toLinearMap_apply, comp_apply, component_apply, directSumMap_apply]

end Component

section Internal

variable [DecidableEq ι]

variable (ρ : ∀ i, Representation k G (V i)) in
/-- **The inclusion of a summand** into a direct sum of representations. The underlying linear
map is `DirectSum.lof`. -/
noncomputable def IntertwiningMap.lof (i : ι) : IntertwiningMap (ρ i) (directSum ρ) where
  toLinearMap := DirectSum.lof k ι V i
  isIntertwining' g := by
    ext v
    simp [directSum_apply]

variable (ρ : ∀ i, Representation k G (V i)) in
@[simp]
theorem IntertwiningMap.lof_toLinearMap (i : ι) :
    (IntertwiningMap.lof ρ i).toLinearMap = DirectSum.lof k ι V i :=
  (rfl)

variable (ρ : ∀ i, Representation k G (V i)) in
@[simp]
theorem IntertwiningMap.lof_apply (i : ι) (v : V i) :
    IntertwiningMap.lof ρ i v = DirectSum.lof k ι V i v :=
  (rfl)

variable (ρ : ∀ i, Representation k G (V i)) in
/-- The projection to a summand is a left inverse of its inclusion. -/
@[simp]
theorem IntertwiningMap.component_comp_lof_same (i : ι) :
    (IntertwiningMap.component ρ i).comp (IntertwiningMap.lof ρ i) = IntertwiningMap.id (ρ i) := by
  ext v
  simp

variable (ρ : ∀ i, Representation k G (V i)) in
/-- The projection to a summand vanishes on the other summands. -/
@[simp]
theorem IntertwiningMap.component_comp_lof_of_ne {i j : ι} (h : i ≠ j) :
    (IntertwiningMap.component ρ i).comp (IntertwiningMap.lof ρ j) = 0 := by
  ext v
  simp [← DirectSum.apply_eq_component, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ h]

variable (ρ : ∀ i, Representation k G (V i)) in
/-- The inclusion of a summand into a direct sum of representations is injective. -/
theorem IntertwiningMap.lof_injective (i : ι) : Function.Injective (IntertwiningMap.lof ρ i) :=
  of_injective i

/-- The direct sum of intertwining maps restricts on summand `i` to the map of index `i`. -/
@[simp]
theorem IntertwiningMap.directSumMap_comp_lof {ρ : ∀ i, Representation k G (V i)}
    {σ : ∀ i, Representation k G (W i)} (f : ∀ i, IntertwiningMap (ρ i) (σ i)) (i : ι) :
    (directSumMap f).comp (IntertwiningMap.lof ρ i) = (IntertwiningMap.lof σ i).comp (f i) := by
  ext v
  simp

/-- Two intertwining maps out of a direct sum agree if they agree on every summand. -/
@[ext 1100]
theorem IntertwiningMap.directSum_ext {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : ∀ i, Representation k G (V i)} {τ : Representation k G U}
    {f g : IntertwiningMap (directSum ρ) τ}
    (h : ∀ i, f.comp (IntertwiningMap.lof ρ i) = g.comp (IntertwiningMap.lof ρ i)) : f = g :=
  ext <| DirectSum.linearMap_ext k fun i ↦ congrArg IntertwiningMap.toLinearMap (h i)

/-- **The intertwining map out of a direct sum** of representations given by intertwining maps out
of the summands. The underlying linear map is `DirectSum.toModule`; it is unique by
`IntertwiningMap.directSum_ext`. -/
noncomputable def IntertwiningMap.directSumToModule {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : ∀ i, Representation k G (V i)} {τ : Representation k G U}
    (f : ∀ i, IntertwiningMap (ρ i) τ) : IntertwiningMap (directSum ρ) τ where
  toLinearMap := DirectSum.toModule k ι U fun i ↦ (f i).toLinearMap
  isIntertwining' g := DirectSum.linearMap_ext k fun i ↦ by
    ext v
    simp [directSum_apply, (f i).isIntertwining]

@[simp]
theorem IntertwiningMap.directSumToModule_toLinearMap {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : ∀ i, Representation k G (V i)} {τ : Representation k G U}
    (f : ∀ i, IntertwiningMap (ρ i) τ) :
    (directSumToModule f).toLinearMap = DirectSum.toModule k ι U fun i ↦ (f i).toLinearMap :=
  (rfl)

@[simp]
theorem IntertwiningMap.directSumToModule_lof {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : ∀ i, Representation k G (V i)} {τ : Representation k G U}
    (f : ∀ i, IntertwiningMap (ρ i) τ) (i : ι) (v : V i) :
    directSumToModule f (DirectSum.lof k ι V i v) = f i v :=
  DirectSum.toModule_lof k i v

/-- The map out of a direct sum restricts on summand `i` to the map of index `i`. -/
@[simp]
theorem IntertwiningMap.directSumToModule_comp_lof {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : ∀ i, Representation k G (V i)} {τ : Representation k G U}
    (f : ∀ i, IntertwiningMap (ρ i) τ) (i : ι) :
    (directSumToModule f).comp (IntertwiningMap.lof ρ i) = f i := by
  ext v
  simp

/-- **An internal direct-sum decomposition from an equivalence.** If `ρ` is equivalent to the
direct sum of a family of representations `σ i`, then the carrier of `ρ` is the internal direct
sum of a family of subrepresentations, the one of index `i` being equivalent to `σ i`. They are
the images of the summands under the inverse equivalence. -/
theorem Equiv.exists_isInternal {U : Type*} [AddCommMonoid U] [Module k U]
    {ρ : Representation k G U} {σ : ∀ i, Representation k G (V i)} (φ : ρ.Equiv (directSum σ)) :
    ∃ W : ι → Subrepresentation ρ, IsInternal (fun i ↦ (W i).toSubmodule) ∧
      ∀ i, Nonempty ((W i).toRepresentation.Equiv (σ i)) := by
  -- The summand of index `i`, included into `ρ` through `φ.symm`.
  let f i : IntertwiningMap (σ i) ρ := φ.symm.toIntertwiningMap.comp (IntertwiningMap.lof σ i)
  have hf i : Function.Injective (f i) :=
    φ.symm.toLinearEquiv.injective.comp (IntertwiningMap.lof_injective σ i)
  let e i := (f i).equivOfRange (P := (f i).range) (hf i) rfl
  exact ⟨fun i ↦ (f i).range,
    TauCeti.DirectSum.isInternal_of_lof (fun i ↦ (e i).toLinearEquiv) φ.symm.toLinearEquiv
      fun i x ↦ ((f i).equivOfRange_apply_coe (hf i) rfl x).symm,
    fun i ↦ ⟨(e i).symm⟩⟩

end Internal

end Representation

namespace Representation.IntertwiningMap

variable {k G V ι : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
  {τ : Representation k G V} {σ : ∀ i, Representation k G (W i)}

/-- **Intertwining maps into a direct sum with a single contributing summand.** If every
intertwining map from `τ` to `σ i` is zero for `i ≠ i₀`, then the intertwining maps from `τ` to the
direct sum of the `σ i` are those to `σ i₀`, by projection onto that summand. The index type may be
infinite, and `τ` need not be finitely generated. -/
noncomputable def directSumComponentLinearEquiv (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) :
    IntertwiningMap τ (directSum σ) ≃ₗ[k] IntertwiningMap τ (σ i₀) := by
  classical
  exact
    { toFun f := (component σ i₀).comp f
      map_add' f g := by simp only [comp_add]
      map_smul' c f := by simp only [comp_smul, RingHom.id_apply]
      invFun f := (lof σ i₀).comp f
      left_inv f := by
        -- The coordinates of `f` other than `i₀` vanish, so `f` lands in the summand `i₀`.
        refine ext <| LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ ?_
        by_cases hi : i = i₀
        · subst hi
          simp [DirectSum.lof_apply, ← DirectSum.apply_eq_component]
        · simpa [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hi] using
            congr($(h i hi ((component σ i).comp f)) x).symm
      right_inv f := by
        ext x
        simp }

/-- `directSumComponentLinearEquiv` is composition with the projection onto the summand. -/
@[simp]
theorem directSumComponentLinearEquiv_apply (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) (f : IntertwiningMap τ (directSum σ)) :
    directSumComponentLinearEquiv i₀ h f = (component σ i₀).comp f :=
  (rfl)

/-- The inverse of `directSumComponentLinearEquiv` is composition with the inclusion of the
summand. -/
@[simp]
theorem directSumComponentLinearEquiv_symm_apply [DecidableEq ι] (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) (f : IntertwiningMap τ (σ i₀)) :
    (directSumComponentLinearEquiv i₀ h).symm f = (lof σ i₀).comp f := by
  rw [LinearEquiv.symm_apply_eq]
  ext x
  simp

/-- If every intertwining map from `τ` to `σ i` is zero for `i ≠ i₀`, then the intertwining maps
from `τ` to the direct sum of the `σ i` have the same dimension as those to `σ i₀`. -/
theorem finrank_directSum_eq_of_forall_ne (i₀ : ι)
    (h : ∀ i ≠ i₀, ∀ f : IntertwiningMap τ (σ i), f = 0) :
    Module.finrank k (IntertwiningMap τ (directSum σ)) =
      Module.finrank k (IntertwiningMap τ (σ i₀)) :=
  (directSumComponentLinearEquiv i₀ h).finrank_eq

end Representation.IntertwiningMap
