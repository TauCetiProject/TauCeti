/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.Closed
public import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# The maximal quotient of nilpotency class at most `n`

For a topological group `G`, the quotient `G ⧸ γ_n` by the term `γ_n` of the closed lower central
series `TauCeti.closedLowerCentralSeries` is the largest Hausdorff quotient of `G` that is nilpotent
of class at most `n`: every continuous homomorphism from `G` to a Hausdorff group of class at most
`n` factors uniquely and continuously through it. For `n = 1` it is the topological abelianization,
and for `n = 2` it is the class-two quotient `G²`, which for an absolute Galois group is the Galois
group of the maximal two-step nilpotent extension. It is again profinite when `G` is.

A group `H` has class at most `n` when the term `(⊤ : Subgroup H).lowerCentralSeries n` of its
abstract lower central series is trivial, and this is how the condition is written here. For a
nilpotent group it says `Group.nilpotencyClass H ≤ n`, by Mathlib's
`Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le`; the inequality alone would not do,
since the class of a group that is not nilpotent is `0` by convention.

## Main definitions

* `TauCeti.maximalNilpotentQuotient`: the quotient `G ⧸ γ_n`, with its projection
  `TauCeti.maximalNilpotentQuotient.mk`.
* `TauCeti.maximalNilpotentQuotient.map`, `TauCeti.maximalNilpotentQuotient.congr`: the
  homomorphisms and isomorphisms induced by those of topological groups.
* `TauCeti.maximalNilpotentQuotient.lift`: the factorisation of a continuous homomorphism to a
  Hausdorff group of class at most `n`.
* `TauCeti.maximalNilpotentQuotient.equivOfLowerCentralSeriesEqBot`: a Hausdorff group of class at
  most `n` is its own maximal quotient of class at most `n`.
* `TauCeti.maximalNilpotentQuotient.oneEquivTopologicalAbelianization`: for `n = 1` the quotient is
  the topological abelianization.

## Main results

* `TauCeti.lowerCentralSeries_maximalNilpotentQuotient_eq_bot`: `G ⧸ γ_n` has class at most `n`.
* `TauCeti.existsUnique_continuousMonoidHom_maximalNilpotentQuotient`: the universal property.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.8.
* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Section 1.
-/

public section

namespace TauCeti

open Subgroup

universe u v w

section Defs

variable (n : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The **maximal quotient of nilpotency class at most `n`** of a topological group `G`: the
quotient `G ⧸ γ_n` by the `n`-th term of its closed lower central series, counted from `γ₀ = G`. -/
abbrev maximalNilpotentQuotient : Type u := G ⧸ closedLowerCentralSeries G n

/-- The canonical homomorphism from `G` to its maximal quotient of class at most `n`. -/
abbrev maximalNilpotentQuotient.mk : G →* maximalNilpotentQuotient n G :=
  QuotientGroup.mk' (closedLowerCentralSeries G n)

/-- The canonical homomorphism sends an element to its class. -/
@[simp]
theorem maximalNilpotentQuotient.mk_apply (x : G) :
    maximalNilpotentQuotient.mk n G x = QuotientGroup.mk x :=
  rfl

/-- The canonical homomorphism to the maximal quotient of class at most `n` is surjective. -/
theorem maximalNilpotentQuotient.mk_surjective :
    Function.Surjective (maximalNilpotentQuotient.mk n G) :=
  QuotientGroup.mk'_surjective _

/-- The canonical homomorphism to the maximal quotient of class at most `n` is continuous. -/
theorem maximalNilpotentQuotient.continuous_mk : Continuous (maximalNilpotentQuotient.mk n G) :=
  QuotientGroup.continuous_mk

end Defs

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H]

/-! ### The class of the quotient -/

variable (n G) in
/-- The maximal quotient of class at most `n` has class at most `n`. -/
@[simp]
theorem lowerCentralSeries_maximalNilpotentQuotient_eq_bot :
    (⊤ : Subgroup (maximalNilpotentQuotient n G)).lowerCentralSeries n = ⊥ :=
  (lowerCentralSeries_quotient_eq_bot_iff (isClosed_closedLowerCentralSeries n)).mpr le_rfl

/-! ### Functoriality -/

namespace maximalNilpotentQuotient

section Map

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- The homomorphism of maximal quotients of class at most `n` induced by a continuous
homomorphism. -/
def map (f : G →* H) (hf : Continuous f) :
    maximalNilpotentQuotient n G →* maximalNilpotentQuotient n H :=
  QuotientGroup.map _ _ f (map_le_iff_le_comap.mp (f.map_closedLowerCentralSeries_le hf n))

/-- The induced homomorphism is computed on classes by `f`. -/
@[simp]
theorem map_mk (f : G →* H) (hf : Continuous f) (x : G) :
    map (n := n) f hf (x : maximalNilpotentQuotient n G) = mk n H (f x) :=
  (rfl)

/-- The induced homomorphism is continuous. -/
theorem continuous_map (f : G →* H) (hf : Continuous f) : Continuous (map (n := n) f hf) :=
  QuotientGroup.continuous_map _ _ f hf _

/-- The identity induces the identity. -/
@[simp]
theorem map_id : map (n := n) (MonoidHom.id G) continuous_id = MonoidHom.id _ :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext (map_mk _ continuous_id))

/-- The induced homomorphisms compose. -/
@[simp]
theorem map_comp {K : Type w} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] (f : G →* H)
    (hf : Continuous f) (g : H →* K) (hg : Continuous g) :
    map (n := n) (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x ↦ by simp)

/-- The isomorphism of maximal quotients of class at most `n` induced by an isomorphism of
topological groups. -/
noncomputable def congr (e : G ≃ₜ* H) :
    maximalNilpotentQuotient n G ≃ₜ* maximalNilpotentQuotient n H :=
  e.quotientCongr _ _ (e.map_closedLowerCentralSeries_eq n)

/-- The induced isomorphism is computed on classes by `e`. -/
@[simp]
theorem congr_mk (e : G ≃ₜ* H) (x : G) :
    congr (n := n) e (x : maximalNilpotentQuotient n G) = mk n H (e x) :=
  e.quotientCongr_mk _ _ _ x

/-- The inverse of the induced isomorphism is computed on classes by `e.symm`. -/
@[simp]
theorem congr_symm_mk (e : G ≃ₜ* H) (y : H) :
    (congr (n := n) e).symm (y : maximalNilpotentQuotient n H) = mk n G (e.symm y) :=
  e.quotientCongr_symm_mk _ _ _ y

end Map

end maximalNilpotentQuotient

/-! ### The universal property -/

section UniversalProperty

variable [TopologicalSpace H] [T1Space H]

namespace maximalNilpotentQuotient

/-- The factorisation of a continuous homomorphism to a Hausdorff group of class at most `n`
through the maximal quotient of class at most `n`. -/
def lift (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H) (hf : Continuous f) :
    maximalNilpotentQuotient n G →* H :=
  QuotientGroup.lift _ f (closedLowerCentralSeries_le_ker hH f hf)

/-- The factorisation is computed on classes by `f`. -/
@[simp]
theorem lift_mk (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H) (hf : Continuous f)
    (x : G) : lift hH f hf (x : maximalNilpotentQuotient n G) = f x :=
  (rfl)

/-- The factorisation recovers `f`. -/
@[simp]
theorem lift_comp_mk (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H)
    (hf : Continuous f) : (lift hH f hf).comp (mk n G) = f :=
  MonoidHom.ext (lift_mk hH f hf)

/-- The factorisation is continuous. -/
theorem continuous_lift (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H)
    (hf : Continuous f) : Continuous (lift hH f hf) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr hf

/-- The factorisation is the only homomorphism restricting to `f` along the projection. -/
theorem lift_unique (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H)
    (hf : Continuous f) {g : maximalNilpotentQuotient n G →* H} (hg : ∀ x : G, g (mk n G x) = f x) :
    g = lift hH f hf :=
  QuotientGroup.monoidHom_ext _ (MonoidHom.ext hg)

/-- Naturality in the source: the factorisation of `f ∘ u` is the factorisation of `f` precomposed
with the homomorphism induced by `u`. -/
theorem lift_comp_map {G' : Type w} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H) (hf : Continuous f) (u : G' →* G)
    (hu : Continuous u) :
    (lift hH f hf).comp (map u hu) = lift hH (f.comp u) (hf.comp hu) :=
  lift_unique hH _ _ fun x ↦ by simp

/-- Naturality in the target: postcomposing the factorisation of `f` with a continuous homomorphism
of Hausdorff groups of class at most `n` gives the factorisation of the composite. -/
theorem comp_lift {K : Type w} [Group K] [TopologicalSpace K] [T1Space K]
    (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥)
    (hK : (⊤ : Subgroup K).lowerCentralSeries n = ⊥) (f : G →* H) (hf : Continuous f)
    (v : H →* K) (hv : Continuous v) :
    v.comp (lift hH f hf) = lift hK (v.comp f) (hv.comp hf) :=
  lift_unique hK _ _ fun x ↦ by simp

end maximalNilpotentQuotient

/-- **The universal property of the maximal quotient of class at most `n`.** A continuous
homomorphism to a Hausdorff group of class at most `n` factors uniquely and continuously through
the canonical projection. -/
theorem existsUnique_continuousMonoidHom_maximalNilpotentQuotient
    (hH : (⊤ : Subgroup H).lowerCentralSeries n = ⊥) (f : G →* H) (hf : Continuous f) :
    ∃! g : maximalNilpotentQuotient n G →* H,
      Continuous g ∧ ∀ x : G, g (maximalNilpotentQuotient.mk n G x) = f x :=
  ⟨maximalNilpotentQuotient.lift hH f hf,
    ⟨maximalNilpotentQuotient.continuous_lift hH f hf, maximalNilpotentQuotient.lift_mk hH f hf⟩,
    fun _ hg ↦ maximalNilpotentQuotient.lift_unique hH f hf hg.2⟩

end UniversalProperty

/-- A Hausdorff group of class at most `n` is its own maximal quotient of class at most `n`. -/
def maximalNilpotentQuotient.equivOfLowerCentralSeriesEqBot [T1Space G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) : maximalNilpotentQuotient n G ≃ₜ* G where
  __ := (QuotientGroup.quotientMulEquivOfEq (closedLowerCentralSeries_eq_bot_iff.mpr hG)).trans
    QuotientGroup.quotientBot
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_id
  continuous_invFun := QuotientGroup.continuous_mk

/-- The identification of a group of class at most `n` with its maximal quotient of class at most
`n` sends a class to its representative. -/
@[simp]
theorem maximalNilpotentQuotient.equivOfLowerCentralSeriesEqBot_mk [T1Space G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) (x : G) :
    equivOfLowerCentralSeriesEqBot hG (x : maximalNilpotentQuotient n G) = x :=
  (rfl)

/-- The inverse identification of a group of class at most `n` with its maximal quotient of class at
most `n` sends an element to its class. -/
@[simp]
theorem maximalNilpotentQuotient.equivOfLowerCentralSeriesEqBot_symm_apply [T1Space G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) (x : G) :
    (equivOfLowerCentralSeriesEqBot hG).symm x = (x : maximalNilpotentQuotient n G) :=
  (rfl)

variable (G) in
/-- The maximal quotient of class at most `1` is the topological abelianization. -/
noncomputable def maximalNilpotentQuotient.oneEquivTopologicalAbelianization :
    maximalNilpotentQuotient 1 G ≃ₜ* TopologicalAbelianization G :=
  quotientContinuousMulEquivOfEq (closedLowerCentralSeries_one G)

/-- The identification of the maximal quotient of class at most `1` with the topological
abelianization sends the class of `x` to its class. -/
@[simp]
theorem maximalNilpotentQuotient.oneEquivTopologicalAbelianization_mk (x : G) :
    oneEquivTopologicalAbelianization G (x : maximalNilpotentQuotient 1 G) =
      (x : TopologicalAbelianization G) :=
  quotientContinuousMulEquivOfEq_mk _ x

/-- The inverse identification of the topological abelianization with the maximal quotient of class
at most `1` sends the class of `x` to its class. -/
@[simp]
theorem maximalNilpotentQuotient.oneEquivTopologicalAbelianization_symm_mk (x : G) :
    (oneEquivTopologicalAbelianization G).symm (x : TopologicalAbelianization G) =
      (x : maximalNilpotentQuotient 1 G) := by
  rw [ContinuousMulEquiv.symm_apply_eq, oneEquivTopologicalAbelianization_mk]

end TauCeti
