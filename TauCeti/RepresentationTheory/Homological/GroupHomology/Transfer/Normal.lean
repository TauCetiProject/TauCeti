/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Delta
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
import TauCeti.RepresentationTheory.Induction.DimensionShift

/-!
# Transfer of a corestriction from a normal subgroup

Let `N` be a normal subgroup of finite index in a group `G` and `A` a `G`-representation.
Corestriction `Hₙ(N, A) ⟶ Hₙ(G, A)` followed by the transfer `Hₙ(G, A) ⟶ Hₙ(N, A)` is the norm of
the conjugation action of `G ⧸ N` on `Hₙ(N, A)`:

```text
tr ∘ cor = ∑_{gN ∈ G ⧸ N} (g)_* : Hₙ(N, A) ⟶ Hₙ(N, A),
```

for any choice of representatives `g` of the cosets, where `(g)_*` is
`TauCeti.groupHomology.conjNormalMap`. This is the case of a normal subgroup of the double-coset
formula; together with `TauCeti.groupHomology.transfer_comp_map_subtype_id` (the composite in the
other order is multiplication by the index) it controls corestriction from a normal subgroup.

In degree zero both sides send the class of `a` to the class of `∑ g • a`, by the formula
`TauCeti.groupHomology.transfer_zero_H0π` for the transfer. The higher degrees follow by dimension
shifting: corestriction, transfer and conjugation all commute with connecting maps, and the
connecting map of the downward dimension-shifting sequence restricted to `N` is injective.

## Main results

* `TauCeti.groupHomology.map_subtype_comp_transfer_eq_sum_conjNormalMap`: transfer after
  corestriction from a normal subgroup is the sum of the conjugations over a transversal.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, (9.5)(ii).
* C. Löh, *Group Cohomology*, §1.7.3.
-/

public section

universe u

open CategoryTheory Limits Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]

attribute [local instance] Subgroup.finiteIndex_of_finite_quotient

/-- In degree zero, the transfer after corestriction from a normal subgroup is the sum of the
conjugations over a transversal. -/
private theorem map_subtype_comp_transfer_zero (t : G ⧸ N → G) (ht : ∀ q, (t q : G ⧸ N) = q)
    (A : Rep k G) :
    map N.subtype (𝟙 (res N.subtype A)) 0 ≫ transfer A N 0 =
      ∑ q, conjNormalMap N A (t q) 0 := by
  rw [← cancel_epi (H0π (res N.subtype A))]
  ext a
  -- Both sides are classes in the `N`-coinvariants; the inverses of `t` are a transversal too.
  have hinv : Function.Bijective fun q ↦ (((t q)⁻¹ : G) : G ⧸ N) := by
    simpa only [QuotientGroup.mk_inv, ht] using inv_involutive.bijective
  have hmem := Representation.relTransfer_sub_sum_mem (ρ := A.ρ) (fun q ↦ (t q)⁻¹) hinv (a : A)
  simp only [inv_inv] at hmem
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Preadditive.comp_sum, ModuleCat.hom_sum,
    LinearMap.sum_apply, H0π_comp_map_apply, Rep.hom_id, transfer_zero_H0π]
  rw [Finset.sum_congr rfl fun q _ ↦ conjNormalMap_H0π_apply N A (t q) a, ← map_sum,
    ← sub_eq_zero, ← map_sub, ← coinvariantsMk_comp_H0Iso_inv_apply]
  rw [Representation.IntertwiningMap.id_apply]
  refine (congrArg _ ((Representation.Coinvariants.mk_eq_zero _).2 ?_)).trans (map_zero _)
  -- `transfer_zero_H0π` and `hmem` compute `relTransfer` with different instances of
  -- `Fintype (G ⧸ N)`; `convert` identifies them.
  convert hmem

/-- **Transfer after corestriction from a normal subgroup is the norm of conjugation**: for a
normal subgroup `N` of finite index and any transversal `t` of `G ⧸ N`, corestriction
`Hₙ(N, A) ⟶ Hₙ(G, A)` followed by the transfer is `∑_{q ∈ G ⧸ N} (t q)_*`. -/
theorem map_subtype_comp_transfer_eq_sum_conjNormalMap (t : G ⧸ N → G)
    (ht : ∀ q, (t q : G ⧸ N) = q) (A : Rep k G) (n : ℕ) :
    map N.subtype (𝟙 (res N.subtype A)) n ≫ transfer A N n =
      ∑ q, conjNormalMap N A (t q) n := by
  induction n generalizing A with
  | zero => exact map_subtype_comp_transfer_zero N t ht A
  | succ n ih =>
    let X := dimensionShiftDownSES A
    have hX : X.ShortExact := dimensionShiftDownSES_shortExact A
    have hXN : (X.map (resFunctor N.subtype)).ShortExact := (shortExact_res N.subtype).2 hX
    -- The middle term of the sequence restricted to `N` has no homology in degree `n + 1`, so the
    -- connecting map out of degree `n + 1` is injective.
    have : Mono (δ hXN (n + 1) n rfl) := mono_δ_of_isZero hXN n (isZero_res_indBot_succ N A.V n)
    rw [← cancel_mono (δ hXN (n + 1) n rfl), Preadditive.sum_comp]
    calc (map N.subtype (𝟙 (res N.subtype A)) (n + 1) ≫ transfer A N (n + 1)) ≫
          δ hXN (n + 1) n rfl
        = map N.subtype (𝟙 (res N.subtype X.X₃)) (n + 1) ≫ δ hX (n + 1) n rfl ≫
            transfer X.X₁ N n := by
          -- `X.X₃` is `A` by definition of the dimension-shifting sequence.
          rw [Category.assoc, δ_comp_transfer]
          rfl
      _ = δ hXN (n + 1) n rfl ≫ map N.subtype (𝟙 (res N.subtype X.X₁)) n ≫
            transfer X.X₁ N n := by
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ transfer X.X₁ N n)
            (δ_naturality N.subtype hXN hX (𝟙 (X.map (resFunctor N.subtype))) (n + 1) n rfl).symm
      _ = ∑ q, conjNormalMap N A (t q) (n + 1) ≫ δ hXN (n + 1) n rfl := by
          rw [ih, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun q _ ↦ δ_comp_conjNormalMap N hX (t q) (n + 1) n rfl

end TauCeti.groupHomology
