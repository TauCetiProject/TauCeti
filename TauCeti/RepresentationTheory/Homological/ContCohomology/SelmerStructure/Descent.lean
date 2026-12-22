/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic

/-!
# Descent sequences of Selmer groups

Let `0 → A → B → C → 0` be a short exact sequence of discrete `G`-modules, and let `𝓖` be a Selmer
structure on `B`. The local conditions of `𝓖` pull back along local maps `A' i → B' i` to local
conditions on `A`, and the Selmer group they cut out is the preimage of `Sel(B)` in `H¹(G, A)`.
There is then an exact sequence

```text
0 → C^G / im(B^G) → Sel(A) → ker (Sel(B) → H¹(G, C)) → 0.
```

The main case is that of an isogeny `φ : B → C` of elliptic curves or abelian varieties over a
number field `K`, where `B` and `C` stand for the points over `Kˢ` and `A` for the kernel of `φ`.
Take the zero local condition on `B` at every place. Then `Sel(B)` is the Tate–Shafarevich group
of `B`. The pulled-back condition on `A` is the kernel of `H¹(K_v, A) → H¹(K_v, B)`, which is the
image of the local connecting map, so `Sel(A)` is the `φ`-Selmer group. The sequence becomes the
descent sequence `0 → C(K) / φ(B(K)) → Sel_φ → ker (Ш(B) → Ш(C)) → 0`.

The invariants of `C` are read through a homomorphism `e : X → H⁰(G, C)`, for instance from the
group `X = C(K)` of rational points, as in
`TauCeti.ContCohomology.DiscreteShortExact.ker_explicitDelta0_comp`.

## Main definitions

* `TauCeti.ContCohomology.SelmerStructure.descentConnecting`: the map `X ⧸ N → Sel(A)`.
* `TauCeti.ContCohomology.SelmerStructure.descentMap`: the map from `Sel(A)` to the kernel of
  `Sel(B) → H¹(G, C)`.

## Main results

* `TauCeti.ContCohomology.SelmerStructure.selmerGroup_eq_comap`: pulled-back local conditions cut
  out the preimage of the Selmer group.
* `TauCeti.ContCohomology.SelmerStructure.selmerGroup_eq_comap_of_range_explicitDelta0`: the case
  of the images of the local connecting maps.
* `TauCeti.ContCohomology.SelmerStructure.descentConnecting_injective`,
  `TauCeti.ContCohomology.SelmerStructure.exact_descentConnecting_descentMap` and
  `TauCeti.ContCohomology.SelmerStructure.descentMap_surjective`: exactness of the descent sequence.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology.SelmerStructure

/-! ### Pulling back local conditions -/

section Comap

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]
  {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {A' : ι → Type*} [∀ i, AddCommGroup (A' i)] [∀ i, TopologicalSpace (A' i)]
  [∀ i, IsTopologicalAddGroup (A' i)] [∀ i, DistribMulAction (H i) (A' i)]
  [∀ i, ContinuousSMul (H i) (A' i)]
  {B' : ι → Type*} [∀ i, AddCommGroup (B' i)] [∀ i, TopologicalSpace (B' i)]
  [∀ i, IsTopologicalAddGroup (B' i)] [∀ i, DistribMulAction (H i) (B' i)]
  [∀ i, ContinuousSMul (H i) (B' i)]
  {𝓕 : SelmerStructure G A H A'} {𝓖 : SelmerStructure G B H B'}
  {f : A →+[G] B} {f' : ∀ i, A' i →+[H i] B' i}

/-- **Localisation commutes with a change of coefficients** that is compatible with the
coefficient maps of the two Selmer structures. -/
theorem localization_explicitCoeff1 (hf : Continuous f) (hf' : ∀ i, Continuous (f' i))
    (hgroup : 𝓕.groupHom = 𝓖.groupHom)
    (hcoeff : ∀ i a, 𝓖.coeffHom i (f a) = f' i (𝓕.coeffHom i a)) (i : ι) (c : H1 G A) :
    𝓖.localization i (explicitCoeff1 G A f hf c) =
      explicitCoeff1 (H i) (A' i) (f' i) (hf' i) (𝓕.localization i c) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, localization_eq_explicitMap1,
    localization_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; simp [hgroup]) (by ext; simp [hcoeff]) c

/-- **Pulled-back local conditions cut out the preimage of the Selmer group.** If each local
condition of `𝓕` is the preimage of that of `𝓖` under the local change of coefficients, then a
class of `H¹(G, A)` is Selmer for `𝓕` exactly when its image in `H¹(G, B)` is Selmer for `𝓖`. -/
theorem selmerGroup_eq_comap (hf : Continuous f) (hf' : ∀ i, Continuous (f' i))
    (hgroup : 𝓕.groupHom = 𝓖.groupHom)
    (hcoeff : ∀ i a, 𝓖.coeffHom i (f a) = f' i (𝓕.coeffHom i a))
    (hcond : ∀ i, 𝓕.localCondition i =
      (𝓖.localCondition i).comap (explicitCoeff1 (H i) (A' i) (f' i) (hf' i))) :
    𝓕.selmerGroup = 𝓖.selmerGroup.comap (explicitCoeff1 G A f hf) := by
  ext c
  simp only [mem_selmerGroup_iff, AddSubgroup.mem_comap, hcond,
    localization_explicitCoeff1 hf hf' hgroup hcoeff]

end Comap

/-! ### Local conditions from connecting maps -/

section Connecting

variable {G : Type*} [Monoid G] [TopologicalSpace G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G B] [ContinuousSMul G B]
  {ι : Type*} {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  {A' : ι → Type*} [∀ i, AddCommGroup (A' i)] [∀ i, TopologicalSpace (A' i)]
  [∀ i, DiscreteTopology (A' i)] [∀ i, DistribMulAction (H i) (A' i)]
  [∀ i, ContinuousSMul (H i) (A' i)]
  {B' : ι → Type*} [∀ i, AddCommGroup (B' i)] [∀ i, TopologicalSpace (B' i)]
  [∀ i, DiscreteTopology (B' i)] [∀ i, DistribMulAction (H i) (B' i)]
  [∀ i, ContinuousSMul (H i) (B' i)]
  {C' : ι → Type*} [∀ i, AddCommGroup (C' i)] [∀ i, TopologicalSpace (C' i)]
  [∀ i, DiscreteTopology (C' i)] [∀ i, DistribMulAction (H i) (C' i)]
  {𝓕 : SelmerStructure G A H A'} {𝓖 : SelmerStructure G B H B'} {f : A →+[G] B}

/-- **The Selmer group of the local connecting images.** Let `0 → A' i → B' i → C' i → 0` be local
short exact sequences. The classes of `H¹(G, A)` whose localisation at every `i` lies in the image
of the connecting map `H⁰(H i, C' i) → H¹(H i, A' i)` are those whose image in `H¹(G, B)` is
everywhere locally trivial. -/
theorem selmerGroup_eq_comap_of_range_explicitDelta0
    (S' : ∀ i, DiscreteShortExact (H i) (A' i) (B' i) (C' i)) (hf : Continuous f)
    (hgroup : 𝓕.groupHom = 𝓖.groupHom)
    (hcoeff : ∀ i a, 𝓖.coeffHom i (f a) = (S' i).incl (𝓕.coeffHom i a))
    (h𝓕 : ∀ i, 𝓕.localCondition i = (S' i).explicitDelta0.range)
    (h𝓖 : ∀ i, 𝓖.localCondition i = ⊥) :
    𝓕.selmerGroup = 𝓖.selmerGroup.comap (explicitCoeff1 G A f hf) :=
  selmerGroup_eq_comap (f' := fun i ↦ (S' i).inclDistribMulActionHom) hf
    (fun _ ↦ continuous_of_discreteTopology) hgroup
    (fun i a ↦ (hcoeff i a).trans ((S' i).inclDistribMulActionHom_apply _).symm) fun i ↦ by
      rw [h𝓕, h𝓖, (S' i).explicitLongExact_H1A, AddMonoidHom.comap_bot]

end Connecting

/-! ### The descent sequence -/

section Descent

variable {G : Type*} [Group G] [TopologicalSpace G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type*} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G C]
  {ι : Type*} {H : ι → Type*} [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  {A' : ι → Type*} [∀ i, AddCommGroup (A' i)] [∀ i, TopologicalSpace (A' i)]
  [∀ i, IsTopologicalAddGroup (A' i)] [∀ i, DistribMulAction (H i) (A' i)]
  [∀ i, ContinuousSMul (H i) (A' i)]
  {B' : ι → Type*} [∀ i, AddCommGroup (B' i)] [∀ i, TopologicalSpace (B' i)]
  [∀ i, IsTopologicalAddGroup (B' i)] [∀ i, DistribMulAction (H i) (B' i)]
  [∀ i, ContinuousSMul (H i) (B' i)]
  {𝓕 : SelmerStructure G A H A'} {𝓖 : SelmerStructure G B H B'}
  (S : DiscreteShortExact G A B C)
  (hSel : 𝓕.selmerGroup = 𝓖.selmerGroup.comap
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology))
  {X : Type*} [AddCommGroup X] {e : X →+ H0 G C} {N : AddSubgroup X}

include hSel in
/-- **Classes in the image of the connecting map are Selmer**: they vanish in `H¹(G, B)`. -/
theorem explicitDelta0_mem_selmerGroup (x : H0 G C) : S.explicitDelta0 x ∈ 𝓕.selmerGroup := by
  have h : S.explicitDelta0 x ∈ S.explicitDelta0.range := ⟨x, rfl⟩
  rw [S.explicitLongExact_H1A, AddMonoidHom.mem_ker] at h
  rw [hSel, AddSubgroup.mem_comap, h]
  exact zero_mem _

/-- **The first map of the descent sequence**, `X ⧸ N → Sel(A)`: the connecting map
`H⁰(G, C) → H¹(G, A)` read through `e : X → H⁰(G, C)`, on the quotient by a subgroup `N` of its
kernel. -/
def descentConnecting (hN : N ≤ (S.explicitDelta0.comp e).ker) : X ⧸ N →+ 𝓕.selmerGroup :=
  (QuotientAddGroup.lift N (S.explicitDelta0.comp e) hN).codRestrict _ fun x ↦ by
    induction x using QuotientAddGroup.induction_on with
    | _ x => exact explicitDelta0_mem_selmerGroup S hSel (e x)

/-- `descentConnecting` sends the class of `x` to the connecting class of `e x`. -/
@[simp]
theorem coe_descentConnecting_mk (hN : N ≤ (S.explicitDelta0.comp e).ker) (x : X) :
    (descentConnecting S hSel hN (QuotientAddGroup.mk x) : H1 G A) = S.explicitDelta0 (e x) :=
  (rfl)

/-- **Exactness on the left**: `X ⧸ N → Sel(A)` is injective when `N` is the whole kernel of the
connecting map. For `N` the image of the invariants of `B` this holds by
`DiscreteShortExact.ker_explicitDelta0_comp`. -/
theorem descentConnecting_injective (hN : (S.explicitDelta0.comp e).ker = N) :
    Function.Injective (descentConnecting S hSel hN.ge) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    rw [QuotientAddGroup.eq_zero_iff, ← hN]
    exact congrArg Subtype.val hx

variable [ContinuousSMul G C]

/-- **The second map of the descent sequence**, from `Sel(A)` to the kernel of
`Sel(B) → H¹(G, C)`, induced by the inclusion `A → B`. -/
def descentMap : 𝓕.selmerGroup →+
    ((explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).comp
      𝓖.selmerGroup.subtype).ker :=
  (((explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).comp
    𝓕.selmerGroup.subtype).codRestrict 𝓖.selmerGroup fun c ↦ hSel.le c.property).codRestrict _
      fun c ↦ S.explicitLongExact_H1B.le ⟨c, rfl⟩

/-- `descentMap` is induced by the inclusion `A → B`. -/
@[simp]
theorem coe_descentMap (c : 𝓕.selmerGroup) :
    ((descentMap S hSel c : 𝓖.selmerGroup) : H1 G B) =
      explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology c :=
  (rfl)

/-- **Exactness in the middle**: a Selmer class of `A` dies in `Sel(B)` exactly when it is a
connecting class. -/
theorem exact_descentConnecting_descentMap (he : Function.Surjective e)
    (hN : N ≤ (S.explicitDelta0.comp e).ker) :
    Function.Exact (descentConnecting S hSel hN) (descentMap S hSel) := by
  intro c
  rw [← Subtype.val_inj, ← Subtype.val_inj, coe_descentMap]
  refine (S.exact_lift_explicitDelta0_comp he hN (c : H1 G A)).trans ?_
  exact exists_congr fun _ ↦ ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩

/-- **Exactness on the right**: a Selmer class of `B` which dies in `H¹(G, C)` comes from a Selmer
class of `A`. -/
theorem descentMap_surjective : Function.Surjective (descentMap S hSel) := by
  rintro ⟨⟨b, hb⟩, hbC⟩
  obtain ⟨a, rfl⟩ := S.explicitLongExact_H1B.ge hbC
  exact ⟨⟨a, hSel.ge hb⟩, rfl⟩

end Descent

end TauCeti.ContCohomology.SelmerStructure
