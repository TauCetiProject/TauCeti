/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.EnhancementGroup
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.ContinuousAut.ClosedSubgroup
import Mathlib.Topology.LocalAtTarget
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Constructions.Basic

/-!
# Component groups of centralizers lifted to a covering group

Let `ψ : D →* L` be a homomorphism, thought of as a Langlands parameter with values in an L-group
`L = G^∨ ⋊ W`, and let `p : H →* L` be a homomorphism of topological groups, thought of as the
composite of an isogeny `H → G^∨` with the inclusion of `G^∨`. This file studies the group

`S_ψ⁺ = {h | p h commutes with the values of ψ}`

and its component group `π₀(S_ψ⁺)`, with the homomorphism from `π₀(Z⁺)`, where `Z⁺` is the preimage
of the centre of `L`. For the L-group of a reductive group `G` over a local field with Weil group
`W`, two cases occur in the classification of the representations of `G` and its inner forms.

* If `p` is the inclusion of `G^∨`, then `S_ψ⁺` is the centralizer `S_ψ` of `ψ` in `G^∨` and `Z⁺`
  is `Z(G^∨)^W`, by `SemidirectProduct.inl_mem_center_iff`. The irreducible representations of
  `π₀(S_ψ)` are the enhancements of `ψ` for pure inner twists.
* If `Z` is a finite central subgroup of `G` and `H` is the dual group of `G / Z`, then `S_ψ⁺` and
  `Z⁺` are the groups that Kaletha denotes in this way. The irreducible representations of
  `π₀(S_ψ⁺)` are the enhancements of `ψ` for rigid inner twists realized by `Z`.

In both cases the image of `π₀(Z⁺)` is central, so an irreducible representation of `π₀(S_ψ⁺)` has
a central character on `π₀(Z⁺)`. The quotient of `π₀(S_ψ⁺)` by this image does not depend on `p`:
it is the enhancement group `MonoidHom.EnhancementGroup` of `ψ`. The proof needs that `S_ψ⁺ → S_ψ`
maps the identity component onto the identity component. This holds if `p` is an embedding, and if
`p` is open onto its image and `S_ψ⁺` is locally connected, for example a Lie group.

## Main definitions

* `MonoidHom.liftedCentralizer`: the group `S_ψ⁺`.
* `MonoidHom.LiftedComponentGroup`: its component group `π₀(S_ψ⁺)`.
* `MonoidHom.centralComponentHom`: the homomorphism `π₀(Z⁺) →* π₀(S_ψ⁺)`.
* `MonoidHom.liftedComponentGroupMap`: the homomorphism of component groups for a further covering
  `H' → H`.
* `MonoidHom.liftedComponentGroupConj`: the isomorphism of component groups given by conjugation.
* `MonoidHom.liftedComponentGroupQuotientEquiv`: the isomorphism from the quotient of `π₀(S_ψ⁺)` by
  the image of `π₀(Z⁺)` to the enhancement group of `ψ`.

## Main results

* `MonoidHom.range_centralComponentHom_le_center`: the image of `π₀(Z⁺)` is central if `H` is
  connected.
* `MonoidHom.ker_liftedComponentGroupMap`: if `q : H' → H` maps the identity component of the lifted
  centralizer onto the identity component, the kernel of the map on component groups is the image of
  the kernel of `q`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §§1, 5.4.
-/

public section

open Topology

namespace MonoidHom

variable {D H H' L W : Type*} [Group D] [Group H] [Group H'] [Group L] [Group W]

/-! ### The lifted centralizer -/

section Defs

variable (ψ : D →* L) (p : H →* L)

/-- The **lifted centralizer** `S_ψ⁺` of a homomorphism `ψ : D →* L` along `p : H →* L`: the
elements of `H` whose image in `L` commutes with the values of `ψ`. -/
def liftedCentralizer : Subgroup H :=
  (Subgroup.centralizer (Set.range ψ)).comap p

/-- The lifted centralizer is the preimage of the centralizer of the values of `ψ`. -/
theorem liftedCentralizer_def :
    ψ.liftedCentralizer p = (Subgroup.centralizer (Set.range ψ)).comap p :=
  (rfl)

variable {ψ p} in
@[simp]
theorem mem_liftedCentralizer_iff {h : H} :
    h ∈ ψ.liftedCentralizer p ↔ ∀ d, Commute (p h) (ψ d) := by
  simp [liftedCentralizer, Subgroup.mem_centralizer_iff, commute_iff_eq, eq_comm]

/-- The lifted centralizer along a composite is the preimage of the lifted centralizer. -/
theorem liftedCentralizer_comp (q : H' →* H) :
    ψ.liftedCentralizer (p.comp q) = (ψ.liftedCentralizer p).comap q := by
  ext
  simp

/-- The preimage of the centre lies in the lifted centralizer. -/
theorem comap_center_le_liftedCentralizer :
    (Subgroup.center L).comap p ≤ ψ.liftedCentralizer p :=
  fun _ hz ↦ mem_liftedCentralizer_iff.mpr fun d ↦ (Subgroup.mem_center_iff.mp hz (ψ d)).symm

/-- If only central elements centralize `ψ`, its lifted centralizer is the preimage of the
centre. -/
theorem liftedCentralizer_eq_comap_center
    (hψ : Subgroup.centralizer (Set.range ψ) = Subgroup.center L) :
    ψ.liftedCentralizer p = (Subgroup.center L).comap p := by
  rw [liftedCentralizer_def, hψ]

/-- The lifted centralizer is closed if `p` is continuous and `L` is Hausdorff. -/
theorem isClosed_liftedCentralizer [TopologicalSpace H] [TopologicalSpace L]
    [SeparatelyContinuousMul L] [T2Space L] (hp : Continuous p) :
    IsClosed (ψ.liftedCentralizer p : Set H) :=
  (Set.isClosed_centralizer _).preimage hp

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- The **lifted component group** `π₀(S_ψ⁺)`: the group of connected components of the lifted
centralizer. -/
abbrev LiftedComponentGroup : Type _ :=
  ψ.liftedCentralizer p ⧸ Subgroup.connectedComponentOfOne (ψ.liftedCentralizer p)

/-- The homomorphism `π₀(Z⁺) →* π₀(S_ψ⁺)` induced by the inclusion of the preimage `Z⁺` of the
centre of `L`. -/
def centralComponentHom :
    (Subgroup.center L).comap p ⧸ Subgroup.connectedComponentOfOne ((Subgroup.center L).comap p) →*
      ψ.LiftedComponentGroup p :=
  QuotientGroup.map _ _ (Subgroup.inclusion (ψ.comap_center_le_liftedCentralizer p)) <|
    Subgroup.map_le_iff_le_comap.mp <| Subgroup.map_connectedComponentOfOne_le <|
      continuous_inclusion (ψ.comap_center_le_liftedCentralizer p)

@[simp]
theorem centralComponentHom_mk (z : (Subgroup.center L).comap p) :
    ψ.centralComponentHom p z =
      (Subgroup.inclusion (ψ.comap_center_le_liftedCentralizer p) z : ψ.LiftedComponentGroup p) :=
  (rfl)

/-- The image of `π₀(Z⁺)` in `π₀(S_ψ⁺)` is the image of `Z⁺`. -/
theorem range_centralComponentHom :
    (ψ.centralComponentHom p).range =
      (((Subgroup.center L).comap p).subgroupOf (ψ.liftedCentralizer p)).map
        (QuotientGroup.mk' (Subgroup.connectedComponentOfOne (ψ.liftedCentralizer p))) := by
  -- The inclusion of `Z⁺` and `centralComponentHom` form a commuting square with the projections
  -- to the component groups. Compare the images of all of `Z⁺` along its two sides.
  calc (ψ.centralComponentHom p).range
      = ((⊤ : Subgroup ((Subgroup.center L).comap p)).map (QuotientGroup.mk' _)).map
          (ψ.centralComponentHom p) := by
        rw [← range_eq_map (QuotientGroup.mk' _), QuotientGroup.range_mk', ← range_eq_map]
    _ = ((⊤ : Subgroup ((Subgroup.center L).comap p)).map
          (Subgroup.inclusion (ψ.comap_center_le_liftedCentralizer p))).map
            (QuotientGroup.mk' _) := by
        rw [centralComponentHom, Subgroup.map_quotientGroupMap_map_mk']
    _ = _ := by rw [← range_eq_map, Subgroup.inclusion_range]

instance normal_range_centralComponentHom : (ψ.centralComponentHom p).range.Normal := by
  rw [range_centralComponentHom]
  exact Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

variable {ψ p} in
/-- If `H` is connected, an element `z` of `Z⁺` and its conjugates in `H` have the same class in
`π₀(S_ψ⁺)`. -/
theorem liftedComponentGroup_mk_eq_of_eq_conj [PreconnectedSpace H] {z w : ψ.liftedCentralizer p}
    (hz : (z : H) ∈ (Subgroup.center L).comap p) (h : H) (hw : (w : H) = h * z * h⁻¹) :
    (w : ψ.LiftedComponentGroup p) = z := by
  -- Conjugating `z` is a continuous map from `H` to `S_ψ⁺`, and `π₀(S_ψ⁺)` is totally disconnected.
  let c (g : H) : ψ.liftedCentralizer p :=
    ⟨g * z * g⁻¹, ψ.comap_center_le_liftedCentralizer p <|
      (inferInstance : ((Subgroup.center L).comap p).Normal).conj_mem _ hz g⟩
  have hc : Continuous c := by fun_prop
  have hw' : c h = w := Subtype.ext hw.symm
  have hz' : c 1 = z := Subtype.ext (by simp [c])
  rw [← hw', ← hz']
  exact (isPreconnected_range (QuotientGroup.continuous_mk.comp hc)).subsingleton ⟨h, rfl⟩ ⟨1, rfl⟩

/-- **The image of `π₀(Z⁺)` in `π₀(S_ψ⁺)` is central** if `H` is connected. So an irreducible
representation of `π₀(S_ψ⁺)` has a central character on `π₀(Z⁺)`. -/
theorem range_centralComponentHom_le_center [PreconnectedSpace H] :
    (ψ.centralComponentHom p).range ≤ Subgroup.center (ψ.LiftedComponentGroup p) := by
  rw [range_centralComponentHom]
  rintro _ ⟨z, hz, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H x =>
    rw [← mul_inv_eq_iff_eq_mul, QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    exact liftedComponentGroup_mk_eq_of_eq_conj hz x (by simp)

end Defs

/-! ### Coverings of the source -/

section Covering

variable (ψ : D →* L) (p : H →* L) (q : H' →* H)

/-- The restriction of `q : H' →* H` to the lifted centralizers of `ψ` along `p ∘ q` and `p`. This
is `MonoidHom.subgroupComap`, with its source written as a lifted centralizer: the two subgroups
agree by `MonoidHom.liftedCentralizer_comp`, but only after unfolding
`MonoidHom.liftedCentralizer`. -/
def liftedCentralizerMap : ψ.liftedCentralizer (p.comp q) →* ψ.liftedCentralizer p :=
  q.subgroupComap (ψ.liftedCentralizer p)

@[simp]
theorem coe_liftedCentralizerMap (h : ψ.liftedCentralizer (p.comp q)) :
    (ψ.liftedCentralizerMap p q h : H) = q h :=
  (rfl)

variable {q}

theorem liftedCentralizerMap_surjective (hq : Function.Surjective q) :
    Function.Surjective (ψ.liftedCentralizerMap p q) :=
  q.subgroupComap_surjective (ψ.liftedCentralizer p) hq

theorem continuous_liftedCentralizerMap [TopologicalSpace H] [TopologicalSpace H']
    (hq : Continuous q) :
    Continuous (ψ.liftedCentralizerMap p q) :=
  hq.restrictPreimage (s := (ψ.liftedCentralizer p : Set H))

variable [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace H'] [IsTopologicalGroup H']

/-- If `q` is open and the lifted centralizer along `p ∘ q` is locally connected, then `q` maps the
identity component of this centralizer onto that of the lifted centralizer along `p`. -/
theorem map_liftedCentralizerMap_connectedComponentOfOne
    [LocallyConnectedSpace (ψ.liftedCentralizer (p.comp q))] (hq : Continuous q)
    (ho : IsOpenMap q) :
    (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerMap p q) =
      Subgroup.connectedComponentOfOne (ψ.liftedCentralizer p) :=
  Subgroup.map_connectedComponentOfOne_eq_of_isOpenMap (ψ.continuous_liftedCentralizerMap p hq)
    (ho.restrictPreimage (ψ.liftedCentralizer p : Set H))

/-- The homomorphism of lifted component groups induced by a continuous homomorphism
`q : H' →* H`. If `H` is the dual group of `G / Z` and `H'` is that of `G / Z'` for finite central
subgroups `Z ≤ Z'` of `G`, it compares the enhancements of `ψ` for rigid inner twists realized by
`Z` with those for rigid inner twists realized by `Z'`. -/
def liftedComponentGroupMap (hq : Continuous q) :
    ψ.LiftedComponentGroup (p.comp q) →* ψ.LiftedComponentGroup p :=
  QuotientGroup.map _ _ (ψ.liftedCentralizerMap p q) <| Subgroup.map_le_iff_le_comap.mp <|
    Subgroup.map_connectedComponentOfOne_le (ψ.continuous_liftedCentralizerMap p hq)

@[simp]
theorem liftedComponentGroupMap_mk (hq : Continuous q) (h : ψ.liftedCentralizer (p.comp q)) :
    ψ.liftedComponentGroupMap p hq h = (ψ.liftedCentralizerMap p q h : ψ.LiftedComponentGroup p) :=
  (rfl)

/-- The map of lifted component groups for the identity of `H` is the identity. Its source is
written with `p ∘ id`, which is equal to `p` by definition. -/
@[simp]
theorem liftedComponentGroupMap_id :
    ψ.liftedComponentGroupMap p (q := MonoidHom.id H) continuous_id =
      MonoidHom.id (ψ.LiftedComponentGroup p) := by
  refine MonoidHom.ext fun x ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H x =>
    -- `p ∘ id` is `p` by definition, so `x` is also an element of the lifted centralizer along `p`.
    have hx : ψ.liftedCentralizerMap p (MonoidHom.id H) x = (x : ψ.liftedCentralizer p) :=
      Subtype.ext (by rw [coe_liftedCentralizerMap, id_apply])
    rw [liftedComponentGroupMap_mk, hx]
    exact (id_apply _ _).symm

/-- The maps of lifted component groups for `q : H' → H` and `r : H'' → H'` compose to the map for
`q ∘ r`. The source for `q ∘ r` is written with `p ∘ (q ∘ r)` on one side and with `(p ∘ q) ∘ r` on
the other, which are equal by definition. -/
theorem liftedComponentGroupMap_comp {H'' : Type*} [Group H''] [TopologicalSpace H'']
    [IsTopologicalGroup H''] {r : H'' →* H'} (hq : Continuous q) (hr : Continuous r) :
    ψ.liftedComponentGroupMap p (q := q.comp r) (hq.comp hr) =
      (ψ.liftedComponentGroupMap p hq).comp (ψ.liftedComponentGroupMap (p.comp q) hr) := by
  ext x
  simp only [comp_apply, QuotientGroup.mk'_apply, liftedComponentGroupMap_mk]
  exact congrArg _ (Subtype.ext (by simp only [coe_liftedCentralizerMap, comp_apply]))

/-- The map of lifted component groups for `q : H' → H` sends the image in `π₀(S_ψ⁺)` of a class in
`π₀(Z⁺)` to the image of its class under `q`. -/
theorem liftedComponentGroupMap_centralComponentHom_mk (hq : Continuous q)
    (z : (Subgroup.center L).comap (p.comp q)) :
    ψ.liftedComponentGroupMap p hq (ψ.centralComponentHom (p.comp q) z) =
      ψ.centralComponentHom p
        ((⟨q z, z.property⟩ : (Subgroup.center L).comap p) :
          _ ⧸ Subgroup.connectedComponentOfOne ((Subgroup.center L).comap p)) := by
  simp only [centralComponentHom_mk, liftedComponentGroupMap_mk]
  exact congrArg _ (Subtype.ext (by simp))

theorem liftedComponentGroupMap_surjective (hq : Continuous q) (hs : Function.Surjective q) :
    Function.Surjective (ψ.liftedComponentGroupMap p hq) :=
  QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp (ψ.liftedCentralizerMap_surjective p hs)) _

/-- The kernel of the map of component groups for `q : H' → H` is the image of the kernel of `q`,
if `q` maps the identity component of the lifted centralizer onto the identity component, for
instance under the assumptions of `MonoidHom.map_liftedCentralizerMap_connectedComponentOfOne`. -/
theorem ker_liftedComponentGroupMap (hq : Continuous q)
    (hc : (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerMap p q) =
      Subgroup.connectedComponentOfOne (ψ.liftedCentralizer p)) :
    (ψ.liftedComponentGroupMap p hq).ker =
      (q.ker.subgroupOf (ψ.liftedCentralizer (p.comp q))).map (QuotientGroup.mk' _) := by
  have hker : (ψ.liftedCentralizerMap p q).ker =
      q.ker.subgroupOf (ψ.liftedCentralizer (p.comp q)) := by
    ext
    simp [Subgroup.mem_subgroupOf, Subtype.ext_iff]
  rw [liftedComponentGroupMap, QuotientGroup.ker_map, ← hc, Subgroup.comap_map_eq, hker,
    Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]

end Covering

/-! ### Conjugation

This section is adapted from the conjugation section of
`TauCeti.RepresentationTheory.Langlands.EnhancementGroup`: the definitions
`MonoidHom.liftedCentralizerConj` and `MonoidHom.liftedComponentGroupConj` and their lemmas are
modelled on `MonoidHom.centralizerConj`, `MonoidHom.enhancementGroupConj` and the lemmas there. The
two constructions are compared in `MonoidHom.liftedComponentGroupToEnhancementGroup_conj`. -/

section Conjugation

variable [TopologicalSpace H] [IsTopologicalGroup H] {ψ ψ' ψ'' : D →* L} (p : H →* L)

/-- If `ψ'` is the conjugate of `ψ` by `p h`, conjugation by `h` as an isomorphism of topological
groups from the lifted centralizer of `ψ` to that of `ψ'`. -/
def liftedCentralizerConj (h : H) (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') :
    ψ.liftedCentralizer p ≃ₜ* ψ'.liftedCentralizer p :=
  TauCeti.ContinuousAut.conjOfSubgroups h fun x ↦ by
    subst hψ
    simp only [mem_liftedCentralizer_iff]
    refine forall_congr' fun d ↦ ?_
    rw [← Commute.conj_iff (p h) (a := p (h⁻¹ * x * h))]
    simp [mul_assoc]

@[simp]
theorem coe_liftedCentralizerConj_apply (h : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') (z : ψ.liftedCentralizer p) :
    (liftedCentralizerConj p h hψ z : H) = h * z * h⁻¹ :=
  TauCeti.ContinuousAut.coe_conjOfSubgroups_apply h _ z

@[simp]
theorem coe_liftedCentralizerConj_symm_apply (h : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') (z : ψ'.liftedCentralizer p) :
    ((liftedCentralizerConj p h hψ).symm z : H) = h⁻¹ * z * h :=
  TauCeti.ContinuousAut.coe_conjOfSubgroups_symm_apply h _ z

/-- Conjugation by an element `c` of the lifted centralizer of `ψ` is an inner automorphism of the
lifted centralizer. -/
theorem liftedCentralizerConj_self (c : ψ.liftedCentralizer p)
    (hψ : (MulAut.conj (p c)).toMonoidHom.comp ψ = ψ) :
    liftedCentralizerConj p (c : H) hψ = TauCeti.ContinuousAut.conj c := by
  ext z
  simp

/-- Conjugation by the identity is the identity of the lifted centralizer. -/
@[simp]
theorem liftedCentralizerConj_one (hψ : (MulAut.conj (p 1)).toMonoidHom.comp ψ = ψ) :
    liftedCentralizerConj p 1 hψ = ContinuousMulEquiv.refl (ψ.liftedCentralizer p) := by
  ext z
  simp

/-- Conjugation by `h` and then by `h'` is conjugation by `h' * h` on lifted centralizers. -/
theorem liftedCentralizerConj_trans (h h' : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ')
    (hψ' : (MulAut.conj (p h')).toMonoidHom.comp ψ' = ψ'') :
    (liftedCentralizerConj p h hψ).trans (liftedCentralizerConj p h' hψ') =
      liftedCentralizerConj p (h' * h) (by rw [← hψ', ← hψ]; ext; simp [mul_assoc]) := by
  ext z
  simp [mul_assoc]

/-- The inverse of conjugation by `h` is conjugation by `h⁻¹` on lifted centralizers. -/
theorem liftedCentralizerConj_symm (h : H) (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') :
    (liftedCentralizerConj p h hψ).symm =
      liftedCentralizerConj p h⁻¹ (by rw [← hψ]; ext; simp [mul_assoc]) := by
  ext z
  simp

/-- If `ψ'` is the conjugate of `ψ` by `p h`, conjugation by `h` as an isomorphism of lifted
component groups. So `π₀(S_ψ⁺)` depends, up to isomorphism, only on the conjugacy class of `ψ` under
the image of `p`, which is the dual group `G^∨` in the cases of the module docstring. -/
def liftedComponentGroupConj (h : H) (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') :
    ψ.LiftedComponentGroup p ≃* ψ'.LiftedComponentGroup p :=
  QuotientGroup.congr _ _ (liftedCentralizerConj p h hψ).toMulEquiv
    (ContinuousMulEquiv.map_connectedComponentOfOne _)

@[simp]
theorem liftedComponentGroupConj_mk (h : H) (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ')
    (z : ψ.liftedCentralizer p) :
    liftedComponentGroupConj p h hψ z =
      (liftedCentralizerConj p h hψ z : ψ'.LiftedComponentGroup p) :=
  (rfl)

@[simp]
theorem liftedComponentGroupConj_symm_mk (h : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') (z : ψ'.liftedCentralizer p) :
    (liftedComponentGroupConj p h hψ).symm z =
      ((liftedCentralizerConj p h hψ).symm z : ψ.LiftedComponentGroup p) := by
  rw [MulEquiv.symm_apply_eq, liftedComponentGroupConj_mk, ContinuousMulEquiv.apply_symm_apply]

/-- The inverse of conjugation by `h` is conjugation by `h⁻¹` on lifted component groups. -/
theorem liftedComponentGroupConj_symm (h : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ') :
    (liftedComponentGroupConj p h hψ).symm =
      liftedComponentGroupConj p h⁻¹ (by rw [← hψ]; ext; simp [mul_assoc]) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [liftedCentralizerConj_symm]

/-- Conjugation by an element of the lifted centralizer of `ψ` is an inner automorphism of the
lifted component group. -/
theorem liftedComponentGroupConj_self (c : ψ.liftedCentralizer p)
    (hψ : (MulAut.conj (p c)).toMonoidHom.comp ψ = ψ) :
    liftedComponentGroupConj p (c : H) hψ = MulAut.conj (c : ψ.LiftedComponentGroup p) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z =>
    rw [liftedComponentGroupConj_mk, liftedCentralizerConj_self, TauCeti.ContinuousAut.conj_apply,
      MulAut.conj_apply, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]

/-- Conjugation by the identity is the identity of the lifted component group. -/
@[simp]
theorem liftedComponentGroupConj_one (hψ : (MulAut.conj (p 1)).toMonoidHom.comp ψ = ψ) :
    liftedComponentGroupConj p 1 hψ = MulEquiv.refl (ψ.LiftedComponentGroup p) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp

/-- Conjugation by `h` and then by `h'` is conjugation by `h' * h` on lifted component groups. -/
theorem liftedComponentGroupConj_trans (h h' : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ')
    (hψ' : (MulAut.conj (p h')).toMonoidHom.comp ψ' = ψ'') :
    (liftedComponentGroupConj p h hψ).trans (liftedComponentGroupConj p h' hψ') =
      liftedComponentGroupConj p (h' * h) (by rw [← hψ', ← hψ]; ext; simp [mul_assoc]) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [← liftedCentralizerConj_trans p h h' hψ hψ']

/-- The maps of lifted component groups for a continuous homomorphism `q : H' → H` are compatible
with conjugation by `h` on the source and by `q h` on the target. -/
theorem liftedComponentGroupMap_conj [TopologicalSpace H'] [IsTopologicalGroup H'] {q : H' →* H}
    (hq : Continuous q) (h : H') (hψ : (MulAut.conj (p.comp q h)).toMonoidHom.comp ψ = ψ')
    (x : ψ.LiftedComponentGroup (p.comp q)) :
    ψ'.liftedComponentGroupMap p hq (liftedComponentGroupConj (p.comp q) h hψ x) =
      liftedComponentGroupConj p (q h) hψ (ψ.liftedComponentGroupMap p hq x) := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    simp only [liftedComponentGroupConj_mk, liftedComponentGroupMap_mk]
    exact congrArg _ (Subtype.ext (by simp))

/-- Conjugation is compatible with the homomorphisms from `π₀(Z⁺)`: conjugation by `h` on `π₀(S_ψ⁺)`
is the identity on `π₀(Z⁺)` if `H` is connected. -/
theorem liftedComponentGroupConj_centralComponentHom [PreconnectedSpace H] (h : H)
    (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ')
    (z : (Subgroup.center L).comap p ⧸
      Subgroup.connectedComponentOfOne ((Subgroup.center L).comap p)) :
    liftedComponentGroupConj p h hψ (ψ.centralComponentHom p z) = ψ'.centralComponentHom p z := by
  induction z using QuotientGroup.induction_on with
  | H z =>
    simp only [centralComponentHom_mk, liftedComponentGroupConj_mk]
    exact liftedComponentGroup_mk_eq_of_eq_conj z.property h (by simp)

end Conjugation

/-! ### Comparison with the enhancement group -/

section Enhancement

variable (ψ : D →* L) {p : H →* L} {π : L →* W}

/-- The restriction of `p` to a homomorphism from the lifted centralizer of `ψ` to the centralizer
of `ψ` in the kernel of `π`, if `p` takes values in this kernel. -/
def liftedCentralizerToCentralizer (hp : p.range ≤ π.ker) :
    ψ.liftedCentralizer p →* ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) :=
  (p.comp (Subgroup.subtype _)).codRestrict _ fun h ↦ ⟨h.property, hp ⟨h, rfl⟩⟩

@[simp]
theorem coe_liftedCentralizerToCentralizer (hp : p.range ≤ π.ker) (h : ψ.liftedCentralizer p) :
    (ψ.liftedCentralizerToCentralizer hp h : L) = p h :=
  (rfl)

theorem liftedCentralizerToCentralizer_surjective (hp : p.range = π.ker) :
    Function.Surjective (ψ.liftedCentralizerToCentralizer hp.le) := by
  rintro ⟨x, hx, hx'⟩
  obtain ⟨h, rfl⟩ := hp.ge hx'
  exact ⟨⟨h, hx⟩, rfl⟩

theorem continuous_liftedCentralizerToCentralizer [TopologicalSpace H] [TopologicalSpace L]
    (hp : p.range ≤ π.ker) (hc : Continuous p) :
    Continuous (ψ.liftedCentralizerToCentralizer hp) :=
  (hc.comp continuous_subtypeVal).subtype_mk _

/-- If `p` is open onto its image, so is its restriction to lifted centralizers. -/
theorem isOpenMap_liftedCentralizerToCentralizer [TopologicalSpace H] [TopologicalSpace L]
    (hp : p.range = π.ker) (ho : IsOpenMap p.rangeRestrict) :
    IsOpenMap (ψ.liftedCentralizerToCentralizer hp.le) := by
  have hle : Subgroup.centralizer (Set.range ψ) ⊓ π.ker ≤ p.range := inf_le_right.trans hp.ge
  refine ho.of_comp_eq_comp (i := ((↑) : ψ.liftedCentralizer p → H)) (j := Subgroup.inclusion hle)
    .subtypeVal (continuous_inclusion hle) (Subgroup.inclusion_injective hle) rfl ?_
  rintro h ⟨x, hx⟩
  have hx' : (x : L) = p h := congrArg Subtype.val hx
  exact ⟨⟨h, Subgroup.mem_comap.mpr (hx' ▸ x.property.1)⟩, rfl⟩

variable [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace L] [IsTopologicalGroup L]

/-- If `p` is open onto its image and the lifted centralizer is locally connected, for instance a
Lie group, then `p` maps its identity component onto that of the centralizer. -/
theorem map_liftedCentralizerToCentralizer_connectedComponentOfOne_of_isOpenMap
    [LocallyConnectedSpace (ψ.liftedCentralizer p)] (hp : p.range = π.ker) (hc : Continuous p)
    (ho : IsOpenMap p.rangeRestrict) :
    (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerToCentralizer hp.le) =
      Subgroup.connectedComponentOfOne _ :=
  Subgroup.map_connectedComponentOfOne_eq_of_isOpenMap
    (ψ.continuous_liftedCentralizerToCentralizer hp.le hc)
    (ψ.isOpenMap_liftedCentralizerToCentralizer hp ho)

/-- If `p` is an embedding, for instance the inclusion of the normal factor of a semidirect product,
then it maps the identity component of the lifted centralizer onto that of the centralizer. -/
theorem map_liftedCentralizerToCentralizer_connectedComponentOfOne_of_isEmbedding
    (hp : p.range = π.ker) (he : IsEmbedding p) :
    (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerToCentralizer hp.le) =
      Subgroup.connectedComponentOfOne _ := by
  have hi : IsEmbedding (ψ.liftedCentralizerToCentralizer hp.le) :=
    .of_comp (ψ.continuous_liftedCentralizerToCentralizer hp.le he.continuous)
      continuous_subtypeVal (he.comp .subtypeVal)
  let e : ψ.liftedCentralizer p ≃ₜ* ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) :=
    { MulEquiv.ofBijective (ψ.liftedCentralizerToCentralizer hp.le)
        ⟨hi.injective, ψ.liftedCentralizerToCentralizer_surjective hp⟩,
      hi.toHomeomorphOfSurjective (ψ.liftedCentralizerToCentralizer_surjective hp) with }
  -- The homomorphism underlying `e` is `liftedCentralizerToCentralizer`, by the definition of `e`.
  exact e.map_connectedComponentOfOne

/-- The homomorphism from the lifted component group `π₀(S_ψ⁺)` to the enhancement group of `ψ`. -/
def liftedComponentGroupToEnhancementGroup (hp : p.range ≤ π.ker) (hc : Continuous p) :
    ψ.LiftedComponentGroup p →* ψ.EnhancementGroup π :=
  QuotientGroup.map _ _ (ψ.liftedCentralizerToCentralizer hp) <| Subgroup.map_le_iff_le_comap.mp <|
    (Subgroup.map_connectedComponentOfOne_le
      (ψ.continuous_liftedCentralizerToCentralizer hp hc)).trans
        (ψ.connectedComponentOfOne_le_enhancementKernel π)

@[simp]
theorem liftedComponentGroupToEnhancementGroup_mk (hp : p.range ≤ π.ker) (hc : Continuous p)
    (h : ψ.liftedCentralizer p) :
    ψ.liftedComponentGroupToEnhancementGroup hp hc h =
      (ψ.liftedCentralizerToCentralizer hp h : ψ.EnhancementGroup π) :=
  (rfl)

/-- The homomorphism to the enhancement group is trivial on the image of `π₀(Z⁺)`. -/
@[simp]
theorem liftedComponentGroupToEnhancementGroup_centralComponentHom (hp : p.range ≤ π.ker)
    (hc : Continuous p) (z : (Subgroup.center L).comap p ⧸
      Subgroup.connectedComponentOfOne ((Subgroup.center L).comap p)) :
    ψ.liftedComponentGroupToEnhancementGroup hp hc (ψ.centralComponentHom p z) = 1 := by
  induction z using QuotientGroup.induction_on with
  | H z =>
    rw [centralComponentHom_mk, liftedComponentGroupToEnhancementGroup_mk, QuotientGroup.eq_one_iff]
    exact mem_enhancementKernel_of_mem_center z.property

/-- The homomorphisms to the enhancement group are compatible with the map of lifted component
groups for a continuous homomorphism `q : H' → H`. -/
@[simp]
theorem liftedComponentGroupToEnhancementGroup_liftedComponentGroupMap [TopologicalSpace H']
    [IsTopologicalGroup H'] {q : H' →* H} (hp : p.range ≤ π.ker) (hc : Continuous p)
    (hq : Continuous q) (x : ψ.LiftedComponentGroup (p.comp q)) :
    ψ.liftedComponentGroupToEnhancementGroup hp hc (ψ.liftedComponentGroupMap p hq x) =
      ψ.liftedComponentGroupToEnhancementGroup (p := p.comp q)
        ((range_comp p q).trans_le ((Subgroup.map_le_range p _).trans hp)) (hc.comp hq) x := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    simp only [liftedComponentGroupMap_mk, liftedComponentGroupToEnhancementGroup_mk]
    exact congrArg _ (Subtype.ext (by simp))

/-- The homomorphism to the enhancement group is compatible with conjugation. -/
theorem liftedComponentGroupToEnhancementGroup_conj {ψ' : D →* L} (hp : p.range ≤ π.ker)
    (hc : Continuous p) (h : H) (hψ : (MulAut.conj (p h)).toMonoidHom.comp ψ = ψ')
    (x : ψ.LiftedComponentGroup p) :
    ψ'.liftedComponentGroupToEnhancementGroup hp hc (liftedComponentGroupConj p h hψ x) =
      enhancementGroupConj π (p h) hψ (ψ.liftedComponentGroupToEnhancementGroup hp hc x) := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    simp only [liftedComponentGroupConj_mk, liftedComponentGroupToEnhancementGroup_mk,
      enhancementGroupConj_mk]
    exact congrArg _ (Subtype.ext (by simp))

theorem liftedComponentGroupToEnhancementGroup_surjective (hp : p.range = π.ker)
    (hc : Continuous p) :
    Function.Surjective (ψ.liftedComponentGroupToEnhancementGroup hp.le hc) :=
  QuotientGroup.map_surjective_of_surjective _ _ _
    (QuotientGroup.mk_surjective.comp (ψ.liftedCentralizerToCentralizer_surjective hp)) _

/-- The kernel of `π₀(S_ψ⁺) → S_ψ / (S_ψ)° Z` is the image of `π₀(Z⁺)`, if `p` maps the identity
component of the lifted centralizer onto that of the centralizer. -/
theorem ker_liftedComponentGroupToEnhancementGroup (hp : p.range ≤ π.ker) (hc : Continuous p)
    (h₀ : (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerToCentralizer hp) =
      Subgroup.connectedComponentOfOne _) :
    (ψ.liftedComponentGroupToEnhancementGroup hp hc).ker = (ψ.centralComponentHom p).range := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · induction x using QuotientGroup.induction_on with
    | H x =>
      rw [mem_ker, liftedComponentGroupToEnhancementGroup_mk, QuotientGroup.eq_one_iff,
        mem_enhancementKernel_iff, ← h₀] at hx
      obtain ⟨_, ⟨c, hc, rfl⟩, u, hu, hcu⟩ := hx
      -- `x = c * z` with `c` in the identity component and `p z = u` central.
      have hz : p (c⁻¹ * x : ψ.liftedCentralizer p) ∈ Subgroup.center L := by
        have := congrArg Subtype.val hcu
        rw [Subgroup.coe_mul, coe_liftedCentralizerToCentralizer,
          coe_liftedCentralizerToCentralizer] at this
        rwa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ← this, inv_mul_cancel_left]
      rw [range_centralComponentHom]
      exact ⟨c⁻¹ * x, hz, QuotientGroup.eq.mpr (by simpa using
        (Subgroup.normal_connectedComponentOfOne.conj_mem c hc x⁻¹))⟩
  · rintro _ ⟨z, rfl⟩
    exact ψ.liftedComponentGroupToEnhancementGroup_centralComponentHom hp hc z

/-- **The quotient of `π₀(S_ψ⁺)` by the image of `π₀(Z⁺)` is the enhancement group of `ψ`.** Here
`p` maps `H` onto the kernel of `π`, and the identity component of the lifted centralizer onto that
of the centralizer. The last condition holds if `p` is an embedding, and if `p` is open onto its
image and the lifted centralizer is locally connected. -/
noncomputable def liftedComponentGroupQuotientEquiv (hp : p.range = π.ker) (hc : Continuous p)
    (h₀ : (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerToCentralizer hp.le) =
      Subgroup.connectedComponentOfOne _) :
    ψ.LiftedComponentGroup p ⧸ (ψ.centralComponentHom p).range ≃* ψ.EnhancementGroup π :=
  QuotientGroup.liftEquiv _ (ψ.liftedComponentGroupToEnhancementGroup_surjective hp hc)
    (ψ.ker_liftedComponentGroupToEnhancementGroup hp.le hc h₀).symm

@[simp]
theorem liftedComponentGroupQuotientEquiv_mk (hp : p.range = π.ker) (hc : Continuous p)
    (h₀ : (Subgroup.connectedComponentOfOne _).map (ψ.liftedCentralizerToCentralizer hp.le) =
      Subgroup.connectedComponentOfOne _) (x : ψ.LiftedComponentGroup p) :
    ψ.liftedComponentGroupQuotientEquiv hp hc h₀ x =
      ψ.liftedComponentGroupToEnhancementGroup hp.le hc x :=
  (rfl)

end Enhancement

end MonoidHom
