/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactness.SigmaCompact
public import TauCeti.RepresentationTheory.Langlands.EnhancementGroup
public import TauCeti.Topology.Algebra.Group.Connected

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Topology.Algebra.Group.OpenMapping
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Component groups of parameters relative to a normal subgroup

Let `π : L →* W` be a homomorphism from a topological group, thought of as the projection of an
L-group `L = G^∨ ⋊ W_F` onto the Weil group, let `ψ : D →* L` be a homomorphism, thought of as a
Langlands parameter, and let `S_ψ` be the centralizer of `ψ` in the kernel `G^∨` of `π`. For a
normal subgroup `N` of `L`, this file studies the quotient

`S_ψ / (S_ψ ∩ N)°`

by the identity component of `S_ψ ∩ N`. For `N` the derived group of `G^∨` it is the group `S_ψ^♮`
whose irreducible algebraic representations label the members of the L-packets of the extended pure
inner twists of `G`. It is in general not finite: it contains the centre `Z(G^∨)^{W_F}` up to a
finite group, and the central character of a label records the inner twist. For `N = G^∨` the
quotient is the component group `π₀(S_ψ)`, and for `N = 1` it is `S_ψ`.

Kaletha defines `S_ψ^♮` through the simply connected cover `p` of the derived group: he divides
`S_ψ` by the image of the identity component of the group of points of the cover that are fixed by
the lifted adjoint action of `ψ`. This group lies in `p⁻¹(S_ψ)`, and
`MonoidHom.relativeEnhancementKernel_range_eq` shows that the image of the identity component of
`p⁻¹(S_ψ)` is `(S_ψ ∩ N)°`. The definition here does not mention the cover.

The quotient of `S_ψ^♮` by the image of `Z(G^∨)^{W_F}` is the enhancement group
`S_ψ / (S_ψ° Z(G^∨)^{W_F})` of `MonoidHom.EnhancementGroup`
(`MonoidHom.ker_relativeEnhancementGroupMap`). So the representations of `S_ψ^♮` that are trivial on
the centre, which belong to the trivial inner twist, are the enhancements of `ψ`. The proof uses
that `G^∨` is the product of its derived group and of a central subgroup, with finite intersection.

## Main definitions

* `MonoidHom.relativeEnhancementKernel`: the subgroup `(S_ψ ∩ N)°` of `S_ψ`.
* `MonoidHom.RelativeEnhancementGroup`: the quotient `S_ψ / (S_ψ ∩ N)°`.
* `MonoidHom.relativeEnhancementCenterHom`: the homomorphism from `Z(L) ∩ ker π`.
* `MonoidHom.relativeEnhancementGroupMap`: the projection onto the enhancement group.
* `MonoidHom.relativeEnhancementGroupConj`: the isomorphism given by conjugation.

## Main results

* `MonoidHom.relativeEnhancementKernel_range_eq`: the description through a cover of `N`.
* `MonoidHom.ker_relativeEnhancementGroupMap`: the kernel of the projection onto the enhancement
  group is the image of `Z(L) ∩ ker π`.
* `MonoidHom.relativeEnhancementCenterHom_surjective_iff`: this image is everything exactly when the
  enhancement group is trivial.
* `MonoidHom.relativeEnhancementKernel_eq_bot_of_finite_quotient_center`: if `S_ψ` is finite modulo
  the centre, as for a discrete parameter, then `S_ψ^♮ = S_ψ`.

## References

* T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), §4, for `S_ψ^♮`.
* D. Hansen, T. Kaletha, J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), §2.3, for discrete parameters.
-/

public section

namespace MonoidHom

variable {D L W : Type*} [Group D] [Group L] [Group W] [TopologicalSpace L] [IsTopologicalGroup L]

section Defs

variable (ψ : D →* L) (π : L →* W) (N : Subgroup L)

/-- The identity component of `S_ψ ∩ N`, as a subgroup of the centralizer `S_ψ` of `ψ` in the kernel
of `π`. -/
def relativeEnhancementKernel : Subgroup ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) :=
  (Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N).ambientConnectedComponentOfOne.subgroupOf _

variable {ψ π N} in
@[simp]
theorem mem_relativeEnhancementKernel_iff
    {z : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)} :
    z ∈ ψ.relativeEnhancementKernel π N ↔
      (z : L) ∈ (Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N).ambientConnectedComponentOfOne :=
  Subgroup.mem_subgroupOf

instance normal_relativeEnhancementKernel [N.Normal] :
    (ψ.relativeEnhancementKernel π N).Normal where
  conj_mem n hn g := by
    rw [mem_relativeEnhancementKernel_iff] at hn ⊢
    refine Subgroup.mapsTo_ambientConnectedComponentOfOne
      (IsTopologicalGroup.continuous_conj (g : L)) (fun x hx ↦ ?_) (by simp) hn
    obtain ⟨hxS, hxN⟩ := Subgroup.mem_inf.mp hx
    exact Subgroup.mem_inf.mpr ⟨mul_mem (mul_mem g.property hxS) (inv_mem g.property),
      ‹N.Normal›.conj_mem x hxN g⟩

variable {N} in
/-- The subgroup `(S_ψ ∩ N)°` grows with `N`. -/
@[gcongr]
theorem relativeEnhancementKernel_mono {N' : Subgroup L} (h : N ≤ N') :
    ψ.relativeEnhancementKernel π N ≤ ψ.relativeEnhancementKernel π N' :=
  Subgroup.comap_mono <| Subgroup.le_ambientConnectedComponentOfOne <|
    (Subgroup.ambientConnectedComponentOfOne_le _).trans (inf_le_inf_left _ h)

/-- For `N` the whole group, the subgroup `(S_ψ ∩ N)°` is the identity component of `S_ψ`, and the
quotient by it is the component group of `S_ψ`. -/
@[simp]
theorem relativeEnhancementKernel_top :
    ψ.relativeEnhancementKernel π ⊤ = Subgroup.connectedComponentOfOne _ := by
  rw [relativeEnhancementKernel, inf_top_eq, Subgroup.ambientConnectedComponentOfOne_eq_map]
  exact Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _

/-- If `S_ψ ∩ N` is finite, its identity component is trivial, and the quotient by it is `S_ψ`. -/
theorem relativeEnhancementKernel_eq_bot [T1Space L]
    [Finite ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N)] :
    ψ.relativeEnhancementKernel π N = ⊥ := by
  rw [relativeEnhancementKernel, Subgroup.ambientConnectedComponentOfOne_eq_map,
    Subgroup.connectedComponentOfOne_eq_bot, Subgroup.map_bot, Subgroup.bot_subgroupOf]

/-- If `S_ψ` is finite modulo the central elements of `L`, and only finitely many of these lie in
`N`, then `(S_ψ ∩ N)°` is trivial. This is the case of a discrete parameter, for which `S_ψ^♮` is
equal to `S_ψ`. -/
theorem relativeEnhancementKernel_eq_bot_of_finite_quotient_center [T1Space L]
    [Finite (↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) ⧸
      (Subgroup.center L).subgroupOf (Subgroup.centralizer (Set.range ψ) ⊓ π.ker))]
    [Finite ↥(Subgroup.center L ⊓ N)] :
    ψ.relativeEnhancementKernel π N = ⊥ := by
  set S := Subgroup.centralizer (Set.range ψ) ⊓ π.ker
  -- The elements of `S_ψ ∩ N` with a given class modulo the centre form a coset of a finite group.
  let f : ↥(S ⊓ N) →* S ⧸ (Subgroup.center L).subgroupOf S :=
    (QuotientGroup.mk' _).comp (Subgroup.inclusion inf_le_left)
  have hf (x : f.ker) : (x : L) ∈ Subgroup.center L ⊓ N :=
    ⟨Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff
      (Subgroup.inclusion inf_le_left x.val)).mp (f.mem_ker.mp x.property)), x.val.property.2⟩
  have : Finite f.ker := .of_injective (fun x ↦ (⟨x, hf x⟩ : ↥(Subgroup.center L ⊓ N)))
    fun x y h ↦ Subtype.ext <| Subtype.ext <|
      congrArg (fun z : ↥(Subgroup.center L ⊓ N) ↦ (z : L)) h
  have : Finite ↥(S ⊓ N) := f.finite_iff_finite_ker_range.mpr ⟨inferInstance, inferInstance⟩
  exact ψ.relativeEnhancementKernel_eq_bot π N

theorem relativeEnhancementKernel_le_connectedComponentOfOne :
    ψ.relativeEnhancementKernel π N ≤ Subgroup.connectedComponentOfOne _ :=
  (ψ.relativeEnhancementKernel_mono π le_top).trans (ψ.relativeEnhancementKernel_top π).le

theorem relativeEnhancementKernel_le_enhancementKernel :
    ψ.relativeEnhancementKernel π N ≤ ψ.enhancementKernel π :=
  (ψ.relativeEnhancementKernel_le_connectedComponentOfOne π N).trans
    (ψ.connectedComponentOfOne_le_enhancementKernel π)

/-- **The description through a cover.** Let `p : H →* L` be continuous with finite kernel and open
as a map onto its range, and let its range lie in the kernel of `π`. The identity component of
`S_ψ ∩ p(H)` is the image of the identity component of `p⁻¹(S_ψ)`. For the simply connected cover of
the derived group of `G^∨` this compares two descriptions of `S_ψ^♮`. -/
theorem relativeEnhancementKernel_range_eq {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {p : H →* L} (hp : Continuous p) (hopen : IsOpenMap p.rangeRestrict)
    [Finite p.ker] (hπ : p.range ≤ π.ker) :
    ψ.relativeEnhancementKernel π p.range =
      (((Subgroup.centralizer (Set.range ψ)).comap p).ambientConnectedComponentOfOne.map
        p).subgroupOf _ := by
  rw [relativeEnhancementKernel, Subgroup.map_ambientConnectedComponentOfOne_comap hp hopen,
    inf_assoc, inf_eq_right.mpr hπ]

/-- The quotient `S_ψ / (S_ψ ∩ N)°` of the centralizer of `ψ` in the kernel of `π` by the identity
component of its intersection with `N`. For the derived group `N` of the dual group it is the group
`S_ψ^♮` that labels the members of L-packets of extended pure inner twists. -/
abbrev RelativeEnhancementGroup : Type _ :=
  ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) ⧸ ψ.relativeEnhancementKernel π N

variable [N.Normal]

/-- The homomorphism from the central elements of `L` in the kernel of `π` to `S_ψ / (S_ψ ∩ N)°`.
For an L-group these elements form `Z(G^∨)^{W_F}`. -/
def relativeEnhancementCenterHom :
    ↥(Subgroup.center L ⊓ π.ker) →* ψ.RelativeEnhancementGroup π N :=
  (QuotientGroup.mk' _).comp
    (Subgroup.inclusion (inf_le_inf_right _ (Subgroup.center_le_centralizer _)))

theorem relativeEnhancementCenterHom_apply (z : ↥(Subgroup.center L ⊓ π.ker)) :
    ψ.relativeEnhancementCenterHom π N z =
      (Subgroup.inclusion (inf_le_inf_right _ (Subgroup.center_le_centralizer _)) z :
        ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)) :=
  (rfl)

variable {ψ π N} in
/-- The class of an element of `S_ψ` is the class of a central element of `L` exactly when it lies
in the product of `(S_ψ ∩ N)°` and the centre. -/
theorem mk_mem_range_relativeEnhancementCenterHom_iff
    {z : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)} :
    (z : ψ.RelativeEnhancementGroup π N) ∈ (ψ.relativeEnhancementCenterHom π N).range ↔
      z ∈ ψ.relativeEnhancementKernel π N ⊔ (Subgroup.center L).subgroupOf _ := by
  rw [sup_comm, Subgroup.mem_sup_of_normal_right]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, Subgroup.mem_subgroupOf.mpr u.property.1, _, QuotientGroup.eq.mp hu,
      mul_inv_cancel_left _ _⟩
  · rintro ⟨u, hu, k, hk, rfl⟩
    refine ⟨⟨u, hu, u.property.2⟩, QuotientGroup.eq.mpr ?_⟩
    convert hk
    exact inv_mul_cancel_left u k

/-- If `(S_ψ ∩ N)°` is trivial, the central elements of `L` embed in the quotient by it. -/
theorem relativeEnhancementCenterHom_injective (h : ψ.relativeEnhancementKernel π N = ⊥) :
    Function.Injective (ψ.relativeEnhancementCenterHom π N) := by
  refine (injective_iff_map_eq_one _).mpr fun z hz ↦ ?_
  rw [relativeEnhancementCenterHom_apply, QuotientGroup.eq_one_iff, h, Subgroup.mem_bot] at hz
  exact Subgroup.inclusion_injective _ (hz.trans (map_one _).symm)

/-- The central elements of `L` have central image in `S_ψ / (S_ψ ∩ N)°`. -/
theorem range_relativeEnhancementCenterHom_le_center :
    (ψ.relativeEnhancementCenterHom π N).range ≤ Subgroup.center _ := by
  rintro _ ⟨z, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  induction g using QuotientGroup.induction_on with
  | H g =>
    rw [relativeEnhancementCenterHom_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    exact congrArg _ (Subtype.ext (Subgroup.mem_center_iff.mp z.property.1 g))

/-- The projection of `S_ψ / (S_ψ ∩ N)°` onto the enhancement group of `ψ`. -/
def relativeEnhancementGroupMap : ψ.RelativeEnhancementGroup π N →* ψ.EnhancementGroup π :=
  QuotientGroup.map _ _ (MonoidHom.id _) (ψ.relativeEnhancementKernel_le_enhancementKernel π N)

@[simp]
theorem relativeEnhancementGroupMap_mk (z : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)) :
    ψ.relativeEnhancementGroupMap π N (z : ψ.RelativeEnhancementGroup π N) =
      (z : ψ.EnhancementGroup π) :=
  (rfl)

theorem relativeEnhancementGroupMap_surjective :
    Function.Surjective (ψ.relativeEnhancementGroupMap π N) := fun x ↦ by
  induction x using QuotientGroup.induction_on with
  | H z => exact ⟨z, rfl⟩

/-- The central elements of `L` are trivial in the enhancement group. -/
theorem range_relativeEnhancementCenterHom_le_ker :
    (ψ.relativeEnhancementCenterHom π N).range ≤ (ψ.relativeEnhancementGroupMap π N).ker := by
  rintro _ ⟨z, rfl⟩
  exact (QuotientGroup.eq_one_iff _).mpr (mem_enhancementKernel_of_mem_center z.property.1)

end Defs

/-! ### The quotient by the centre -/

section Center

variable {ψ : D →* L} {π : L →* W} (A N : Subgroup L) [A.Normal] [N.Normal]

/-- Let `A` and `N` be normal subgroups with finite intersection and let `T` be a connected set of
pairs that contains `(1, 1)`. If an element commutes with the products of the pairs in `T`, it
commutes with their first components. -/
private theorem mul_fst_eq_of_isPreconnected [T1Space L] [Finite ↥(A ⊓ N)] {T : Set (A × N)}
    (hT : IsPreconnected T) (h1 : 1 ∈ T) {l : L}
    (hl : ∀ t ∈ T, l * (t.1 * t.2) = t.1 * t.2 * l) {t : A × N} (ht : t ∈ T) :
    l * t.1 = t.1 * l := by
  -- The commutator with the first component takes values in the finite group `A ∩ N`, so it is
  -- constant, equal to its value at `1`.
  have hmaps : Set.MapsTo (fun t : A × N ↦ (t.1 : L)⁻¹ * (l * t.1 * l⁻¹)) T
      ((A ⊓ N : Subgroup L) : Set L) := fun t ht ↦ by
    have h : (t.1 : L)⁻¹ * (l * t.1 * l⁻¹) = t.2 * (l * t.2 * l⁻¹)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      simpa [mul_assoc] using congrArg (· * l⁻¹) (hl t ht)
    refine Subgroup.mem_inf.mpr
      ⟨A.mul_mem (A.inv_mem t.1.property) (‹A.Normal›.conj_mem _ t.1.property _), ?_⟩
    beta_reduce
    rw [h]
    exact N.mul_mem t.2.property (N.inv_mem (‹N.Normal›.conj_mem _ t.2.property _))
  have h := hT.constant_of_mapsTo (Set.toFinite _).isDiscrete (by fun_prop) hmaps ht h1
  have h' : (t.1 : L)⁻¹ * (l * t.1 * l⁻¹) = 1 := by simpa using h
  exact (eq_mul_inv_iff_mul_eq.mp (inv_mul_eq_one.mp h')).symm

/-- Let `A` and `N` be commuting σ-compact subgroups with finite intersection whose product is a
Baire space. Every element of the identity component of `C ∩ A N` is the product of a pair in a
connected set of pairs that contains `(1, 1)` and has all its products in `C`. -/
private theorem exists_isPreconnected_of_mem_ambientConnectedComponentOfOne [T2Space L]
    {A N : Subgroup L} [SigmaCompactSpace A] [SigmaCompactSpace N] [BaireSpace ↥(A ⊔ N)]
    [Finite ↥(A ⊓ N)] (hcomm : ∀ (a : A) (n : N), Commute (a : L) n) (C : Subgroup L) {s : L}
    (hs : s ∈ (C ⊓ (A ⊔ N)).ambientConnectedComponentOfOne) :
    ∃ T : Set (A × N), IsPreconnected T ∧ 1 ∈ T ∧ (∀ t ∈ T, (t.1 * t.2 : L) ∈ C) ∧
      ∃ t ∈ T, (t.1 * t.2 : L) = s := by
  -- The multiplication map of `A × N` is open onto its range `A N` and has finite kernel.
  let p : A × N →* L := A.subtype.noncommCoprod N.subtype hcomm
  have hpx (x : A × N) : p x = x.1 * x.2 := rfl
  have hrange : p.range = A ⊔ N :=
    (noncommCoprod_range _ _ _).trans (by rw [Subgroup.range_subtype, Subgroup.range_subtype])
  have hp : Continuous p :=
    (continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  have : BaireSpace p.range := by rwa [hrange]
  have hopen : IsOpenMap p.rangeRestrict :=
    p.rangeRestrict.isOpenMap_of_sigmaCompact p.rangeRestrict_surjective (hp.subtype_mk _)
  have hker (x : p.ker) : (x.val.1 : L) = (x.val.2 : L)⁻¹ :=
    eq_inv_of_mul_eq_one_left ((hpx _).symm.trans (p.mem_ker.mp x.property))
  have : Finite p.ker := .of_injective (fun x ↦ (⟨x.val.1, x.val.1.property,
      (hker x).symm ▸ N.inv_mem x.val.2.property⟩ : ↥(A ⊓ N))) fun x y h ↦ by
    have h1 : (x.val.1 : L) = y.val.1 := congrArg (fun z : ↥(A ⊓ N) ↦ (z : L)) h
    exact Subtype.ext <| Prod.ext (Subtype.ext h1) <| Subtype.ext <| inv_injective <| by
      rw [← hker, ← hker, h1]
  rw [← hrange, ← Subgroup.map_ambientConnectedComponentOfOne_comap hp hopen] at hs
  obtain ⟨x, hx, hxs⟩ := hs
  exact ⟨_, Subgroup.isPreconnected_ambientConnectedComponentOfOne _, Subgroup.one_mem _,
    fun t ht ↦ Subgroup.mem_comap.mp (Subgroup.ambientConnectedComponentOfOne_le _ ht), x, hx, hxs⟩

/-- Suppose that the kernel of `π` is the product of `N` and of a subgroup `A` that is central in
it, with finite intersection. If the composite of `ψ` with `π` is surjective, the identity component
of `S_ψ` lies in the product of `(S_ψ ∩ N)°` and the centre of `L`. -/
theorem connectedComponentOfOne_le_relativeEnhancementKernel_sup_center [T2Space L]
    [SigmaCompactSpace A] [SigmaCompactSpace N] [BaireSpace π.ker] [Finite ↥(A ⊓ N)]
    (hsup : A ⊔ N = π.ker) (hA : A ≤ Subgroup.centralizer π.ker)
    (hπψ : Function.Surjective (π.comp ψ)) :
    Subgroup.connectedComponentOfOne ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) ≤
      ψ.relativeEnhancementKernel π N ⊔ (Subgroup.center L).subgroupOf _ := by
  have hNπ : N ≤ π.ker := le_sup_right.trans hsup.le
  have hcomm (a : A) (n : N) : Commute (a : L) n :=
    (Subgroup.mem_centralizer_iff.mp (hA a.property) n (hNπ n.property)).symm
  have : BaireSpace ↥(A ⊔ N) := by rwa [hsup]
  intro s hs
  obtain ⟨T, hT, h1, hTC, x, hx, hxs⟩ :=
    exists_isPreconnected_of_mem_ambientConnectedComponentOfOne hcomm
      (Subgroup.centralizer (Set.range ψ)) (s := s)
      (by rw [hsup]; exact Subgroup.mem_ambientConnectedComponentOfOne.mpr ⟨s, hs, rfl⟩)
  have hTψ (d : D) (t) (ht : t ∈ T) : ψ d * (t.1 * t.2) = t.1 * t.2 * ψ d :=
    Subgroup.mem_centralizer_iff.mp (hTC t ht) (ψ d) ⟨d, rfl⟩
  have hTA {t : A × N} (ht : t ∈ T) (d : D) : ψ d * t.1 = t.1 * ψ d :=
    mul_fst_eq_of_isPreconnected A N hT h1 (hTψ d) ht
  -- The component of `s` in `N` lies in `(S_ψ ∩ N)°`, and its component in `A` is central.
  have hxN : (x.2 : L) ∈
      (Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N).ambientConnectedComponentOfOne := by
    have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
    refine Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
      (f := fun t : T ↦ (t.val.2 : L)) (by fun_prop) (fun t ↦ ?_) (x₀ := ⟨1, h1⟩) rfl ⟨x, hx⟩
    refine ⟨⟨Subgroup.mem_centralizer_iff.mpr ?_, hNπ t.val.2.property⟩, t.val.2.property⟩
    rintro _ ⟨d, rfl⟩
    refine mul_left_cancel (a := (t.val.1 : L)) ?_
    rw [← mul_assoc, ← hTA t.property, mul_assoc, hTψ d t t.property, mul_assoc]
  have hxA : (x.1 : L) ∈ Subgroup.center L := Subgroup.mem_center_iff.mpr fun l ↦ by
    obtain ⟨d, hd⟩ := hπψ (π l)
    have hl : (ψ d)⁻¹ * l ∈ π.ker := by
      rw [mem_ker, map_mul, map_inv, ← hd, coe_comp, Function.comp_apply, inv_mul_cancel]
    have h := Subgroup.mem_centralizer_iff.mp (hA x.1.property) _ hl
    rw [← mul_inv_cancel_left (ψ d) l, mul_assoc, h, ← mul_assoc, hTA hx, mul_assoc]
  have hsx : s = ⟨x.2, (Subgroup.ambientConnectedComponentOfOne_le _ hxN).1⟩ *
      ⟨x.1, Subgroup.center_le_centralizer _ hxA, hsup.le (Subgroup.mem_sup_left x.1.property)⟩ :=
    Subtype.ext (hxs.symm.trans (hcomm x.1 x.2).eq)
  rw [hsx]
  exact mul_mem (Subgroup.mem_sup_left (mem_relativeEnhancementKernel_iff.mpr hxN))
    (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr hxA))

/-- **The enhancement group as a quotient of `S_ψ^♮` by the centre.** Suppose that the kernel of `π`
is the product of `N` and of a subgroup `A` that is central in it, with finite intersection, and
that the composite of `ψ` with `π` is surjective. The kernel of the projection of `S_ψ / (S_ψ ∩ N)°`
onto the enhancement group is the image of the central elements of `L` in the kernel of `π`. For an
L-group take for `N` the derived group and for `A` the connected centre of the dual group. -/
theorem ker_relativeEnhancementGroupMap [T2Space L] [SigmaCompactSpace A] [SigmaCompactSpace N]
    [BaireSpace π.ker] [Finite ↥(A ⊓ N)] (hsup : A ⊔ N = π.ker)
    (hA : A ≤ Subgroup.centralizer π.ker) (hπψ : Function.Surjective (π.comp ψ)) :
    (ψ.relativeEnhancementGroupMap π N).ker = (ψ.relativeEnhancementCenterHom π N).range := by
  refine le_antisymm (fun x hx ↦ ?_) (ψ.range_relativeEnhancementCenterHom_le_ker π N)
  induction x using QuotientGroup.induction_on with
  | H z =>
    rw [mem_ker, relativeEnhancementGroupMap_mk, QuotientGroup.eq_one_iff,
      mem_enhancementKernel_iff] at hx
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    exact mk_mem_range_relativeEnhancementCenterHom_iff.mpr <| mul_mem
      (connectedComponentOfOne_le_relativeEnhancementKernel_sup_center A N hsup hA hπψ hc)
      (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr hu))

/-- Under the assumptions of `MonoidHom.ker_relativeEnhancementGroupMap`, the centre maps onto
`S_ψ / (S_ψ ∩ N)°` exactly when the enhancement group is trivial. The irreducible representations of
`S_ψ^♮` are then determined by their central characters. -/
theorem relativeEnhancementCenterHom_surjective_iff [T2Space L] [SigmaCompactSpace A]
    [SigmaCompactSpace N] [BaireSpace π.ker] [Finite ↥(A ⊓ N)] (hsup : A ⊔ N = π.ker)
    (hA : A ≤ Subgroup.centralizer π.ker) (hπψ : Function.Surjective (π.comp ψ)) :
    Function.Surjective (ψ.relativeEnhancementCenterHom π N) ↔
      Subsingleton (ψ.EnhancementGroup π) := by
  rw [← range_eq_top, ← ker_relativeEnhancementGroupMap A N hsup hA hπψ, ker_eq_top_iff]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 1 fun y ↦ ?_, fun _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨x, rfl⟩ := ψ.relativeEnhancementGroupMap_surjective π N y
  rw [h, one_apply]

end Center

/-! ### Conjugation -/

section Conj

variable {ψ ψ' : D →* L} (π : L →* W) (N : Subgroup L) [N.Normal]

/-- Conjugation maps `(S_ψ ∩ N)°` onto the corresponding subgroup for the conjugate of `ψ`. -/
theorem map_centralizerConj_relativeEnhancementKernel (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ') :
    (ψ.relativeEnhancementKernel π N).map (centralizerConj π x h).toMulEquiv.toMonoidHom =
      ψ'.relativeEnhancementKernel π N := by
  have key {φ φ' : D →* L} (y : L) (h : (MulAut.conj y).toMonoidHom.comp φ = φ')
      {z : ↥(Subgroup.centralizer (Set.range φ) ⊓ π.ker)}
      (hz : z ∈ φ.relativeEnhancementKernel π N) :
      centralizerConj π y h z ∈ φ'.relativeEnhancementKernel π N := by
    rw [mem_relativeEnhancementKernel_iff] at hz ⊢
    rw [coe_centralizerConj_apply]
    refine Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
      (f := fun u : (Subgroup.centralizer (Set.range φ) ⊓ π.ker ⊓
        N).ambientConnectedComponentOfOne ↦ y * u * y⁻¹) (by fun_prop) (fun u ↦ ?_)
      (x₀ := 1) (by simp) ⟨z, hz⟩
    have hu := Subgroup.mem_inf.mp (Subgroup.ambientConnectedComponentOfOne_le _ u.property)
    refine Subgroup.mem_inf.mpr ⟨?_, ‹N.Normal›.conj_mem _ hu.2 y⟩
    simpa using (centralizerConj π y h ⟨u, hu.1⟩).property
  refine Subgroup.map_equiv_eq_of_forall_mem_iff (centralizerConj π x h).toMulEquiv fun z ↦
    ⟨fun hz ↦ ?_, key x h⟩
  have hz' := key x⁻¹ (φ' := ψ) (by rw [← h]; ext; simp [mul_assoc]) hz
  rw [← centralizerConj_symm π x h] at hz'
  exact (centralizerConj π x h).symm_apply_apply z ▸ hz'

/-- If `ψ'` is the conjugate of `ψ` by `x`, conjugation by `x` as an isomorphism from
`S_ψ / (S_ψ ∩ N)°` to `S_ψ' / (S_ψ' ∩ N)°`. -/
def relativeEnhancementGroupConj (x : L) (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ') :
    ψ.RelativeEnhancementGroup π N ≃* ψ'.RelativeEnhancementGroup π N :=
  QuotientGroup.congr _ _ (centralizerConj π x h).toMulEquiv
    (map_centralizerConj_relativeEnhancementKernel π N x h)

@[simp]
theorem relativeEnhancementGroupConj_mk (x : L) (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ')
    (z : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)) :
    relativeEnhancementGroupConj π N x h (z : ψ.RelativeEnhancementGroup π N) =
      (centralizerConj π x h z : ψ'.RelativeEnhancementGroup π N) :=
  (rfl)

@[simp]
theorem relativeEnhancementGroupConj_symm_mk (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ')
    (z : ↥(Subgroup.centralizer (Set.range ψ') ⊓ π.ker)) :
    (relativeEnhancementGroupConj π N x h).symm (z : ψ'.RelativeEnhancementGroup π N) =
      ((centralizerConj π x h).symm z : ψ.RelativeEnhancementGroup π N) := by
  rw [MulEquiv.symm_apply_eq, relativeEnhancementGroupConj_mk, ContinuousMulEquiv.apply_symm_apply]

/-- Conjugation by an element `c` of `S_ψ` is the inner automorphism of `S_ψ / (S_ψ ∩ N)°` given by
the class of `c`. So the representations of this group depend, up to isomorphism, only on the
conjugacy class of `ψ`. -/
theorem relativeEnhancementGroupConj_self
    (c : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker))
    (h : (MulAut.conj (c : L)).toMonoidHom.comp ψ = ψ) :
    relativeEnhancementGroupConj π N c h =
      MulAut.conj (c : ψ.RelativeEnhancementGroup π N) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z =>
    rw [relativeEnhancementGroupConj_mk, centralizerConj_self, TauCeti.ContinuousAut.conj_apply,
      MulAut.conj_apply, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]

/-- Conjugation is compatible with the homomorphisms from the centre. -/
@[simp]
theorem relativeEnhancementGroupConj_centerHom (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ') (z : ↥(Subgroup.center L ⊓ π.ker)) :
    relativeEnhancementGroupConj π N x h (ψ.relativeEnhancementCenterHom π N z) =
      ψ'.relativeEnhancementCenterHom π N z := by
  rw [relativeEnhancementCenterHom_apply, relativeEnhancementGroupConj_mk,
    relativeEnhancementCenterHom_apply]
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_centralizerConj_apply, Subgroup.coe_inclusion, Subgroup.coe_inclusion,
    Subgroup.mem_center_iff.mp z.property.1, mul_inv_cancel_right]

/-- Conjugation is compatible with the projections onto the enhancement groups. -/
@[simp]
theorem relativeEnhancementGroupMap_conj (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ') (z : ψ.RelativeEnhancementGroup π N) :
    ψ'.relativeEnhancementGroupMap π N (relativeEnhancementGroupConj π N x h z) =
      enhancementGroupConj π x h (ψ.relativeEnhancementGroupMap π N z) := by
  induction z using QuotientGroup.induction_on with
  | H z => simp

end Conj

end MonoidHom
