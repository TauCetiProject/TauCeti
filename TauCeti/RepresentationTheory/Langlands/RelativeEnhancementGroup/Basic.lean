/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.GroupTheory.Subgroup.Elliptic
public import TauCeti.RepresentationTheory.Langlands.EnhancementGroup
public import TauCeti.RepresentationTheory.Langlands.LiftedComponentGroup
public import TauCeti.Topology.Algebra.Group.Connected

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
the lifted adjoint action of `ψ`. The definition here does not mention the cover. The two agree for
the following reason. The fixed points lie in the full preimage `p⁻¹(S_ψ)`, which can be larger, but
both have the same identity component: on the identity component of `p⁻¹(S_ψ)`, each map
`x ↦ x⁻¹ · Ad(ψ(d))(x)` is continuous with values in the finite kernel of `p` and is trivial at `1`,
so it is trivial. By `MonoidHom.relativeEnhancementKernel_range_eq`, the image of the identity
component of `p⁻¹(S_ψ)` is `(S_ψ ∩ N)°`. Only this last statement is proved in this file. The
comparison with the fixed points is not formalized here, as the lifted action is not constructed;
`MonoidHom.connectedComponentIn_preimage_fixedPoints` is the general form of the argument. The
conclusion departs from a remark of Kaletha (§4 of the paper cited below), which calls the quotient
of `S_ψ` by `(S_ψ ∩ N)°` different from `S_ψ^♮` when the centre of `G` is not connected.

The quotient of `S_ψ^♮` by the image of `Z(G^∨)^{W_F}` is the enhancement group
`S_ψ / (S_ψ° Z(G^∨)^{W_F})` of `MonoidHom.EnhancementGroup`
(`MonoidHom.ker_relativeEnhancementGroupMap`). So the irreducible algebraic representations of
`S_ψ^♮` that are trivial on the image of `Z(G^∨)^{W_F}`, which belong to the trivial inner twist,
are the enhancements of `ψ`. The proof uses that `G^∨` is the product of its derived group and of a
central subgroup, with finite intersection, and that the elements of the latter that commute with
the values of `ψ` are central in `L`. This holds when `π ∘ ψ` is surjective
(`MonoidHom.inf_centralizer_range_le_center`), and also when the subgroup is central in `L`. The
proof also uses the open mapping theorem, for which the two subgroups have to be σ-compact and
`G^∨` a Hausdorff Baire space. Complex points of algebraic groups satisfy these conditions.

## Main definitions

* `MonoidHom.relativeEnhancementKernel`: the subgroup `(S_ψ ∩ N)°` of `S_ψ`.
* `MonoidHom.RelativeEnhancementGroup`: the quotient `S_ψ / (S_ψ ∩ N)°`.
* `MonoidHom.relativeEnhancementCenterHom`: the homomorphism from `Z(L) ∩ ker π`.
* `MonoidHom.relativeEnhancementGroupMap`: the projection onto the enhancement group.
* `MonoidHom.relativeEnhancementGroupConj`: the isomorphism given by conjugation.

## Main results

* `MonoidHom.relativeEnhancementKernel_range_eq`: for a cover `p` of `N` with finite kernel,
  `(S_ψ ∩ N)°` is the image of the identity component of the full preimage `p⁻¹(S_ψ)`.
* `MonoidHom.ker_relativeEnhancementGroupMap`: under the conditions above, the kernel of the
  projection onto the enhancement group is the image of `Z(L) ∩ ker π`.
* `MonoidHom.relativeEnhancementCenterHom_surjective_iff`: under the same conditions, this image is
  everything exactly when the enhancement group is trivial.
* `MonoidHom.relativeEnhancementKernel_eq_bot_of_isEllipticIn`: if the range of `ψ` is elliptic in
  `ker π`, that is, if `S_ψ` is finite modulo the centre, as for a discrete parameter, if the centre
  meets `N` in a finite group, as for the derived group, and if `ker π` is a T1 space, then
  `(S_ψ ∩ N)°` is trivial and the quotient is `S_ψ`.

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

/-- If `S_ψ ∩ N` is totally disconnected, for instance finite and Hausdorff, its identity component
is trivial, and the quotient by it is `S_ψ`. -/
theorem relativeEnhancementKernel_eq_bot
    [TotallyDisconnectedSpace ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N)] :
    ψ.relativeEnhancementKernel π N = ⊥ := by
  rw [relativeEnhancementKernel, Subgroup.ambientConnectedComponentOfOne_eq_map,
    Subgroup.connectedComponentOfOne_eq_bot, Subgroup.map_bot, Subgroup.bot_subgroupOf]

/-- If the range of `ψ` is elliptic in the kernel of `π`, that is, if `S_ψ` is finite modulo the
central elements of `L`, if only finitely many central elements of `L` lie in `N`, and if the kernel
of `π` is a T1 space, then `(S_ψ ∩ N)°` is trivial. For the derived group `N` of the dual group this
is the case of a discrete parameter, for which `S_ψ^♮` is equal to `S_ψ`. -/
theorem relativeEnhancementKernel_eq_bot_of_isEllipticIn [T1Space π.ker]
    [Finite ↥(Subgroup.center L ⊓ N)] (h : Subgroup.IsEllipticIn ψ.range π.ker) :
    ψ.relativeEnhancementKernel π N = ⊥ := by
  have : Finite ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N) := by
    rw [inf_assoc, ← coe_range]
    exact Subgroup.finite_centralizer_inf_iff.mpr ⟨h.anti inf_le_left,
      .of_injective _ (Subgroup.inclusion_injective (inf_le_inf_left _ inf_le_right))⟩
  have : T1Space ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N) :=
    (Topology.IsEmbedding.inclusion (inf_le_left.trans inf_le_right)).t1Space
  exact ψ.relativeEnhancementKernel_eq_bot π N

theorem relativeEnhancementKernel_le_connectedComponentOfOne :
    ψ.relativeEnhancementKernel π N ≤ Subgroup.connectedComponentOfOne _ :=
  (ψ.relativeEnhancementKernel_mono π le_top).trans (ψ.relativeEnhancementKernel_top π).le

theorem relativeEnhancementKernel_le_enhancementKernel :
    ψ.relativeEnhancementKernel π N ≤ ψ.enhancementKernel π :=
  (ψ.relativeEnhancementKernel_le_connectedComponentOfOne π N).trans
    (ψ.connectedComponentOfOne_le_enhancementKernel π)

/-- **The description through the full preimage in a cover.** Let `p : H →* L` be continuous with
finite kernel and open as a map onto its range, and let its range lie in the kernel of `π`. The
identity component of `S_ψ ∩ p(H)` is the image of the identity component of the lifted centralizer
`p⁻¹(S_ψ)`. This is the full preimage, not the subgroup of the points fixed by a lifted adjoint
action of `ψ`, through which Kaletha defines `S_ψ^♮`. -/
theorem relativeEnhancementKernel_range_eq {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {p : H →* L} (hp : Continuous p) (hopen : IsOpenMap p.rangeRestrict)
    [Finite p.ker] (hπ : p.range ≤ π.ker) :
    ψ.relativeEnhancementKernel π p.range =
      ((ψ.liftedCentralizer p).ambientConnectedComponentOfOne.map p).subgroupOf _ := by
  rw [relativeEnhancementKernel, liftedCentralizer_def,
    Subgroup.map_ambientConnectedComponentOfOne_comap hp hopen, inf_assoc, inf_eq_right.mpr hπ]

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
        ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)) := by
  rw [relativeEnhancementCenterHom, coe_comp, Function.comp_apply, QuotientGroup.mk'_apply]

variable {ψ π N} in
/-- The class of an element of `S_ψ` is the class of a central element of `L` in the kernel of `π`
exactly when it lies in the product of `(S_ψ ∩ N)°` and the central elements of `L` in `S_ψ`. -/
theorem mk_mem_range_relativeEnhancementCenterHom_iff
    {z : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)} :
    (z : ψ.RelativeEnhancementGroup π N) ∈ (ψ.relativeEnhancementCenterHom π N).range ↔
      z ∈ ψ.relativeEnhancementKernel π N ⊔ (Subgroup.center L).subgroupOf _ := by
  have h : (Subgroup.center L ⊓ π.ker).subgroupOf (Subgroup.centralizer (Set.range ψ) ⊓ π.ker) =
      (Subgroup.center L).subgroupOf _ := by
    rw [Subgroup.subgroupOf_inj]
    simp only [inf_comm, inf_left_comm, inf_assoc, inf_left_idem]
  rw [relativeEnhancementCenterHom, range_comp, Subgroup.inclusion_range, h,
    ← QuotientGroup.mk'_apply, ← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_comm]

/-- If `(S_ψ ∩ N)°` is trivial, the central elements of `L` in the kernel of `π` embed in the
quotient by it. -/
theorem relativeEnhancementCenterHom_injective (h : ψ.relativeEnhancementKernel π N = ⊥) :
    Function.Injective (ψ.relativeEnhancementCenterHom π N) := by
  refine (injective_iff_map_eq_one _).mpr fun z hz ↦ ?_
  rw [relativeEnhancementCenterHom_apply, QuotientGroup.eq_one_iff, h, Subgroup.mem_bot] at hz
  exact Subgroup.inclusion_injective _ (hz.trans (map_one _).symm)

/-- The central elements of `L` in the kernel of `π` have central image in `S_ψ / (S_ψ ∩ N)°`. -/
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
  TauCeti.QuotientGroup.mapOfLE (ψ.relativeEnhancementKernel_le_enhancementKernel π N)

@[simp]
theorem relativeEnhancementGroupMap_mk (z : ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker)) :
    ψ.relativeEnhancementGroupMap π N (z : ψ.RelativeEnhancementGroup π N) =
      (z : ψ.EnhancementGroup π) :=
  TauCeti.QuotientGroup.mapOfLE_mk _ z

theorem relativeEnhancementGroupMap_surjective :
    Function.Surjective (ψ.relativeEnhancementGroupMap π N) :=
  TauCeti.QuotientGroup.mapOfLE_surjective _

/-- The central elements of `L` in the kernel of `π` are trivial in the enhancement group. -/
theorem range_relativeEnhancementCenterHom_le_ker :
    (ψ.relativeEnhancementCenterHom π N).range ≤ (ψ.relativeEnhancementGroupMap π N).ker := by
  rintro _ ⟨z, rfl⟩
  rw [mem_ker, relativeEnhancementCenterHom_apply, relativeEnhancementGroupMap_mk,
    QuotientGroup.eq_one_iff]
  exact mem_enhancementKernel_of_mem_center z.property.1

/-- The class of a central element of `L` in the kernel of `π` projects to `1` in the enhancement
group. -/
@[simp]
theorem relativeEnhancementGroupMap_centerHom (z : ↥(Subgroup.center L ⊓ π.ker)) :
    ψ.relativeEnhancementGroupMap π N (ψ.relativeEnhancementCenterHom π N z) = 1 :=
  mem_ker.mp (ψ.range_relativeEnhancementCenterHom_le_ker π N ⟨z, rfl⟩)

end Defs

/-! ### The quotient by the centre -/

section Center

variable (ψ : D →* L) (π : L →* W) (A N : Subgroup L) [A.Normal] [N.Normal]

/-- Suppose that the kernel of `π` is the product of `N` and of a subgroup `A` that commutes with
`N`, with finite intersection. If the elements of `A` that commute with the values of `ψ` are
central in `L`, the identity component of `S_ψ` lies in the product of `(S_ψ ∩ N)°` and the central
elements of `L` in `S_ψ`. For the open mapping theorem, `A` and `N` are assumed to be σ-compact and
the kernel of `π` to be a Hausdorff Baire space. -/
theorem connectedComponentOfOne_le_relativeEnhancementKernel_sup_center [T2Space π.ker]
    [SigmaCompactSpace A] [SigmaCompactSpace N] [BaireSpace π.ker] [Finite ↥(A ⊓ N)]
    (hsup : A ⊔ N = π.ker) (hA : A ≤ Subgroup.centralizer N)
    (hAψ : A ⊓ Subgroup.centralizer (Set.range ψ) ≤ Subgroup.center L) :
    Subgroup.connectedComponentOfOne ↥(Subgroup.centralizer (Set.range ψ) ⊓ π.ker) ≤
      ψ.relativeEnhancementKernel π N ⊔ (Subgroup.center L).subgroupOf _ := by
  have hNπ : N ≤ π.ker := le_sup_right.trans hsup.le
  have hcomm (a : A) (n : N) : Commute (a : L) n :=
    (Subgroup.mem_centralizer_iff.mp (hA a.property) n n.property).symm
  have : BaireSpace ↥(A ⊔ N) := by rwa [hsup]
  have : T2Space ↥(A ⊔ N) := by rwa [hsup]
  have : T2Space ↥(A ⊓ N) := (Topology.IsEmbedding.inclusion (inf_le_right.trans hNπ)).t2Space
  intro s hs
  obtain ⟨T, hT, h1, hTC, x, hx, hxs⟩ :=
    Subgroup.exists_isPreconnected_of_mem_ambientConnectedComponentOfOne hcomm
      (Subgroup.centralizer (Set.range ψ)) (s := s)
      (by rw [hsup]; exact Subgroup.mem_ambientConnectedComponentOfOne.mpr ⟨s, hs, rfl⟩)
  have hTψ (d : D) (t) (ht : t ∈ T) : Commute (ψ d) (t.1 * t.2) :=
    Subgroup.mem_centralizer_iff.mp (hTC t ht) (ψ d) ⟨d, rfl⟩
  have hTA {t : A × N} (ht : t ∈ T) (d : D) : Commute (ψ d) t.1 :=
    hT.commute_fst_of_forall_commute_mul h1 (hTψ d) ht
  -- The component of `s` in `N` lies in `(S_ψ ∩ N)°`, and its component in `A` is central.
  have hxN : (x.2 : L) ∈
      (Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N).ambientConnectedComponentOfOne := by
    have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
    refine Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
      (f := fun t : T ↦ (t.val.2 : L)) (by fun_prop) (fun t ↦ ?_) (x₀ := ⟨1, h1⟩) rfl ⟨x, hx⟩
    refine ⟨⟨Subgroup.mem_centralizer_iff.mpr ?_, hNπ t.val.2.property⟩, t.val.2.property⟩
    rintro _ ⟨d, rfl⟩
    simpa using ((hTA t.property d).inv_right.mul_right (hTψ d t t.property)).eq
  have hxA : (x.1 : L) ∈ Subgroup.center L := hAψ ⟨x.1.property, Subgroup.mem_centralizer_iff.mpr <|
    Set.forall_mem_range.mpr fun d ↦ (hTA hx d).eq⟩
  have hsx : s = ⟨x.2, (Subgroup.ambientConnectedComponentOfOne_le _ hxN).1⟩ *
      ⟨x.1, Subgroup.center_le_centralizer _ hxA, hsup.le (Subgroup.mem_sup_left x.1.property)⟩ :=
    Subtype.ext (hxs.symm.trans (hcomm x.1 x.2).eq)
  rw [hsx]
  exact mul_mem (Subgroup.mem_sup_left (mem_relativeEnhancementKernel_iff.mpr hxN))
    (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr hxA))

/-- **The enhancement group as a quotient of `S_ψ^♮` by the centre.** Suppose that the kernel of `π`
is the product of `N` and of a subgroup `A` that commutes with `N`, with finite intersection, and
that the elements of `A` that commute with the values of `ψ` are central in `L`. Assume also, for
the open mapping theorem, that `A` and `N` are σ-compact and that the kernel of `π` is a Hausdorff
Baire space. The kernel of the projection of `S_ψ / (S_ψ ∩ N)°` onto the enhancement group is the
image of the central elements of `L` in the kernel of `π`. For an L-group take for `N` the derived
group and for `A` the connected centre of the dual group. The centrality hypothesis on `A` then
follows from the surjectivity of `π ∘ ψ`, by `MonoidHom.inf_centralizer_range_le_center`. -/
theorem ker_relativeEnhancementGroupMap [T2Space π.ker] [SigmaCompactSpace A] [SigmaCompactSpace N]
    [BaireSpace π.ker] [Finite ↥(A ⊓ N)] (hsup : A ⊔ N = π.ker) (hA : A ≤ Subgroup.centralizer N)
    (hAψ : A ⊓ Subgroup.centralizer (Set.range ψ) ≤ Subgroup.center L) :
    (ψ.relativeEnhancementGroupMap π N).ker = (ψ.relativeEnhancementCenterHom π N).range := by
  refine le_antisymm (fun x hx ↦ ?_) (ψ.range_relativeEnhancementCenterHom_le_ker π N)
  induction x using QuotientGroup.induction_on with
  | H z =>
    rw [mem_ker, relativeEnhancementGroupMap_mk, QuotientGroup.eq_one_iff,
      mem_enhancementKernel_iff] at hx
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    exact mk_mem_range_relativeEnhancementCenterHom_iff.mpr <| mul_mem
      (ψ.connectedComponentOfOne_le_relativeEnhancementKernel_sup_center π A N hsup hA hAψ hc)
      (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mpr hu))

/-- Under the assumptions of `MonoidHom.ker_relativeEnhancementGroupMap`, the central elements of
`L` in the kernel of `π` map onto `S_ψ / (S_ψ ∩ N)°` exactly when the enhancement group is trivial.
The irreducible representations of `S_ψ^♮` are then determined by their central characters. -/
theorem relativeEnhancementCenterHom_surjective_iff [T2Space π.ker] [SigmaCompactSpace A]
    [SigmaCompactSpace N] [BaireSpace π.ker] [Finite ↥(A ⊓ N)] (hsup : A ⊔ N = π.ker)
    (hA : A ≤ Subgroup.centralizer N)
    (hAψ : A ⊓ Subgroup.centralizer (Set.range ψ) ≤ Subgroup.center L) :
    Function.Surjective (ψ.relativeEnhancementCenterHom π N) ↔
      Subsingleton (ψ.EnhancementGroup π) := by
  rw [← range_eq_top, ← ψ.ker_relativeEnhancementGroupMap π A N hsup hA hAψ, ker_eq_top_iff]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 1 fun y ↦ ?_, fun _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨x, rfl⟩ := ψ.relativeEnhancementGroupMap_surjective π N y
  rw [h, one_apply]

end Center

/-! ### Conjugation -/

section Conj

variable {ψ ψ' ψ'' : D →* L} (π : L →* W) (N : Subgroup L) [N.Normal]

/-- Conjugation maps `(S_ψ ∩ N)°` onto the corresponding subgroup for the conjugate of `ψ`. -/
theorem map_centralizerConj_relativeEnhancementKernel (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ') :
    (ψ.relativeEnhancementKernel π N).map (centralizerConj π x h).toMulEquiv.toMonoidHom =
      ψ'.relativeEnhancementKernel π N := by
  have hK (y : L) : y ∈ Subgroup.centralizer (Set.range ψ') ⊓ π.ker ⊓ N ↔
      x⁻¹ * y * x ∈ Subgroup.centralizer (Set.range ψ) ⊓ π.ker ⊓ N := by
    have hN : y ∈ N ↔ x⁻¹ * y * x ∈ N := by rw [‹N.Normal›.mem_comm_iff, mul_inv_cancel_left]
    refine and_congr ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩ hN
    · simpa using ((centralizerConj π x h).symm ⟨y, hy⟩).property
    · simpa [mul_assoc] using (centralizerConj π x h ⟨_, hy⟩).property
  refine Subgroup.map_equiv_eq_of_forall_mem_iff (centralizerConj π x h).toMulEquiv fun z ↦ ?_
  rw [mem_relativeEnhancementKernel_iff, mem_relativeEnhancementKernel_iff]
  refine (Subgroup.mem_ambientConnectedComponentOfOne_conj_iff hK).trans ?_
  simp [mul_assoc]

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
  QuotientGroup.congr_mk _ _ _ _ z

@[simp]
theorem relativeEnhancementGroupConj_symm_mk (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ')
    (z : ↥(Subgroup.centralizer (Set.range ψ') ⊓ π.ker)) :
    (relativeEnhancementGroupConj π N x h).symm (z : ψ'.RelativeEnhancementGroup π N) =
      ((centralizerConj π x h).symm z : ψ.RelativeEnhancementGroup π N) := by
  rw [MulEquiv.symm_apply_eq, relativeEnhancementGroupConj_mk, ContinuousMulEquiv.apply_symm_apply]

/-- Conjugation by an element `c` of `S_ψ` is the inner automorphism of `S_ψ / (S_ψ ∩ N)°` given by
the class of `c`. So the representations of this group are attached, up to isomorphism, to the
conjugacy class of `ψ` under the kernel of `π`. -/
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

/-- Conjugation by `1` is the identity of `S_ψ / (S_ψ ∩ N)°`. -/
@[simp]
theorem relativeEnhancementGroupConj_one (h : (MulAut.conj (1 : L)).toMonoidHom.comp ψ = ψ) :
    relativeEnhancementGroupConj π N 1 h = MulEquiv.refl (ψ.RelativeEnhancementGroup π N) :=
  (relativeEnhancementGroupConj_self π N 1 h).trans
    (by rw [QuotientGroup.mk_one, map_one, MulAut.one_def])

/-- Conjugation by `x` and then by `y` is conjugation by `y * x` on the groups
`S_ψ / (S_ψ ∩ N)°`. -/
theorem relativeEnhancementGroupConj_trans (x y : L) (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ')
    (h' : (MulAut.conj y).toMonoidHom.comp ψ' = ψ'') :
    (relativeEnhancementGroupConj π N x h).trans (relativeEnhancementGroupConj π N y h') =
      relativeEnhancementGroupConj π N (y * x) (by rw [← h', ← h]; ext; simp [mul_assoc]) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [← centralizerConj_trans π x y h h']

/-- The inverse of conjugation by `x` is conjugation by `x⁻¹` on the groups `S_ψ / (S_ψ ∩ N)°`. -/
theorem relativeEnhancementGroupConj_symm (x : L)
    (h : (MulAut.conj x).toMonoidHom.comp ψ = ψ') :
    (relativeEnhancementGroupConj π N x h).symm =
      relativeEnhancementGroupConj π N x⁻¹ (by rw [← h]; ext; simp [mul_assoc]) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [centralizerConj_symm]

/-- Conjugation is compatible with the homomorphisms from the central elements of `L` in the kernel
of `π`. -/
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
