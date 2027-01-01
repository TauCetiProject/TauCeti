/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
public import TauCeti.RepresentationTheory.Subrepresentation.Comap
import Mathlib.Topology.LocalAtTarget
import TauCeti.RepresentationTheory.Coinduced.Spherical
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Compact induction as compactly supported sections over the coset space

Let `H` be a subgroup of a topological group `G` and `σ` a representation of `H` on `V`. The
functions of the coinduced representation satisfy `f (h g) = σ(h) f(g)`, and the map `g ↦ g⁻¹ H`
identifies the right cosets `H g` with the points of `G ⧸ H`, which are left cosets. For a subset
`Z` of `G ⧸ H`, the *sections over `Z`* are the locally constant functions with this covariance on
the preimage of `Z` in `G` (`Representation.coindSections`). For locally profinite `G` they model
the sections over `Z` of the equivariant l-sheaf on `G ⧸ H` attached to `σ`; the sheaf itself is not
defined here. The sections over the base point are identified with the smooth vectors of `σ`
(`Representation.coindSectionsEvalOneEquiv`), so with `V` if `σ` is smooth
(`Representation.coindSectionsEvalOneEquivOfIsSmooth`). The support of a section is a subset of `Z`,
and the sections with compact support form the space `Γ_c(Z, σ)`
(`Representation.compactCoindSections`).

A covariant function on `G` with compact support modulo `H` is smooth as soon as it is locally
constant (`Representation.mem_compactInduction_iff_isLocallyConstant`), so `Γ_c(G ⧸ H, σ)` is the
compact induction `c-Ind_H^G σ` (`Representation.compactCoindSectionsTopEquiv`). Now let `G` be
locally profinite, and let `U` and `W` be open subsets of `G ⧸ H`. Restriction of functions maps the
vectors of `c-Ind_H^G σ` supported in `W` onto `Γ_c(W \ U, σ)`, with kernel the vectors supported in
`U`. Taking `U = ∅` identifies `Γ_c(W, σ)` with a subspace of `c-Ind_H^G σ`, the inclusion being
extension by zero. When an open subset `Y` is stable under a subgroup `Q` of `G`, with closed
complement `Z`, this gives the short exact sequence of representations of `Q`

`0 → Γ_c(Y, σ) → c-Ind_H^G σ → Γ_c(Z, σ) → 0`.

## Main definitions

* `Representation.coindSections σ Z`, `Representation.compactCoindSections σ Z`: the sections over
  `Z`, and those with compact support.
* `Representation.compactInductionIn σ W`: the vectors of `c-Ind_H^G σ` supported in `W`. For a
  `Q`-stable subset `W` they form the subrepresentation
  `Representation.compactInductionInSubrep σ W`.
* `Representation.compactInductionRestrict`: restriction of the vectors supported in `W` to
  compactly supported sections over `W \ U`, for `U` open.
* `Representation.compactCoindSectionsRep σ Z`: the action of `Q` by right translation on the
  compactly supported sections over a `Q`-stable subset `Z`.
* `Representation.compactCoindSectionsExtendByZero`,
  `Representation.compactInductionRestrictCompl`: the two maps of the exact sequence.

## Main results

* `Representation.image_val_sectionSupport_restrict`: the support of the restriction of a covariant
  function to the preimage of `Z`.
* `Representation.exists_isCompact_le_compactInductionIn`: the vectors in a finitely generated
  submodule of `c-Ind_H^G σ` are supported in one compact subset of `G ⧸ H`.
* `Representation.exists_mem_compactInduction_forall_eq_of_mem_compactCoindSections`: a compactly
  supported section over any subset extends to a vector of compact induction.
* `Representation.ker_compactInductionRestrict`,
  `Representation.compactInductionRestrict_surjective`: restriction to the stratum `W \ U`.
* `Representation.isCompl_compactInductionIn_compl`: for `U` open and closed, `c-Ind_H^G σ` is the
  direct sum of the vectors supported in `U` and of those supported in its complement.
* `Representation.map_compactInductionIn`: translation by `g` maps the vectors supported in `W` onto
  those supported in `g W`.
* `Representation.compactInductionIn_image_mk_eq_span`: for `H` open and `σ` smooth, the vectors
  supported in the cosets of the elements of `Y ⊆ G` are spanned by the translates `[y, w]`,
  `y ∈ Y`, of the identity-coset vectors.
* `Representation.compactInductionStratumEquiv`: the vectors supported in `W` modulo those
  supported in `U` are the compactly supported sections over `W \ U`.
* `Representation.compactInductionStratumRepEquiv`: this equivalence is one of representations of
  `Q` when `U` and `W` are stable under `Q`.
* `Representation.compactCoindSectionsExtendByZero_injective`,
  `Representation.exact_compactCoindSectionsExtendByZero_compactInductionRestrictCompl`,
  `Representation.compactInductionRestrictCompl_surjective`: the exact sequence.
* `Representation.isSmooth_compactCoindSectionsRep`: the compactly supported sections over any
  `Q`-stable subset form a smooth representation of `Q`.
* `Representation.compactCoindSectionsTopEquiv`: `Γ_c(G ⧸ H, σ)` is `c-Ind_H^G σ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.10–5.14, pp. 463–465.
-/

public section

noncomputable section

open Function Set Topology
open scoped Pointwise
open Subgroup (mem_invCosetPreimage)

section Support

variable {G V : Type*} [Group G] {H : Subgroup G}

namespace TauCeti

variable [Zero V] {Z : Set (G ⧸ H)}

/-- The support in `Z` of a function on the preimage of `Z ⊆ G ⧸ H`: the image of its support. -/
def sectionSupport (s : H.invCosetPreimage Z → V) : Set Z :=
  (fun x : H.invCosetPreimage Z ↦
    ⟨((x : G)⁻¹ : G), mem_invCosetPreimage.1 x.property⟩) '' support s

theorem sectionSupport_def (s : H.invCosetPreimage Z → V) :
    sectionSupport s =
      (fun x : H.invCosetPreimage Z ↦
        ⟨((x : G)⁻¹ : G), mem_invCosetPreimage.1 x.property⟩) '' support s :=
  (rfl)

@[simp]
theorem sectionSupport_zero :
    sectionSupport (0 : H.invCosetPreimage Z → V) = ∅ := by
  simp [sectionSupport_def]

end TauCeti

end Support

open TauCeti

namespace Representation

section Sections

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H : Subgroup G}

/-- The support in `G ⧸ H` of the restriction of a covariant function `f` to the preimage of `Z` is
the part of the support of `f` in `Z`. -/
theorem image_val_sectionSupport_restrict {σ : Representation A H V} (f : σ.coindV H.subtype)
    (Z : Set (G ⧸ H)) :
    Subtype.val '' sectionSupport (fun x : H.invCosetPreimage Z ↦ f.val x) =
      coindSupport f ∩ Z := by
  rw [sectionSupport_def, coindSupport_def, image_image]
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, mem_invCosetPreimage.1 x.property⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxZ⟩
    exact ⟨⟨x, mem_invCosetPreimage.2 hxZ⟩, hx, rfl⟩

variable [TopologicalSpace G]

/-- The *sections over `Z ⊆ G ⧸ H`* attached to a representation `σ` of `H`: the locally constant
functions `s` on the preimage of `Z` under `g ↦ g⁻¹ H` that satisfy `s (h g) = σ(h) s(g)`. -/
def coindSections (σ : Representation A H V) (Z : Set (G ⧸ H)) :
    Submodule A (H.invCosetPreimage Z → V) where
  carrier := {s | IsLocallyConstant s ∧
    ∀ (h : H) (x y : H.invCosetPreimage Z), (y : G) = h * x → s y = σ h (s x)}
  add_mem' hs ht := ⟨hs.1.add ht.1, fun h x y hxy ↦ by
    rw [Pi.add_apply, Pi.add_apply, hs.2 h x y hxy, ht.2 h x y hxy, map_add]⟩
  zero_mem' := ⟨.const 0, fun h x y _ ↦ by simp⟩
  smul_mem' c s hs := ⟨hs.1.comp (c • ·), fun h x y hxy ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, hs.2 h x y hxy, map_smul]⟩

variable {σ : Representation A H V} {Z : Set (G ⧸ H)} {s : H.invCosetPreimage Z → V}

@[simp]
theorem mem_coindSections_iff : s ∈ σ.coindSections Z ↔ IsLocallyConstant s ∧
    ∀ (h : H) (x y : H.invCosetPreimage Z), (y : G) = h * x → s y = σ h (s x) :=
  .rfl

/-- The support of a section contains the coset of `g⁻¹` exactly when the section is nonzero at
`g`. -/
theorem mk_inv_mem_sectionSupport_iff (hs : s ∈ σ.coindSections Z)
    {x : H.invCosetPreimage Z} :
    ⟨((x : G)⁻¹ : G), mem_invCosetPreimage.1 x.property⟩ ∈ sectionSupport s ↔
      s x ≠ 0 := by
  refine ⟨?_, fun hx ↦ mem_image_of_mem _ hx⟩
  rintro ⟨y, hy, hyx⟩ hx
  exact hy (by rw [apply_eq_of_mk_inv_eq_mk_inv hs.2 (x := x) (y := y)
    (congrArg Subtype.val hyx), hx, map_zero])

variable [SeparatelyContinuousMul G]

/-- The values of a section are smooth vectors of `σ`. -/
theorem isOpen_stabilizer_of_mem_coindSections (hs : s ∈ σ.coindSections Z)
    (x : H.invCosetPreimage Z) : IsOpen (σ.stabilizer (s x) : Set H) := by
  have hx (h : H) : (h * x : G) ∈ H.invCosetPreimage Z :=
    (H.mul_mem_invCosetPreimage_left_iff h).2 x.property
  have e : (σ.stabilizer (s x) : Set H) =
      (fun h : H ↦ (⟨h * x, hx h⟩ : H.invCosetPreimage Z)) ⁻¹' {y | s y = s x} := ext fun h ↦ by
    rw [SetLike.mem_coe, mem_stabilizer, mem_preimage, mem_ofPred_eq,
      hs.2 h x ⟨h * x, hx h⟩ rfl]
  rw [e]
  exact (hs.1.isOpen_fiber _).preimage (by fun_prop)

/-- **The fibre at the base point is the space of smooth vectors of the inducing representation**:
evaluation at `1` identifies the sections over the point `H` of `G ⧸ H` with the smooth vectors of
`σ`. For `H = G`, the coset space is this point. -/
def coindSectionsEvalOneEquiv (σ : Representation A H V) :
    σ.coindSections {((1 : G) : G ⧸ H)} ≃ₗ[A] σ.smoothVectors.toSubmodule where
  toFun s := ⟨s.val ⟨1, by simp⟩,
    mem_smoothVectors_iff.2 (isOpen_stabilizer_of_mem_coindSections s.property _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x ↦ σ ⟨x, Subgroup.mem_invCosetPreimage_singleton_one_iff.1 x.property⟩ v, by
    simpa only [Function.comp_def, Subrepresentation.coe_toRepresentation_apply] using
      ((σ.smoothVectors.toRepresentation.isLocallyConstant_orbit v).comp
        Subtype.val).comp_continuous (continuous_subtypeVal.subtype_mk fun x ↦
          Subgroup.mem_invCosetPreimage_singleton_one_iff.1 x.property),
    fun h x y hxy ↦ by
      rw [← mul_apply_eq_comp, ← map_mul]
      exact congrArg (σ · (v : V)) (Subtype.ext hxy)⟩
  left_inv s := Subtype.ext <| funext fun x ↦
    (s.property.2 ⟨x, Subgroup.mem_invCosetPreimage_singleton_one_iff.1 x.property⟩ ⟨1, by simp⟩ x
      (by simp)).symm
  right_inv v := Subtype.ext <| by
    have h : (⟨1, one_mem H⟩ : H) = 1 := (Subgroup.mk_eq_one H).2 rfl
    simp [h]

@[simp]
theorem coindSectionsEvalOneEquiv_apply (σ : Representation A H V)
    (s : σ.coindSections {((1 : G) : G ⧸ H)}) :
    (σ.coindSectionsEvalOneEquiv s : V) = s.val ⟨1, by simp⟩ :=
  (rfl)

/-- The section over the base point attached to a smooth vector `v` is `h ↦ σ(h) v`. -/
@[simp]
theorem coindSectionsEvalOneEquiv_symm_apply (σ : Representation A H V)
    (v : σ.smoothVectors.toSubmodule) (x : H.invCosetPreimage {((1 : G) : G ⧸ H)}) :
    (σ.coindSectionsEvalOneEquiv.symm v).val x =
      σ ⟨x, Subgroup.mem_invCosetPreimage_singleton_one_iff.1 x.property⟩ v :=
  (rfl)

/-- **The fibre at the base point is the inducing module** for a smooth representation `σ` of `H`:
evaluation at `1` identifies the sections over the point `H` of `G ⧸ H` with `V`. -/
def coindSectionsEvalOneEquivOfIsSmooth (σ : Representation A H V) [IsSmooth σ] :
    σ.coindSections {((1 : G) : G ⧸ H)} ≃ₗ[A] V :=
  σ.coindSectionsEvalOneEquiv.trans
    (.ofTop _ (eq_top_iff.2 fun v _ ↦ IsSmooth.mem_smoothVectors v))

@[simp]
theorem coindSectionsEvalOneEquivOfIsSmooth_apply (σ : Representation A H V) [IsSmooth σ]
    (s : σ.coindSections {((1 : G) : G ⧸ H)}) :
    σ.coindSectionsEvalOneEquivOfIsSmooth s = s.val ⟨1, by simp⟩ := by
  rw [coindSectionsEvalOneEquivOfIsSmooth, LinearEquiv.trans_apply, LinearEquiv.ofTop_apply,
    coindSectionsEvalOneEquiv_apply]

/-- The section over the base point attached to `v ∈ V`, for `σ` smooth, is `h ↦ σ(h) v`. -/
@[simp]
theorem coindSectionsEvalOneEquivOfIsSmooth_symm_apply (σ : Representation A H V) [IsSmooth σ]
    (v : V) (x : H.invCosetPreimage {((1 : G) : G ⧸ H)}) :
    (σ.coindSectionsEvalOneEquivOfIsSmooth.symm v).val x =
      σ ⟨x, Subgroup.mem_invCosetPreimage_singleton_one_iff.1 x.property⟩ v := by
  rw [coindSectionsEvalOneEquivOfIsSmooth, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    coindSectionsEvalOneEquiv_symm_apply, LinearEquiv.coe_ofTop_symm_apply]

variable [ContinuousInv G]

/-- The support of a section over `Z` is a closed subset of `Z`. -/
theorem isClosed_sectionSupport (hs : s ∈ σ.coindSections Z) : IsClosed (sectionSupport s) := by
  have hq : IsOpenQuotientMap fun x : H.invCosetPreimage Z ↦
      (⟨((x : G)⁻¹ : G), mem_invCosetPreimage.1 x.property⟩ : Z) :=
    (QuotientGroup.isOpenQuotientMap_mk_inv.restrictPreimage Z).comp
      (Homeomorph.setCongr (H.invCosetPreimage_def Z)).isOpenQuotientMap
  have h : _ ⁻¹' sectionSupport s = support s := ext fun x ↦ mk_inv_mem_sectionSupport_iff hs
  rw [← hq.isQuotientMap.isCoinducing.isClosed_preimage, h]
  exact (hs.1.isClopen_fiber 0).compl.isClosed

/-- `Γ_c(Z, σ)`: the sections over `Z ⊆ G ⧸ H` whose support is a compact subset of `Z`. -/
def compactCoindSections (σ : Representation A H V) (Z : Set (G ⧸ H)) :
    Submodule A (H.invCosetPreimage Z → V) where
  carrier := {s | s ∈ σ.coindSections Z ∧ IsCompact (sectionSupport s)}
  add_mem' {s t} hs ht := by
    have hst := add_mem hs.1 ht.1
    refine ⟨hst, (hs.2.union ht.2).of_isClosed_subset (isClosed_sectionSupport hst) ?_⟩
    rw [sectionSupport_def, sectionSupport_def, sectionSupport_def, ← image_union]
    exact image_mono (support_add s t)
  zero_mem' := ⟨zero_mem _, by rw [sectionSupport_zero]; exact isCompact_empty⟩
  smul_mem' c s hs := by
    have hcs := (σ.coindSections Z).smul_mem c hs.1
    exact ⟨hcs, hs.2.of_isClosed_subset (isClosed_sectionSupport hcs)
      (image_mono (support_const_smul_subset c s))⟩

@[simp]
theorem mem_compactCoindSections_iff :
    s ∈ σ.compactCoindSections Z ↔ s ∈ σ.coindSections Z ∧ IsCompact (sectionSupport s) :=
  .rfl

theorem compactCoindSections_le_coindSections (σ : Representation A H V) (Z : Set (G ⧸ H)) :
    σ.compactCoindSections Z ≤ σ.coindSections Z :=
  fun _ hs ↦ hs.1

end Sections

section Nonarchimedean

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} {σ : Representation A H V}

variable [WeaklyLocallyCompactSpace G]

/-- A smooth vector `v` of `σ` extends to a vector of compact induction supported near a
given coset: for `g ∈ G`, a neighbourhood `N` of `g` and an open neighbourhood `W` of the coset
of `g⁻¹`, some `f ∈ c-Ind_H^G σ` is equal to `v` on `g K`, for an open subgroup `K` with
`g K ⊆ N`, and is supported in the image of `g K`, which lies in `W`. -/
private theorem exists_mem_compactInduction_forall_mul_eq (g : G) {v : V}
    (hv : IsOpen (σ.stabilizer v : Set H)) {N : Set G} (hN : N ∈ 𝓝 g) {W : Set (G ⧸ H)}
    (hW : IsOpen W) (hg : ((g⁻¹ : G) : G ⧸ H) ∈ W) :
    ∃ K : OpenSubgroup G, (∀ k ∈ K, g * k ∈ N) ∧
      (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) ⊆ W ∧
      ∃ f ∈ σ.compactInduction,
        coindSupport f ⊆ (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) ∧
          ∀ k ∈ K, f.val (g * k) = v := by
  have hπ : IsOpenQuotientMap fun x : G ↦ ((x⁻¹ : G) : G ⧸ H) :=
    QuotientGroup.isOpenQuotientMap_mk_inv
  obtain ⟨O, hO, hOv⟩ := exists_mem_nhds_one_forall_apply_eq hv g
  -- `K` is a compact open subgroup with `g K ⊆ N`, with the image of `g K` in `W`, and with
  -- `H ∩ g K g⁻¹` in the stabilizer of `v`.
  obtain ⟨K, hKc, hK⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup
    (G := G)).mem_iff.1 (Filter.inter_mem (Filter.inter_mem
      ((continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hN))
      (((hW.preimage hπ.continuous).preimage (continuous_const_mul g)).mem_nhds
        (by simpa using hg))) hO)
  refine ⟨K, fun k hk ↦ (hK hk).1.1, ?_, ?_⟩
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact (hK hk).1.2
  · obtain ⟨f, hfK, hfg, hfU⟩ := σ.exists_coindV_le_stabilizer_val_eq (K := (K : Subgroup G)) g
      fun h hh ↦ hOv h (hK hh).2
    have hfs : f ∈ (σ.coind H.subtype).smoothVectors :=
      mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hfK⟩
    refine ⟨f, mem_compactInduction_iff.2 ⟨hfs, ?_⟩, hfU, fun k hk ↦ ?_⟩
    · exact ((hKc.image (continuous_const_mul g)).image hπ.continuous).of_isClosed_subset
        (isClosed_coindSupport_of_mem_smoothVectors hfs) hfU
    · rw [← coe_coind_apply, mem_stabilizer.1 (hfK hk), hfg]

/-- A function `s` on the preimage of `Z` extends over a clopen subset `U` of `W`: there is a vector
of compact induction supported in `U` which agrees with `s` wherever both `s` and `U` live. -/
private def ExtendsOver (σ : Representation A H V) {Z : Set (G ⧸ H)}
    (s : H.invCosetPreimage Z → V) (W U : Set (G ⧸ H)) : Prop :=
  IsClopen U ∧ U ⊆ W ∧ ∃ f ∈ σ.compactInduction, coindSupport f ⊆ U ∧
    ∀ x : H.invCosetPreimage Z, (x : G) ∈ H.invCosetPreimage U → f.val x = s x

omit [WeaklyLocallyCompactSpace G] in
/-- Extensions over `U₁` and `U₂` glue: add to the first the part of the second supported off
`U₁`. -/
private theorem ExtendsOver.union {Z W U₁ U₂ : Set (G ⧸ H)} {s : H.invCosetPreimage Z → V}
    (h₁ : ExtendsOver σ s W U₁) (h₂ : ExtendsOver σ s W U₂) : ExtendsOver σ s W (U₁ ∪ U₂) := by
  obtain ⟨hU₁, hU₁W, f₁, hf₁, hfU₁, hfs₁⟩ := h₁
  obtain ⟨hU₂, hU₂W, f₂, hf₂, hfU₂, hfs₂⟩ := h₂
  obtain ⟨f₃, hf₃, hf₃'⟩ := exists_mem_compactInduction_indicator hf₂ hU₁.compl
  have h₁ {x : G} (hx : x ∉ H.invCosetPreimage U₁) : f₁.val x = 0 :=
    coindV_apply_eq_zero_of_coindSupport_subset hfU₁ (mt mem_invCosetPreimage.2 hx)
  have h₂ {x : G} (hx : x ∉ H.invCosetPreimage U₂) : f₂.val x = 0 :=
    coindV_apply_eq_zero_of_coindSupport_subset hfU₂ (mt mem_invCosetPreimage.2 hx)
  refine ⟨hU₁.union hU₂, union_subset hU₁W hU₂W, f₁ + f₃,
    σ.compactInduction.toSubmodule.add_mem hf₁ hf₃, ?_, fun x hx ↦ ?_⟩
  · rw [coindSupport_def]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hxU
    rw [mem_union, not_or, ← mem_invCosetPreimage, ← mem_invCosetPreimage] at hxU
    refine hx ?_
    rw [Submodule.coe_add, Pi.add_apply, h₁ hxU.1, hf₃', zero_add]
    exact indicator_apply_eq_zero.2 fun _ ↦ h₂ hxU.2
  · rw [Submodule.coe_add, Pi.add_apply, hf₃']
    by_cases hx₁ : (x : G) ∈ H.invCosetPreimage U₁
    · rw [indicator_of_notMem (by simpa using hx₁), add_zero, hfs₁ x hx₁]
    · have hx₂ : (x : G) ∈ H.invCosetPreimage U₂ :=
        mem_invCosetPreimage.2 ((mem_invCosetPreimage.1 hx).resolve_left
          (mt mem_invCosetPreimage.2 hx₁))
      rw [indicator_of_mem (by simpa using hx₁), hfs₂ x hx₂, h₁ hx₁, zero_add]

/-- A section over `Z ⊆ W`, with `W` open, extends over a neighbourhood of each point of `Z`. -/
private theorem exists_mem_nhds_extendsOver {Z W : Set (G ⧸ H)} (hW : IsOpen W)
    (hZW : Z ⊆ W) {s : H.invCosetPreimage Z → V} (hs : s ∈ σ.coindSections Z)
    (x : H.invCosetPreimage Z) :
    ∃ U ∈ 𝓝 (((x : G)⁻¹ : G) : G ⧸ H), ExtendsOver σ s W U := by
  obtain ⟨N, hN, hNs⟩ := isOpen_induced_iff.1 (hs.1.isOpen_fiber (s x))
  have hNs' (y : H.invCosetPreimage Z) : (y : G) ∈ N ↔ s y = s x := Set.ext_iff.1 hNs y
  obtain ⟨K, hKN, hUW, f, hf, hfU, hfK⟩ :=
    exists_mem_compactInduction_forall_mul_eq (x : G) (isOpen_stabilizer_of_mem_coindSections hs x)
      (hN.mem_nhds ((hNs' x).2 rfl)) hW (hZW (mem_invCosetPreimage.1 x.property))
  have hU := QuotientGroup.isClopen_image_mk_inv_mul_openSubgroup (H := H) (x : G) K
  refine ⟨_, hU.isOpen.mem_nhds ⟨x, ⟨1, one_mem K, mul_one _⟩, rfl⟩, hU, hUW, f, hf, hfU, ?_⟩
  -- A point `y` over the image of `x K` is `h x k`, where both functions are `σ(h) s(x)`.
  intro y hyU
  obtain ⟨_, ⟨k, hk, rfl⟩, hy⟩ := mem_invCosetPreimage.1 hyU
  have hh : (y : G) * ((x : G) * k)⁻¹ ∈ H := QuotientGroup.mk_inv_eq_mk_inv_iff.1 hy.symm
  have hyh : (y : G) = (⟨_, hh⟩ : H) * ((x : G) * k) := (inv_mul_cancel_right _ _).symm
  have hxk : (x : G) * k ∈ H.invCosetPreimage Z :=
    mem_invCosetPreimage.2 <|
      (congrArg (· ∈ Z) hy).mpr (mem_invCosetPreimage.1 y.property)
  rw [apply_eq_of_mk_inv_eq_mk_inv hs.2 (x := ⟨_, hxk⟩) hy.symm,
    (hNs' ⟨_, hxk⟩).1 (hKN k hk)]
  exact (congrArg f.val hyh).trans ((f.property ⟨_, hh⟩ _).trans (congrArg _ (hfK k hk)))

/-- **Extension of compactly supported sections.** Let `G` be locally profinite. A compactly
supported section over a subset `Z` of `G ⧸ H` is the restriction of a vector of compact
induction, whose support may be taken inside a given open subset `W` containing `Z`. -/
theorem exists_mem_compactInduction_forall_eq_of_mem_compactCoindSections
    {Z W : Set (G ⧸ H)} (hW : IsOpen W) (hZW : Z ⊆ W) {s : H.invCosetPreimage Z → V}
    (hs : s ∈ σ.compactCoindSections Z) :
    ∃ f ∈ σ.compactInduction, coindSupport f ⊆ W ∧
      ∀ x : H.invCosetPreimage Z, f.val x = s x := by
  obtain ⟨hs, hsc⟩ := hs
  -- Glue the extensions near the points of the support, which is compact.
  obtain ⟨U, hsU, -, hUW, f, hf, hfU, hfs⟩ :
      ∃ U : Set (G ⧸ H), Subtype.val '' sectionSupport s ⊆ U ∧ ExtendsOver σ s W U := by
    refine (hsc.image continuous_subtypeVal).induction_on
      (p := fun S ↦ ∃ U : Set (G ⧸ H), S ⊆ U ∧ ExtendsOver σ s W U)
      ⟨∅, subset_rfl, isClopen_empty, empty_subset _, 0, zero_mem σ.compactInduction.toSubmodule,
        by simp, fun x hx ↦ (mem_invCosetPreimage.1 hx).elim⟩
      (fun S T hST ⟨U, hTU, h⟩ ↦ ⟨U, hST.trans hTU, h⟩)
      (fun S T ⟨U₁, hS, h₁⟩ ⟨U₂, hT, h₂⟩ ↦ ⟨U₁ ∪ U₂, union_subset_union hS hT, h₁.union h₂⟩) ?_
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    obtain ⟨U, hU, h⟩ := exists_mem_nhds_extendsOver hW hZW hs x
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, U, subset_rfl, h⟩
  refine ⟨f, hf, hfU.trans hUW, fun x ↦ ?_⟩
  by_cases hx : (x : G) ∈ H.invCosetPreimage U
  · exact hfs x hx
  · rw [coindV_apply_eq_zero_of_coindSupport_subset hfU (mt mem_invCosetPreimage.2 hx)]
    by_contra h
    exact hx (mem_invCosetPreimage.2
      (hsU ⟨_, (mk_inv_mem_sectionSupport_iff hs).2 (Ne.symm h), rfl⟩))

end Nonarchimedean

section Restrict

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} {W U Z : Set (G ⧸ H)}

section Defs

variable (σ : Representation A H V)

/-- The vectors of compact induction whose support modulo `H` is contained in a subset `W` of
`G ⧸ H`. -/
def compactInductionIn (W : Set (G ⧸ H)) : Submodule A σ.compactInduction.toSubmodule where
  carrier := {f | ∀ x : G, x ∉ H.invCosetPreimage W → f.val.val x = 0}
  add_mem' hf hf' x hx := by
    simpa using congrArg₂ (· + ·) (hf x hx) (hf' x hx)
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by simpa using congrArg (c • ·) (hf x hx)

variable {σ}

theorem mem_compactInductionIn_iff {f : σ.compactInduction.toSubmodule} :
    f ∈ σ.compactInductionIn W ↔ ∀ x : G, x ∉ H.invCosetPreimage W → f.val.val x = 0 :=
  .rfl

@[simp]
theorem mem_compactInductionIn_iff_coindSupport_subset {f : σ.compactInduction.toSubmodule} :
    f ∈ σ.compactInductionIn W ↔ coindSupport f.val ⊆ W := by
  rw [mem_compactInductionIn_iff, coindSupport_def, image_subset_iff]
  simp only [subset_def, mem_support, mem_preimage, mem_invCosetPreimage, not_imp_comm]

/-- **A uniform bound for the supports.** The vectors in a finitely generated submodule of
`c-Ind_H^G σ` are supported in one compact subset of `G ⧸ H`. -/
theorem exists_isCompact_le_compactInductionIn
    {N : Submodule A σ.compactInduction.toSubmodule} (hN : N.FG) :
    ∃ S : Set (G ⧸ H), IsCompact S ∧ N ≤ σ.compactInductionIn S := by
  obtain ⟨s, rfl⟩ := hN
  exact ⟨⋃ w ∈ s, coindSupport w.val,
    s.isCompact_biUnion fun w _ ↦ (mem_compactInduction_iff.1 w.property).2,
    Submodule.span_le.2 fun w hw ↦ mem_compactInductionIn_iff_coindSupport_subset.2 fun _ hx ↦
      mem_iUnion₂.2 ⟨w, hw, hx⟩⟩

variable (σ)

theorem compactInductionIn_mono (h : U ⊆ W) : σ.compactInductionIn U ≤ σ.compactInductionIn W :=
  fun _ hf x hx ↦ hf x fun hx' ↦
    hx (mem_invCosetPreimage.2 (h (mem_invCosetPreimage.1 hx')))

@[simp]
theorem compactInductionIn_univ : σ.compactInductionIn (univ : Set (G ⧸ H)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx ↦ (hx (by simp)).elim

@[simp]
theorem compactInductionIn_empty : σ.compactInductionIn (∅ : Set (G ⧸ H)) = ⊥ :=
  eq_bot_iff.2 fun _ hf ↦ Subtype.ext (Subtype.ext (funext fun x ↦ hf x (by simp)))

/-- Only the zero vector is supported both in `W` and in its complement. -/
theorem disjoint_compactInductionIn_compl :
    Disjoint (σ.compactInductionIn W) (σ.compactInductionIn Wᶜ) :=
  Submodule.disjoint_def.2 fun f hf hf' ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    by_cases hx : x ∈ H.invCosetPreimage W
    · exact hf' x fun h ↦ mem_invCosetPreimage.1 h (mem_invCosetPreimage.1 hx)
    · exact hf x hx

/-- Translation by `g` maps the vectors supported in `W` onto the vectors supported in `g W`. -/
theorem map_compactInductionIn (g : G) :
    (σ.compactInductionIn W).map (σ.compactInduction.toRepresentation g) =
      σ.compactInductionIn (g • W) := by
  have hmem (g : G) {W : Set (G ⧸ H)} {f : σ.compactInduction.toSubmodule}
      (hf : f ∈ σ.compactInductionIn W) :
      σ.compactInduction.toRepresentation g f ∈ σ.compactInductionIn (g • W) := by
    rw [mem_compactInductionIn_iff_coindSupport_subset] at hf ⊢
    rw [Subrepresentation.coe_toRepresentation_apply, coindSupport_coind_apply]
    exact image_mono hf
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf ↦ hmem g hf) fun f hf ↦
    Submodule.mem_map.2 ⟨σ.compactInduction.toRepresentation g⁻¹ f, ?_, self_inv_apply _ g f⟩
  simpa only [inv_smul_smul] using hmem g⁻¹ hf

variable {σ} in
/-- An intertwining map of inducing representations does not enlarge supports. -/
theorem compactInductionMap_mem_compactInductionIn {V' : Type*} [AddCommMonoid V'] [Module A V']
    {τ : Representation A H V'} (φ : σ.IntertwiningMap τ) {f : σ.compactInduction.toSubmodule}
    (hf : f ∈ σ.compactInductionIn W) : compactInductionMap φ f ∈ τ.compactInductionIn W :=
  mem_compactInductionIn_iff.2 fun x hx ↦ by
    rw [compactInductionMap_apply_apply, mem_compactInductionIn_iff.1 hf x hx, map_zero]

variable {Q : Subgroup G}

/-- The vectors of `c-Ind_H^G σ` supported in a `Q`-stable subset `W` of `G ⧸ H` form a
subrepresentation of the restriction of `c-Ind_H^G σ` to `Q`. -/
abbrev compactInductionInSubrep (W : SubMulAction Q (G ⧸ H)) :
    Subrepresentation (σ.compactInduction.toRepresentation.comp Q.subtype) where
  toSubmodule := σ.compactInductionIn W
  apply_mem_toSubmodule q f hf := mem_compactInductionIn_iff.2 fun x hx ↦ by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, compactInduction_apply_apply]
    exact hf _ (mt (Subgroup.mul_mem_invCosetPreimage_right_iff W).1 hx)

/-- For `Q`-stable subsets `U` and `W` of `G ⧸ H`, the vectors supported in `W` and in `U` form a
subrepresentation of those supported in `W`. -/
abbrev compactInductionInSubrepOf (U W : SubMulAction Q (G ⧸ H)) :
    Subrepresentation (σ.compactInductionInSubrep W).toRepresentation :=
  (σ.compactInductionInSubrep U).comap (σ.compactInductionInSubrep W).subtype

end Defs

variable [ContinuousInv G] {σ : Representation A H V}

/-- The restriction of a vector of compact induction supported in `W` to the preimage of
`Z = W \ U`, for `U` open, is a compactly supported section over `Z`. -/
private theorem restrict_mem_compactCoindSections (hU : IsOpen U) (hZ : Z = W \ U)
    {f : σ.compactInduction.toSubmodule} (hf : f ∈ σ.compactInductionIn W) :
    (fun x : H.invCosetPreimage Z ↦ f.val.val x) ∈ σ.compactCoindSections Z := by
  obtain ⟨hfs, hfc⟩ := mem_compactInduction_iff.1 f.property
  refine ⟨⟨(isLocallyConstant_coindV_of_mem_smoothVectors hfs).comp_continuous
    continuous_subtypeVal, fun h x y hxy ↦ ?_⟩, ?_⟩
  · exact (congrArg f.val.val hxy).trans (f.val.property h x)
  · -- The support is the intersection of the compact support of `f` with the closed set `Uᶜ`.
    rw [Subtype.isCompact_iff, image_val_sectionSupport_restrict, hZ, Set.sdiff_eq, ← inter_assoc,
      inter_eq_left.2 (mem_compactInductionIn_iff_coindSupport_subset.1 hf)]
    exact hfc.inter_right hU.isClosed_compl

/-- **Restriction to a stratum.** For `U ⊆ G ⧸ H` open and `Z = W \ U`, a vector of compact
induction supported in `W` restricts to a compactly supported section over `Z`. -/
def compactInductionRestrict (σ : Representation A H V) (hU : IsOpen U) (hZ : Z = W \ U) :
    σ.compactInductionIn W →ₗ[A] σ.compactCoindSections Z where
  toFun f := ⟨fun x ↦ f.val.val.val x, restrict_mem_compactCoindSections hU hZ f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem compactInductionRestrict_apply (hU : IsOpen U) (hZ : Z = W \ U)
    (f : σ.compactInductionIn W) (x : H.invCosetPreimage Z) :
    (σ.compactInductionRestrict hU hZ f).val x = f.val.val.val x :=
  (rfl)

/-- The kernel of restriction to `W \ U` consists of the vectors supported in `U`. -/
theorem ker_compactInductionRestrict (hU : IsOpen U) (hZ : Z = W \ U) :
    LinearMap.ker (σ.compactInductionRestrict hU hZ) =
      (σ.compactInductionIn U).comap (σ.compactInductionIn W).subtype := by
  ext f
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, mem_compactInductionIn_iff]
  subst hZ
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Subtype.ext (funext fun x ↦
    h x (mt mem_invCosetPreimage.1 (mem_invCosetPreimage.1 x.property).2))⟩
  by_cases hxW : x ∈ H.invCosetPreimage W
  · exact congrFun (congrArg Subtype.val h) ⟨x,
      mem_invCosetPreimage.2 ⟨mem_invCosetPreimage.1 hxW, mt mem_invCosetPreimage.2 hx⟩⟩
  · exact f.property x hxW

end Restrict

section Span

variable {A G W : Type*} [Semiring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid W] [Module A W] {H : Subgroup G} {τ : Representation A H W}

/-- **The vectors supported in a set of cosets are spanned by standard functions.** For an open
subgroup `H` and a smooth representation `τ` of `H`, the vectors of `c-Ind_H^G τ` supported in the
cosets `y H` of the elements `y` of `Y ⊆ G` are spanned by the translates `[y, w]` by `y ∈ Y` of the
identity-coset vectors. -/
theorem compactInductionIn_image_mk_eq_span [IsSmooth τ] (hH : IsOpen (H : Set G)) (Y : Set G) :
    τ.compactInductionIn ((QuotientGroup.mk : G → G ⧸ H) '' Y) =
      Submodule.span A {f | ∃ y ∈ Y, ∃ w : W,
        τ.compactInduction.toRepresentation y (compactInductionUnit hH w) = f} := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) (Submodule.span_le.2 ?_)
  · rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH f]
    refine Submodule.sum_mem _ fun q hq ↦ Submodule.subset_span ?_
    obtain ⟨y, hy, rfl⟩ := mem_compactInductionIn_iff_coindSupport_subset.1 hf
      ((finite_coindSupport_of_isOpen hH f).mem_toFinset.1 hq)
    -- The chosen representative of `y H` is `y h` with `h ∈ H`, and `[y h, w] = [y, τ h w]`.
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H y
    refine ⟨y, hy, τ h (f.val.val (y : G ⧸ H).out⁻¹), ?_⟩
    rw [← compactInductionUnit_apply, IntertwiningMap.isIntertwining, MonoidHom.comp_apply,
      Subgroup.subtype_apply, ← mul_apply_eq_comp, ← map_mul, hh]
  · rintro _ ⟨y, hy, w, rfl⟩
    refine mem_compactInductionIn_iff.2 fun x hx ↦ ?_
    rw [compactInduction_apply_apply, compactInductionUnit_apply_val_val, dite_eq_right]
    refine fun hxy ↦ hx (Subgroup.mem_invCosetPreimage.2 ⟨y, hy, QuotientGroup.eq.2 ?_⟩)
    simpa using inv_mem hxy

end Span

section Compl

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} {U : Set (G ⧸ H)}

/-- **Compact induction is the direct sum of the vectors supported in a clopen subset** of `G ⧸ H`
and of those supported in its complement. If `H` is open, every subset of `G ⧸ H` is clopen. -/
theorem isCompl_compactInductionIn_compl (σ : Representation A H V) (hU : IsClopen U) :
    IsCompl (σ.compactInductionIn U) (σ.compactInductionIn Uᶜ) := by
  refine ⟨σ.disjoint_compactInductionIn_compl, codisjoint_iff_le_sup.2 fun f _ ↦ ?_⟩
  obtain ⟨f₁, hf₁, h₁⟩ := exists_mem_compactInduction_indicator f.property hU
  obtain ⟨f₂, hf₂, h₂⟩ := exists_mem_compactInduction_indicator f.property hU.compl
  refine Submodule.mem_sup.2 ⟨⟨f₁, hf₁⟩, fun x hx ↦ (h₁ x).trans (indicator_of_notMem hx _),
    ⟨f₂, hf₂⟩, fun x hx ↦ (h₂ x).trans (indicator_of_notMem hx _),
    Subtype.ext (Subtype.ext (funext fun x ↦ ?_))⟩
  have hc : H.invCosetPreimage Uᶜ = (H.invCosetPreimage U)ᶜ := by
    simp only [Subgroup.invCosetPreimage_def, preimage_compl]
  simp only [Submodule.coe_add, Pi.add_apply, h₁, h₂, hc]
  exact congrFun (indicator_self_add_compl _ _) x

end Compl

section RestrictSurjective

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommMonoid V] [Module A V] {H : Subgroup G}
  {W U Z : Set (G ⧸ H)} {σ : Representation A H V}

/-- **Restriction to a stratum is surjective**, for `G` locally profinite and `U`, `W` open. -/
theorem compactInductionRestrict_surjective (hU : IsOpen U) (hW : IsOpen W) (hZ : Z = W \ U) :
    Surjective (σ.compactInductionRestrict hU hZ) := by
  rintro ⟨s, hs⟩
  obtain ⟨f, hf, hfW, hfs⟩ := exists_mem_compactInduction_forall_eq_of_mem_compactCoindSections hW
    (hZ ▸ sdiff_subset) hs
  exact ⟨⟨⟨f, hf⟩, mem_compactInductionIn_iff_coindSupport_subset.2 hfW⟩,
    Subtype.ext (funext hfs)⟩

variable (σ) in
/-- **Compactly supported sections over an open subset `W`** of `G ⧸ H` are the vectors of compact
induction supported in `W`. -/
def compactInductionInEquiv (hW : IsOpen W) :
    σ.compactInductionIn W ≃ₗ[A] σ.compactCoindSections W :=
  .ofBijective (σ.compactInductionRestrict isOpen_empty sdiff_empty.symm)
    ⟨fun f f' h ↦ Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      by_cases hx : x ∈ H.invCosetPreimage W
      · exact congrFun (congrArg Subtype.val h) ⟨x, hx⟩
      · rw [f.property x hx, f'.property x hx],
    compactInductionRestrict_surjective isOpen_empty hW sdiff_empty.symm⟩

@[simp]
theorem compactInductionInEquiv_apply (hW : IsOpen W) (f : σ.compactInductionIn W)
    (x : H.invCosetPreimage W) : (σ.compactInductionInEquiv hW f).val x = f.val.val.val x :=
  (rfl)

/-- The vector of compact induction attached to a section over an open subset agrees with the
section there. -/
@[simp]
theorem compactInductionInEquiv_symm_apply (hW : IsOpen W) (s : σ.compactCoindSections W)
    (x : H.invCosetPreimage W) :
    ((σ.compactInductionInEquiv hW).symm s).val.val.val x = s.val x := by
  rw [← compactInductionInEquiv_apply hW, LinearEquiv.apply_symm_apply]

end RestrictSurjective

section AddCommGroup

variable {A G V : Type*} [Ring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {H : Subgroup G} {W : Set (G ⧸ H)}

/-- The vectors of compact induction supported in `W` form an additive group. -/
instance compactInductionIn.instAddCommGroup (σ : Representation A H V) :
    AddCommGroup (σ.compactInductionIn W) :=
  Submodule.addCommGroup (M := σ.compactInduction.toSubmodule) _

end AddCommGroup

section Stratum

variable {A G V : Type*} [Ring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module A V] {H : Subgroup G}
  {W U Z : Set (G ⧸ H)}

/-- **The successive quotients of the support filtration of compact induction**: for `U` and `W`
open, the vectors supported in `W` modulo those supported in `U` are the compactly supported
sections over `W \ U`. -/
def compactInductionStratumEquiv (σ : Representation A H V) (hU : IsOpen U)
    (hW : IsOpen W) (hZ : Z = W \ U) :
    (σ.compactInductionIn W ⧸ (σ.compactInductionIn U).comap (σ.compactInductionIn W).subtype)
      ≃ₗ[A] σ.compactCoindSections Z :=
  (Submodule.quotEquivOfEq _ _ (ker_compactInductionRestrict hU hZ).symm).trans
    ((σ.compactInductionRestrict hU hZ).quotKerEquivOfSurjective
      (compactInductionRestrict_surjective hU hW hZ))

@[simp]
theorem compactInductionStratumEquiv_mk (σ : Representation A H V) (hU : IsOpen U)
    (hW : IsOpen W) (hZ : Z = W \ U) (f : σ.compactInductionIn W) :
    σ.compactInductionStratumEquiv hU hW hZ (Submodule.Quotient.mk f) =
      σ.compactInductionRestrict hU hZ f :=
  (rfl)

end Stratum

section Rep

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V] {H Q : Subgroup G}

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul G] [ContinuousInv G]

/-- Right translation by `q ∈ Q` preserves the compactly supported sections over a `Q`-stable
subset. -/
private theorem translate_mem_compactCoindSections {σ : Representation A H V}
    (Z : SubMulAction Q (G ⧸ H)) (q : Q) {s : H.invCosetPreimage (Z : Set (G ⧸ H)) → V}
    (hs : s ∈ σ.compactCoindSections (Z : Set (G ⧸ H))) :
    (fun x : H.invCosetPreimage (Z : Set (G ⧸ H)) ↦
      s ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_right_iff Z).2 x.property⟩) ∈
      σ.compactCoindSections (Z : Set (G ⧸ H)) := by
  refine ⟨⟨hs.1.1.comp_continuous (by fun_prop), fun h x y hxy ↦
    hs.1.2 h _ _ ((congrArg (· * (q : G)) hxy).trans (mul_assoc _ _ _))⟩, ?_⟩
  -- The support is the translate of the support of `s` by `q`.
  have h : Subtype.val '' sectionSupport
      (fun x : H.invCosetPreimage (Z : Set (G ⧸ H)) ↦
        s ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_right_iff Z).2 x.property⟩) =
        ((q : G) • ·) '' (Subtype.val '' sectionSupport s) := by
    simp only [sectionSupport_def, image_image]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : ((y : G) * (q⁻¹ : Q)) * q = y := by simp
      refine ⟨⟨y * (q⁻¹ : Q), (Subgroup.mul_mem_invCosetPreimage_right_iff Z).2 y.property⟩, ?_,
        by simp⟩
      simpa only [mem_support, hy'] using hy
  rw [Subtype.isCompact_iff, h]
  exact ((Subtype.isCompact_iff.1 hs.2)).image (continuous_const_smul _)

/-- **The representation of `Q` on compactly supported sections** over a `Q`-stable subset `Z` of
`G ⧸ H`, by right translation: `(q s)(x) = s(x q)`. -/
def compactCoindSectionsRep (σ : Representation A H V) (Z : SubMulAction Q (G ⧸ H)) :
    Representation A Q (σ.compactCoindSections (Z : Set (G ⧸ H))) where
  toFun q :=
    { toFun s := ⟨_, translate_mem_compactCoindSections Z q s.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun s ↦ Subtype.ext <| funext fun x ↦
    congrArg s.val (Subtype.ext (by simp))
  map_mul' q q' := LinearMap.ext fun s ↦ Subtype.ext <| funext fun x ↦
    congrArg s.val (Subtype.ext (by simp [mul_assoc]))

@[simp]
theorem compactCoindSectionsRep_apply (σ : Representation A H V) (Z : SubMulAction Q (G ⧸ H))
    (q : Q) (s : σ.compactCoindSections (Z : Set (G ⧸ H)))
    (x : H.invCosetPreimage (Z : Set (G ⧸ H))) :
    (σ.compactCoindSectionsRep Z q s).val x =
      s.val ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_right_iff Z).2 x.property⟩ :=
  (rfl)

/-- **Restriction to the closed complement of a `Q`-stable open subset `Y`**, as a map of
representations of `Q` from `c-Ind_H^G σ` to the compactly supported sections over `Yᶜ`. -/
def compactInductionRestrictCompl (σ : Representation A H V) (Y : SubMulAction Q (G ⧸ H))
    (hY : IsOpen (Y : Set (G ⧸ H))) :
    IntertwiningMap (σ.compactInduction.toRepresentation.comp Q.subtype)
      (σ.compactCoindSectionsRep Yᶜ) where
  toLinearMap := σ.compactInductionRestrict hY
      ((SubMulAction.coe_compl Y).trans (compl_eq_univ_sdiff _)) ∘ₗ
    LinearMap.id.codRestrict _ fun f ↦ by simp
  isIntertwining' q := LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦ by
    simp only [LinearMap.comp_apply, compactCoindSectionsRep_apply, compactInductionRestrict_apply,
      LinearMap.codRestrict_apply, LinearMap.id_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
      compactInduction_apply_apply]

-- Not a `simp` lemma: `SubMulAction.coe_compl` rewrites the type of the left-hand side.
theorem compactInductionRestrictCompl_apply (σ : Representation A H V)
    (Y : SubMulAction Q (G ⧸ H)) (hY : IsOpen (Y : Set (G ⧸ H)))
    (f : σ.compactInduction.toSubmodule) (x : H.invCosetPreimage (↑Yᶜ : Set (G ⧸ H))) :
    (σ.compactInductionRestrictCompl Y hY f).val x = f.val.val x :=
  (rfl)

end SeparatelyContinuousMul

variable [IsTopologicalGroup G]

/-- For any topological group `G`, the compactly supported sections over any `Q`-stable subset of
`G ⧸ H` form a smooth representation of `Q`. -/
instance isSmooth_compactCoindSectionsRep {σ : Representation A H V}
    (Z : SubMulAction Q (G ⧸ H)) : IsSmooth (σ.compactCoindSectionsRep Z) where
  isOpen_stabilizer s := by
    obtain ⟨K, hK1, hK⟩ := exists_mem_nhds_one_forall_eq_of_isCompact s.property.1.1
      s.property.1.2 (by
        simpa only [Subtype.isCompact_iff, sectionSupport_def, image_image] using s.property.2)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) <| Filter.mem_of_superset
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hK1)) fun q hq ↦
        mem_stabilizer.2 <| Subtype.ext <| funext fun x ↦ ?_
    rw [compactCoindSectionsRep_apply]
    exact hK _ _ (by simpa using hq)

/-- A compactly supported section over the whole of `G ⧸ H`, as a function on `G`, is a vector of
compact induction. -/
private theorem exists_mk_mem_compactInduction {σ : Representation A H V} {Z : Set (G ⧸ H)}
    (hZ : ∀ x : G, x ∈ H.invCosetPreimage Z) {s : H.invCosetPreimage Z → V}
    (hs : s ∈ σ.compactCoindSections Z) :
    ∃ hf : (fun x ↦ s ⟨x, hZ x⟩) ∈ σ.coindV H.subtype,
      (⟨_, hf⟩ : σ.coindV H.subtype) ∈ σ.compactInduction := by
  obtain ⟨⟨hl, hσ⟩, hc⟩ := hs
  refine ⟨mem_coindV.2 fun h x ↦ hσ h ⟨x, hZ x⟩ ⟨h * x, hZ _⟩ rfl,
    mem_compactInduction_iff_isLocallyConstant.2 ⟨hl.comp_continuous (by fun_prop), ?_⟩⟩
  have hZ' : Z = univ := eq_univ_of_forall fun t ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective t
    simpa using hZ x⁻¹
  convert Subtype.isCompact_iff.1 hc using 1
  rw [← inter_univ (coindSupport _), ← hZ']
  -- The restriction of `x ↦ s ⟨x, hZ x⟩` to the preimage of `Z` is `s`, by eta for subtypes.
  exact (image_val_sectionSupport_restrict _ Z).symm

variable (Q) in
/-- **Compact induction is the space of compactly supported sections over `G ⧸ H`**, for any
topological group `G`, as a representation of any subgroup `Q` of `G`. -/
def compactCoindSectionsTopEquiv (σ : Representation A H V) :
    (σ.compactCoindSectionsRep (⊤ : SubMulAction Q (G ⧸ H))).Equiv
      (σ.compactInduction.toRepresentation.comp Q.subtype) :=
  .mk
    { toFun s :=
        ⟨⟨fun x ↦ s.val ⟨x, by simp⟩,
          (exists_mk_mem_compactInduction (by simp) s.property).fst⟩,
          (exists_mk_mem_compactInduction (by simp) s.property).snd⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := ⟨fun x ↦ f.val.val x,
        restrict_mem_compactCoindSections (W := univ) isOpen_empty (by simp) (by simp)⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    fun q ↦ LinearMap.ext fun s ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        compactCoindSectionsRep_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
        compactInduction_apply_apply]

-- Not a `simp` lemma: `SubMulAction.coe_top` rewrites the type of the left-hand side.
theorem compactCoindSectionsTopEquiv_apply (σ : Representation A H V)
    (s : σ.compactCoindSections ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H)))
    (x : H.invCosetPreimage ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H))) :
    (compactCoindSectionsTopEquiv Q σ s).val.val x = s.val x :=
  (rfl)

-- Not a `simp` lemma: `SubMulAction.coe_top` rewrites the type of the left-hand side.
theorem compactCoindSectionsTopEquiv_symm_apply (σ : Representation A H V)
    (f : σ.compactInduction.toSubmodule)
    (x : H.invCosetPreimage ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H))) :
    ((compactCoindSectionsTopEquiv Q σ).symm f).val x = f.val.val x := by
  rw [← compactCoindSectionsTopEquiv_apply, Representation.Equiv.apply_symm_apply]

end Rep

section StratumRep

variable {A G V : Type*} [Ring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module A V] {H Q : Subgroup G}

/-- **The successive quotients of a `Q`-stable support filtration of compact induction**: for open
`Q`-stable subsets `U` and `W` of `G ⧸ H` with `Z = W \ U`, the equivalence
`Representation.compactInductionStratumEquiv` commutes with the action of `Q`. -/
def compactInductionStratumRepEquiv (σ : Representation A H V) {U W Z : SubMulAction Q (G ⧸ H)}
    (hU : IsOpen (U : Set (G ⧸ H))) (hW : IsOpen (W : Set (G ⧸ H)))
    (hZ : (Z : Set (G ⧸ H)) = (W : Set (G ⧸ H)) \ U) :
    (σ.compactInductionInSubrepOf U W).quotient.Equiv (σ.compactCoindSectionsRep Z) :=
  .mk ((Submodule.quotEquivOfEq _ _ (by
      rw [Subrepresentation.toSubmodule_comap, Subrepresentation.toLinearMap_subtype])).trans
      (σ.compactInductionStratumEquiv hU hW hZ)) fun q ↦ LinearMap.ext fun f ↦ by
    induction f using Submodule.Quotient.induction_on with | H f =>
    refine Subtype.ext (funext fun x ↦ ?_)
    -- `Subrepresentation.quotient_apply_mk` is stated with `⟦f⟧`, so restate it with
    -- `Submodule.Quotient.mk f` before rewriting.
    have hq : (σ.compactInductionInSubrepOf U W).quotient q (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk ((σ.compactInductionInSubrep W).toRepresentation q f) :=
      Subrepresentation.quotient_apply_mk _ q f
    simp only [LinearMap.comp_apply, hq, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      Submodule.quotEquivOfEq_mk, compactInductionStratumEquiv_mk, compactInductionRestrict_apply,
      compactCoindSectionsRep_apply]
    exact compactInduction_apply_apply f.val q x

@[simp]
theorem compactInductionStratumRepEquiv_mk (σ : Representation A H V)
    {U W Z : SubMulAction Q (G ⧸ H)} (hU : IsOpen (U : Set (G ⧸ H)))
    (hW : IsOpen (W : Set (G ⧸ H))) (hZ : (Z : Set (G ⧸ H)) = (W : Set (G ⧸ H)) \ U)
    (f : σ.compactInductionIn (W : Set (G ⧸ H))) :
    σ.compactInductionStratumRepEquiv hU hW hZ (Submodule.Quotient.mk f) =
      σ.compactInductionRestrict hU hZ f :=
  (rfl)

end StratumRep

section ExactSequence

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommMonoid V] [Module A V] {H Q : Subgroup G}
  (σ : Representation A H V) (Y : SubMulAction Q (G ⧸ H))
  (hY : IsOpen (Y : Set (G ⧸ H)))

/-- **Extension by zero from a `Q`-stable open subset `Y`** of `G ⧸ H`, as a map of
representations of `Q` from the compactly supported sections over `Y` to `c-Ind_H^G σ`. -/
def compactCoindSectionsExtendByZero :
    IntertwiningMap (σ.compactCoindSectionsRep Y)
      (σ.compactInduction.toRepresentation.comp Q.subtype) where
  toLinearMap := (σ.compactInductionIn Y).subtype ∘ₗ
    (σ.compactInductionInEquiv hY).symm.toLinearMap
  isIntertwining' q := LinearMap.ext fun s ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
      MonoidHom.comp_apply, Subgroup.subtype_apply, compactInduction_apply_apply]
    by_cases hx : x ∈ H.invCosetPreimage (Y : Set (G ⧸ H))
    · have hxq := (Subgroup.mul_mem_invCosetPreimage_right_iff Y (q := q)).2 hx
      rw [compactInductionInEquiv_symm_apply hY _ ⟨x, hx⟩, compactCoindSectionsRep_apply,
        compactInductionInEquiv_symm_apply hY s ⟨x * q, hxq⟩]
    · rw [((σ.compactInductionInEquiv hY).symm _).property x hx,
        ((σ.compactInductionInEquiv hY).symm s).property _
          (mt (Subgroup.mul_mem_invCosetPreimage_right_iff Y).1 hx)]

variable {σ Y}

@[simp]
theorem compactCoindSectionsExtendByZero_apply (s : σ.compactCoindSections (Y : Set (G ⧸ H)))
    (x : H.invCosetPreimage (Y : Set (G ⧸ H))) :
    (σ.compactCoindSectionsExtendByZero Y hY s).val.val x = s.val x :=
  compactInductionInEquiv_symm_apply hY s x

theorem compactCoindSectionsExtendByZero_apply_of_notMem
    (s : σ.compactCoindSections (Y : Set (G ⧸ H))) {x : G}
    (hx : x ∉ H.invCosetPreimage (Y : Set (G ⧸ H))) :
    (σ.compactCoindSectionsExtendByZero Y hY s).val.val x = 0 :=
  ((σ.compactInductionInEquiv hY).symm s).property x hx

/-- The sequence `0 → Γ_c(Y, σ) → c-Ind_H^G σ → Γ_c(Yᶜ, σ) → 0` is exact at `Γ_c(Y, σ)`. -/
theorem compactCoindSectionsExtendByZero_injective :
    Injective (σ.compactCoindSectionsExtendByZero Y hY) :=
  (Subtype.val_injective).comp (σ.compactInductionInEquiv hY).symm.injective

/-- The image of extension by zero from `Y` consists of the vectors supported in `Y`. -/
theorem mem_range_compactCoindSectionsExtendByZero_iff {f : σ.compactInduction.toSubmodule} :
    f ∈ range (σ.compactCoindSectionsExtendByZero Y hY) ↔
      f ∈ σ.compactInductionIn (Y : Set (G ⧸ H)) :=
  ⟨fun ⟨s, hs⟩ ↦ hs ▸ ((σ.compactInductionInEquiv hY).symm s).property, fun hf ↦
    ⟨σ.compactInductionInEquiv hY ⟨f, hf⟩,
      congrArg Subtype.val ((σ.compactInductionInEquiv hY).symm_apply_apply ⟨f, hf⟩)⟩⟩

/-- **The exact sequence of a stable open subset of the coset space**: for an open subset `Y` of
`G ⧸ H` stable under a subgroup `Q` of `G`, the kernel of restriction from `c-Ind_H^G σ` to the
closed complement of `Y` is the image of extension by zero from `Y`. -/
theorem exact_compactCoindSectionsExtendByZero_compactInductionRestrictCompl :
    Exact (σ.compactCoindSectionsExtendByZero Y hY) (σ.compactInductionRestrictCompl Y hY) := by
  refine fun f ↦ Iff.trans ⟨fun h x hx ↦ ?_, fun h ↦ Subtype.ext <| funext fun x ↦ ?_⟩
    (mem_range_compactCoindSectionsExtendByZero_iff hY).symm
  · exact congrFun (congrArg Subtype.val h) ⟨x,
      mem_invCosetPreimage.2 (SubMulAction.mem_compl.2 (mt mem_invCosetPreimage.2 hx))⟩
  · exact h x (mt mem_invCosetPreimage.1
      (SubMulAction.mem_compl.1 (mem_invCosetPreimage.1 x.property)))

/-- The sequence `0 → Γ_c(Y, σ) → c-Ind_H^G σ → Γ_c(Yᶜ, σ) → 0` is exact at `Γ_c(Yᶜ, σ)`: every
compactly supported section over the closed complement extends to a vector of compact induction. -/
theorem compactInductionRestrictCompl_surjective :
    Surjective (σ.compactInductionRestrictCompl Y hY) := fun s ↦ by
  obtain ⟨f, hf⟩ := compactInductionRestrict_surjective hY isOpen_univ
    ((SubMulAction.coe_compl Y).trans (compl_eq_univ_sdiff _)) s
  exact ⟨f.val, hf⟩

end ExactSequence

end Representation
