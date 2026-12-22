/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import Mathlib.Topology.LocalAtTarget
import TauCeti.RepresentationTheory.EquivariantExtension
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact

/-!
# Compact induction as compactly supported sections over the coset space

Let `H` be a subgroup of a topological group `G` and `σ` a representation of `H` on `V`. The
functions of the coinduced representation satisfy `f (h g) = σ(h) f(g)`, and the map `g ↦ g⁻¹ H`
identifies the left `H`-cosets with the points of `G ⧸ H`. For a subset `Z` of `G ⧸ H`, the
*sections over `Z`* are the locally constant functions with this covariance on the preimage of `Z`
in `G` (`Representation.coindSections`). They are the sections over `Z` of the equivariant sheaf on
`G ⧸ H` attached to `σ`; for smooth `σ`, its fibre at the base point is `V`
(`Representation.coindSectionsEvalOneEquiv`). The support of a section is a subset of `Z`, and the
sections with compact support form the space `Γ_c(Z, σ)` (`Representation.compactCoindSections`).

For a nonarchimedean group `G`, a covariant function on `G` with compact support modulo `H` is
smooth as soon as it is locally constant
(`Representation.mem_compactInduction_iff_isLocallyConstant`), so that
`Γ_c(G ⧸ H, σ)` is the compact induction `c-Ind_H^G σ`. More generally, let `G` be locally
profinite, let `σ` be smooth, and let `U` and `W` be open subsets of `G ⧸ H`. Restriction of
functions maps the vectors of `c-Ind_H^G σ` supported in `W` onto `Γ_c(W \ U, σ)`, with kernel the
vectors supported in `U`. Taking `U = ∅` identifies `Γ_c(W, σ)` with a subspace of
`c-Ind_H^G σ`, the inclusion being extension by zero. When an open subset `Y` is stable under a
subgroup `Q` of `G`, with closed complement `Z`, this gives the short exact sequence of
representations of `Q`

`0 → Γ_c(Y, σ) → c-Ind_H^G σ → Γ_c(Z, σ) → 0`.

## Main definitions

* `Representation.coindSections σ Z`, `Representation.compactCoindSections σ Z`: the sections over
  `Z`, and those with compact support.
* `Representation.compactInductionIn σ W`: the vectors of `c-Ind_H^G σ` supported in `W`.
* `Representation.compactInductionRestrict`: restriction of the vectors supported in `W` to
  compactly supported sections over `W \ U`, for `U` open.
* `Representation.compactCoindSectionsRep σ Z`: the action of `Q` by right translation on the
  compactly supported sections over a `Q`-stable subset `Z`.
* `Representation.compactCoindSectionsExtendByZero`,
  `Representation.compactInductionRestrictCompl`: the two maps of the exact sequence.

## Main results

* `Representation.mem_compactInduction_iff_isLocallyConstant`: compact induction consists of the
  locally constant covariant functions with compact support modulo `H`.
* `Representation.exists_mem_compactInduction_forall_eq_of_mem_compactCoindSections`: a compactly
  supported section over any subset extends to a vector of compact induction.
* `Representation.ker_compactInductionRestrict`,
  `Representation.compactInductionRestrict_surjective`: restriction to the stratum `W \ U`.
* `Representation.compactInductionStratumEquiv`: the vectors supported in `W` modulo those
  supported in `U` are the compactly supported sections over `W \ U`.
* `Representation.compactCoindSectionsExtendByZero_injective`,
  `Representation.exact_compactCoindSectionsExtendByZero_compactInductionRestrictCompl`,
  `Representation.compactInductionRestrictCompl_surjective`: the exact sequence.
* `Representation.compactCoindSectionsTopEquiv`: `Γ_c(G ⧸ H, σ)` is `c-Ind_H^G σ`.

## References

* J. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)` where `F` is a
  non-archimedean local field*, §5.10–5.14, pp. 463–465.
-/

public section

noncomputable section

open Function Set Topology

namespace Representation

section Sections

variable {A G V : Type*} [Semiring A] [Group G] [AddCommMonoid V] [Module A V]
  {H : Subgroup G}

/-- The preimage of a subset `Z` of `G ⧸ H` under the map `g ↦ g⁻¹ H`, whose fibres are the cosets
`H g`. -/
abbrev _root_.Subgroup.invCosetPreimage (H : Subgroup G) (Z : Set (G ⧸ H)) : Set G :=
  (fun g : G ↦ ((g⁻¹ : G) : G ⧸ H)) ⁻¹' Z

/-- The support in `Z` of a function on the preimage of `Z ⊆ G ⧸ H`: the image of its support. -/
def sectionSupport {Z : Set (G ⧸ H)} (s : H.invCosetPreimage Z → V) : Set Z :=
  Z.restrictPreimage (fun g : G ↦ ((g⁻¹ : G) : G ⧸ H)) '' support s

theorem sectionSupport_def {Z : Set (G ⧸ H)} (s : H.invCosetPreimage Z → V) :
    sectionSupport s = Z.restrictPreimage (fun g : G ↦ ((g⁻¹ : G) : G ⧸ H)) '' support s :=
  (rfl)

@[simp]
theorem sectionSupport_zero {Z : Set (G ⧸ H)} :
    sectionSupport (0 : H.invCosetPreimage Z → V) = ∅ := by
  simp [sectionSupport_def]

variable [TopologicalSpace G]

/-- The *sections over `Z ⊆ G ⧸ H`* of the equivariant sheaf attached to a representation `σ` of
`H`: the locally constant functions `s` on the preimage of `Z` under `g ↦ g⁻¹ H` that satisfy
`s (h g) = σ(h) s(g)`. -/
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

theorem mem_coindSections_iff : s ∈ σ.coindSections Z ↔ IsLocallyConstant s ∧
    ∀ (h : H) (x y : H.invCosetPreimage Z), (y : G) = h * x → s y = σ h (s x) :=
  .rfl

/-- The support of a section contains the coset of `g⁻¹` exactly when the section is nonzero at
`g`. -/
theorem restrictPreimage_mem_sectionSupport_iff (hs : s ∈ σ.coindSections Z)
    {x : H.invCosetPreimage Z} :
    Z.restrictPreimage (fun g : G ↦ ((g⁻¹ : G) : G ⧸ H)) x ∈ sectionSupport s ↔ s x ≠ 0 := by
  refine ⟨?_, fun hx ↦ mem_image_of_mem _ hx⟩
  rintro ⟨y, hy, hyx⟩ hx
  have h : (y : G) * (x : G)⁻¹ ∈ H := by
    simpa using QuotientGroup.eq.1 (congrArg Subtype.val hyx)
  exact hy (by rw [hs.2 ⟨_, h⟩ x y (by simp), hx, map_zero])

variable [IsTopologicalGroup G]

private theorem isOpenQuotientMap_restrictPreimage (Z : Set (G ⧸ H)) :
    IsOpenQuotientMap (Z.restrictPreimage fun g : G ↦ ((g⁻¹ : G) : G ⧸ H)) :=
  have h : IsOpenQuotientMap fun g : G ↦ ((g⁻¹ : G) : G ⧸ H) :=
    QuotientGroup.isOpenQuotientMap_mk.comp (Homeomorph.inv G).isOpenQuotientMap
  h.restrictPreimage Z

/-- The support of a section over `Z` is a closed subset of `Z`. -/
theorem isClosed_sectionSupport (hs : s ∈ σ.coindSections Z) : IsClosed (sectionSupport s) := by
  rw [← (isOpenQuotientMap_restrictPreimage Z).isQuotientMap.isCoinducing.isClosed_preimage]
  have h : Z.restrictPreimage (fun g : G ↦ ((g⁻¹ : G) : G ⧸ H)) ⁻¹' sectionSupport s =
      support s := ext fun x ↦ restrictPreimage_mem_sectionSupport_iff hs
  rw [h]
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

theorem mem_compactCoindSections_iff :
    s ∈ σ.compactCoindSections Z ↔ s ∈ σ.coindSections Z ∧ IsCompact (sectionSupport s) :=
  .rfl

theorem compactCoindSections_le_coindSections (σ : Representation A H V) (Z : Set (G ⧸ H)) :
    σ.compactCoindSections Z ≤ σ.coindSections Z :=
  fun _ hs ↦ hs.1

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem coe_mem_of_invCosetPreimage_one
    (x : H.invCosetPreimage {((1 : G) : G ⧸ H)}) : (x : G) ∈ H := by
  simpa using QuotientGroup.eq.1 (mem_singleton_iff.1 x.property)

/-- **The fibre at the base point is the inducing module.** For a smooth representation `σ` of `H`,
evaluation at `1` identifies the sections over the point `H` of `G ⧸ H` with `V`. For `H = G`, the
coset space is this point. -/
def coindSectionsEvalOneEquiv (σ : Representation A H V) [IsSmooth σ] :
    σ.coindSections {((1 : G) : G ⧸ H)} ≃ₗ[A] V where
  toFun s := s.val ⟨1, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x ↦ σ ⟨x, coe_mem_of_invCosetPreimage_one x⟩ v,
    (σ.isLocallyConstant_orbit v).comp_continuous (continuous_subtypeVal.subtype_mk _),
    fun h x y hxy ↦ by
      rw [← mul_apply_eq_comp, ← map_mul]
      exact congrArg (σ · v) (Subtype.ext hxy)⟩
  left_inv s := Subtype.ext <| funext fun x ↦
    (s.property.2 ⟨x, coe_mem_of_invCosetPreimage_one x⟩ ⟨1, by simp⟩ x
      (by simp)).symm
  right_inv v := by
    have h : (⟨1, one_mem H⟩ : H) = 1 := rfl
    simp [h]

@[simp]
theorem coindSectionsEvalOneEquiv_apply (σ : Representation A H V) [IsSmooth σ]
    (s : σ.coindSections {((1 : G) : G ⧸ H)}) :
    σ.coindSectionsEvalOneEquiv s = s.val ⟨1, by simp⟩ :=
  (rfl)

end Sections

section Nonarchimedean

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [AddCommMonoid V] [Module A V] {H : Subgroup G} {σ : Representation A H V}

/-- The image of the translate `g K` of an open subgroup is a neighbourhood of the coset of
`g⁻¹`. -/
private theorem image_smul_mem_nhds (K : OpenSubgroup G) (g : G) :
    (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) ∈ 𝓝 ((g⁻¹ : G) : G ⧸ H) :=
  ((QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv G).isOpenMap) _
    (isOpenMap_mul_left g _ K.isOpen)).mem_nhds ⟨g, ⟨1, one_mem K, mul_one g⟩, rfl⟩

/-- A locally constant covariant function with compact support modulo `H` is smooth. -/
private theorem mem_smoothVectors_of_isLocallyConstant {f : σ.coindV H.subtype}
    (hf : IsLocallyConstant f.val) (hc : IsCompact (coindSupport f)) :
    f ∈ (σ.coind H.subtype).smoothVectors := by
  -- Near each point of the support, hence near the whole support, `f` is invariant under right
  -- translation by one open subgroup.
  obtain ⟨K, hK⟩ : ∃ K : OpenSubgroup G, ∀ x : G, ((x⁻¹ : G) : G ⧸ H) ∈ coindSupport f →
      ∀ k ∈ K, f.val (x * k) = f.val x := by
    refine hc.induction_on (p := fun S ↦ ∃ K : OpenSubgroup G, ∀ x : G,
      ((x⁻¹ : G) : G ⧸ H) ∈ S → ∀ k ∈ K, f.val (x * k) = f.val x) ⟨⊤, by simp⟩
      (fun S T hST ⟨K, hK⟩ ↦ ⟨K, fun x hx ↦ hK x (hST hx)⟩)
      (fun S T ⟨K, hK⟩ ⟨L, hL⟩ ↦ ⟨K ⊓ L, fun x hx k hk ↦ hx.elim (hK x · k hk.1) (hL x · k hk.2)⟩)
      fun q _ ↦ ?_
    obtain ⟨x, rfl⟩ : ∃ x : G, ((x⁻¹ : G) : G ⧸ H) = q := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨y⁻¹, by rw [inv_inv]⟩
    obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean ((x * ·) ⁻¹' {y | f.val y = f.val x})
      (((hf.isOpen_fiber _).preimage (continuous_const_mul x)).mem_nhds (by simp))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (image_smul_mem_nhds K x), K, ?_⟩
    rintro y ⟨_, ⟨k', hk', rfl⟩, hy⟩ k hk
    -- `y` lies in `H x k'` with `k' ∈ K`.
    have hh : y * (x * k')⁻¹ ∈ H := by simpa using QuotientGroup.eq.1 hy.symm
    have hy' (z : G) : f.val (y * z) = σ ⟨_, hh⟩ (f.val (x * (k' * z))) := by
      rw [← f.property ⟨_, hh⟩]
      simp [mul_assoc]
    have h₁ : f.val (x * (k' * k)) = f.val x := hK (mul_mem hk' hk)
    have h₂ : f.val (x * (k' * 1)) = f.val x := hK (mul_mem hk' (one_mem K))
    rw [hy', h₁, ← h₂, ← hy', mul_one]
  refine mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun k hk ↦ mem_stabilizer.2 ?_⟩
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [coe_coind_apply]
  by_cases hx : ((x⁻¹ : G) : G ⧸ H) ∈ coindSupport f
  · exact hK x hx k hk
  by_cases hxk : (((x * k)⁻¹ : G) : G ⧸ H) ∈ coindSupport f
  · simpa using (hK (x * k) hxk k⁻¹ (inv_mem hk)).symm
  · rw [coindSupport_mk_inv_mem_iff, not_not] at hx hxk
    rw [hx, hxk]

/-- **Compact induction consists of the locally constant covariant functions with compact support
modulo `H`**: such a function is automatically fixed by an open subgroup of the nonarchimedean
group `G`. -/
theorem mem_compactInduction_iff_isLocallyConstant {f : σ.coindV H.subtype} :
    f ∈ σ.compactInduction ↔ IsLocallyConstant f.val ∧ IsCompact (coindSupport f) := by
  rw [mem_compactInduction_iff]
  refine and_congr_left fun hc ↦
    ⟨fun hf ↦ ?_, fun hf ↦ mem_smoothVectors_of_isLocallyConstant hf hc⟩
  simpa [comp_def] using
    (isLocallyConstant_coindV_inv_of_mem_smoothVectors hf).comp_continuous continuous_inv

/-- Cutting off a vector of compact induction along a clopen subset of the coset space. -/
private theorem exists_mem_compactInduction_indicator {f : σ.coindV H.subtype}
    (hf : f ∈ σ.compactInduction) {U : Set (G ⧸ H)} (hU : IsClopen U) :
    ∃ f' ∈ σ.compactInduction, ∀ x : G,
      f'.val x = (H.invCosetPreimage U).indicator f.val x := by
  have hU' : IsClopen (H.invCosetPreimage U) :=
    hU.preimage (QuotientGroup.continuous_mk.comp continuous_inv)
  have hcov (h : H) (x : G) : (h * x : G) ∈ H.invCosetPreimage U ↔ x ∈ H.invCosetPreimage U := by
    have : (((h * x : G)⁻¹ : G) : G ⧸ H) = ((x⁻¹ : G) : G ⧸ H) := by simp
    simp only [mem_preimage, this]
  let F : σ.coindV H.subtype := ⟨(H.invCosetPreimage U).indicator f.val, mem_coindV.2 fun h x ↦ by
    by_cases hx : x ∈ H.invCosetPreimage U
    · rw [Subgroup.subtype_apply, indicator_of_mem ((hcov h x).2 hx), indicator_of_mem hx]
      exact f.property h x
    · rw [Subgroup.subtype_apply, indicator_of_notMem (mt (hcov h x).1 hx),
        indicator_of_notMem hx, map_zero]⟩
  obtain ⟨hfl, hfc⟩ := mem_compactInduction_iff_isLocallyConstant.1 hf
  have hF : IsLocallyConstant F.val :=
    ((⟨f.val, hfl⟩ : LocallyConstant G V).indicator hU').isLocallyConstant
  refine ⟨F, mem_compactInduction_iff_isLocallyConstant.2 ⟨hF, ?_⟩, fun _ ↦ rfl⟩
  -- The support of the new function is the intersection of `U` with the support of `f`.
  have hsupp : coindSupport F = coindSupport f ∩ U := by
    ext q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := inv_surjective y
    rw [mem_inter_iff, coindSupport_mk_inv_mem_iff, coindSupport_mk_inv_mem_iff, and_comm]
    exact indicator_apply_ne_zero
  exact hsupp ▸ hfc.inter_right hU.isClosed

variable [WeaklyLocallyCompactSpace G]

/-- A vector of a smooth representation `σ` extends to a vector of compact induction supported near
a given coset: for `g ∈ G`, a neighbourhood `N` of `g` and an open neighbourhood `W` of the coset
of `g⁻¹`, some `f ∈ c-Ind_H^G σ` is equal to `v` on `g K`, for an open subgroup `K` with
`g K ⊆ N`, and is supported in the clopen image of `g K`, which lies in `W`. -/
private theorem exists_mem_compactInduction_forall_mul_eq [IsSmooth σ] (g : G) (v : V)
    {N : Set G} (hN : N ∈ 𝓝 g) {W : Set (G ⧸ H)} (hW : IsOpen W)
    (hg : ((g⁻¹ : G) : G ⧸ H) ∈ W) :
    ∃ (K : OpenSubgroup G) (U : Set (G ⧸ H)), (∀ k ∈ K, g * k ∈ N) ∧
      U = (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) ∧ IsClopen U ∧ U ⊆ W ∧
      ∃ f ∈ σ.compactInduction, coindSupport f ⊆ U ∧ ∀ k ∈ K, f.val (g * k) = v := by
  have hπ : Continuous fun x : G ↦ ((x⁻¹ : G) : G ⧸ H) :=
    QuotientGroup.continuous_mk.comp continuous_inv
  obtain ⟨O, hO, hOv⟩ := isOpen_induced_iff.1 (IsSmooth.isOpen_stabilizer (ρ := σ) v)
  have hO1 : (1 : G) ∈ O := by
    have h : (1 : H) ∈ (Subtype.val ⁻¹' O : Set H) := hOv ▸ (σ.stabilizer v).one_mem
    exact h
  -- `K` is a compact open subgroup with `g K ⊆ N`, with the image of `g K` in `W`, and with
  -- `H ∩ g K g⁻¹` in the stabilizer of `v`.
  obtain ⟨K, hKc, hK⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup
    (G := G)).mem_iff.1 (Filter.inter_mem (Filter.inter_mem
      ((continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hN))
      (((hW.preimage hπ).preimage (continuous_const_mul g)).mem_nhds (by simpa using hg)))
      ((hO.preimage ((continuous_mul_const g⁻¹).comp (continuous_const_mul g))).mem_nhds
        (by simpa using hO1)))
  refine ⟨K, _, fun k hk ↦ (hK hk).1.1, rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- The preimage in `G` of the image of `g K` is `H g K`, whose complement is open.
    rw [← (QuotientGroup.isOpenQuotientMap_mk.comp
      (Homeomorph.inv G).isOpenQuotientMap).isQuotientMap.isCoinducing.isClosed_preimage,
      ← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset ((isOpenMap_mul_left x _ K.isOpen).mem_nhds
      ⟨1, one_mem K, mul_one x⟩) ?_
    rintro _ ⟨k, hk, rfl⟩ ⟨_, ⟨k', hk', rfl⟩, h⟩
    refine hx ⟨_, ⟨k' * k⁻¹, mul_mem hk' (inv_mem hk), rfl⟩, ?_⟩
    simpa [QuotientGroup.eq, mul_assoc] using h
  · exact (QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv G).isOpenMap) _
      (isOpenMap_mul_left g _ K.isOpen)
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact (hK hk).1.2
  · -- The function supported on `H g K` with value `σ(h) v` at `h g k`.
    have hcompat : σ.CosetCompatible H.subtype (fun _ : Unit ↦ g) K fun _ ↦ v :=
      (σ.cosetCompatible_iff _ _ _ _).2 fun h _ _ hh ↦ by
        have h' : h ∈ (Subtype.val ⁻¹' O : Set H) := by simpa [mul_assoc] using (hK hh).2
        rw [hOv] at h'
        exact mem_stabilizer.1 h'
    let f : σ.coindV H.subtype :=
      ⟨σ.cosetExtension H.subtype (fun _ : Unit ↦ g) K fun _ ↦ v,
        mem_coindV.2 (σ.cosetExtension_mul_left _ _ _ _ hcompat)⟩
    have hfs : f ∈ (σ.coind H.subtype).smoothVectors :=
      mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, fun k hk ↦ mem_stabilizer.2 <|
        Subtype.ext <| funext fun x ↦ σ.cosetExtension_mul_right _ _ _ _ x hk⟩
    have hfU : coindSupport f ⊆
        (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) := by
      rw [coindSupport_def]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h, -, hh⟩ := not_not.1 (mt (σ.cosetExtension_eq_zero_of_not_exists _ _ _ _) hx)
      refine ⟨_, ⟨_, QuotientGroup.eq.1 hh, rfl⟩, ?_⟩
      simp [mul_assoc]
    refine ⟨f, mem_compactInduction_iff.2 ⟨hfs, ?_⟩, hfU, fun k hk ↦ ?_⟩
    · exact ((hKc.image (continuous_const_mul g)).image hπ).of_isClosed_subset
        (isClosed_coindSupport_of_mem_smoothVectors hfs) hfU
    · exact (σ.cosetExtension_mul_right _ _ _ _ g hk).trans
        (σ.cosetExtension_apply_map _ _ _ _ hcompat ())

/-- **Extension of compactly supported sections.** Let `G` be locally profinite and `σ` smooth. A
compactly supported section over a subset `Z` of `G ⧸ H` is the restriction of a vector of
compact induction, whose support may be taken inside a given open subset `W` containing `Z`. -/
theorem exists_mem_compactInduction_forall_eq_of_mem_compactCoindSections [IsSmooth σ]
    {Z W : Set (G ⧸ H)} (hW : IsOpen W) (hZW : Z ⊆ W) {s : H.invCosetPreimage Z → V}
    (hs : s ∈ σ.compactCoindSections Z) :
    ∃ f ∈ σ.compactInduction, coindSupport f ⊆ W ∧
      ∀ x : H.invCosetPreimage Z, f.val x = s x := by
  obtain ⟨⟨hsl, hsσ⟩, hsc⟩ := hs
  -- Glue the extensions near the points of the support, which is compact.
  obtain ⟨U, -, hsU, hUW, f, hf, hfU, hfs⟩ : ∃ U : Set (G ⧸ H), IsClopen U ∧
      Subtype.val '' sectionSupport s ⊆ U ∧ U ⊆ W ∧ ∃ f ∈ σ.compactInduction,
        coindSupport f ⊆ U ∧
          ∀ x : H.invCosetPreimage Z, (x : G) ∈ H.invCosetPreimage U → f.val x = s x := by
    refine (hsc.image continuous_subtypeVal).induction_on
      (p := fun S ↦ ∃ U : Set (G ⧸ H), IsClopen U ∧ S ⊆ U ∧ U ⊆ W ∧ ∃ f ∈ σ.compactInduction,
        coindSupport f ⊆ U ∧
          ∀ x : H.invCosetPreimage Z, (x : G) ∈ H.invCosetPreimage U → f.val x = s x)
      ⟨∅, isClopen_empty, subset_rfl, empty_subset _, 0, zero_mem σ.compactInduction.toSubmodule,
        by simp, fun x hx ↦ hx.elim⟩
      (fun S T hST ⟨U, hU, hTU, h⟩ ↦ ⟨U, hU, hST.trans hTU, h⟩) ?_ ?_
    · rintro S T ⟨U₁, hU₁, hSU₁, hU₁W, f₁, hf₁, hfU₁, hfs₁⟩
        ⟨U₂, hU₂, hTU₂, hU₂W, f₂, hf₂, hfU₂, hfs₂⟩
      -- Add to `f₁` the part of `f₂` supported off `U₁`.
      obtain ⟨f₃, hf₃, hf₃'⟩ := exists_mem_compactInduction_indicator hf₂ hU₁.compl
      refine ⟨U₁ ∪ U₂, hU₁.union hU₂, union_subset_union hSU₁ hTU₂, union_subset hU₁W hU₂W,
        f₁ + f₃, σ.compactInduction.toSubmodule.add_mem hf₁ hf₃, ?_, fun x hx ↦ ?_⟩
      · rw [coindSupport_def]
        rintro _ ⟨x, hx, rfl⟩
        by_contra hxU
        rw [mem_union, not_or] at hxU
        have h₁ : f₁.val x = 0 := not_not.1 (mt coindSupport_mk_inv_mem_iff.2 (mt (@hfU₁ _) hxU.1))
        have h₂ : f₂.val x = 0 := not_not.1 (mt coindSupport_mk_inv_mem_iff.2 (mt (@hfU₂ _) hxU.2))
        refine hx ?_
        rw [Submodule.coe_add, Pi.add_apply, h₁, hf₃', zero_add]
        exact indicator_apply_eq_zero.2 fun _ ↦ h₂
      · rw [Submodule.coe_add, Pi.add_apply, hf₃']
        by_cases hx₁ : (x : G) ∈ H.invCosetPreimage U₁
        · rw [indicator_of_notMem (not_not.2 hx₁), add_zero, hfs₁ x hx₁]
        · rw [indicator_of_mem hx₁, hfs₂ x (hx.resolve_left hx₁)]
          have h₁ : f₁.val x = 0 :=
            not_not.1 (mt coindSupport_mk_inv_mem_iff.2 (mt (@hfU₁ _) hx₁))
          rw [h₁, zero_add]
    · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      obtain ⟨N, hN, hNs⟩ := isOpen_induced_iff.1 (hsl.isOpen_fiber (s x))
      have hNs' (y : H.invCosetPreimage Z) : (y : G) ∈ N ↔ s y = s x := by
        rw [← mem_preimage, hNs]
        rfl
      obtain ⟨K, U, hKN, rfl, hU, hUW, f, hf, hfU, hfK⟩ :=
        exists_mem_compactInduction_forall_mul_eq (σ := σ) (x : G) (s x)
          (hN.mem_nhds ((hNs' x).2 rfl)) hW (hZW x.property)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (image_smul_mem_nhds K (x : G)), _, hU, subset_rfl, hUW,
        f, hf, hfU, ?_⟩
      -- A point `y` over the image of `x K` is `h x k`, where both functions are `σ(h) s(x)`.
      rintro y ⟨_, ⟨k, hk, rfl⟩, hy⟩
      have hh : (y : G) * ((x : G) * k)⁻¹ ∈ H := by simpa using QuotientGroup.eq.1 hy.symm
      have hyh : (y : G) = (⟨_, hh⟩ : H) * ((x : G) * k) := (inv_mul_cancel_right _ _).symm
      have hxk : (x : G) * k ∈ H.invCosetPreimage Z := by
        exact (congrArg (· ∈ Z) hy).mpr y.property
      rw [hsσ ⟨_, hh⟩ ⟨_, hxk⟩ y hyh, (hNs' ⟨_, hxk⟩).1 (hKN k hk)]
      exact (congrArg f.val hyh).trans
        ((f.property ⟨_, hh⟩ _).trans (congrArg _ (hfK k hk)))
  refine ⟨f, hf, hfU.trans hUW, fun x ↦ ?_⟩
  by_cases hx : (x : G) ∈ H.invCosetPreimage U
  · exact hfs x hx
  · rw [not_not.1 (mt coindSupport_mk_inv_mem_iff.2 (mt (@hfU _) hx))]
    by_contra h
    exact hx (hsU ⟨_, (restrictPreimage_mem_sectionSupport_iff ⟨hsl, hsσ⟩).2 (Ne.symm h), rfl⟩)

end Nonarchimedean

section Restrict

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [AddCommMonoid V]
  [Module A V] {H : Subgroup G} {W U Z : Set (G ⧸ H)}

section Defs

variable [SeparatelyContinuousMul G] (σ : Representation A H V)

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

theorem mem_compactInductionIn_iff_coindSupport_subset {f : σ.compactInduction.toSubmodule} :
    f ∈ σ.compactInductionIn W ↔ coindSupport f.val ⊆ W := by
  rw [mem_compactInductionIn_iff, coindSupport_def, image_subset_iff]
  exact forall_congr' fun x ↦ not_imp_comm

variable (σ)

theorem compactInductionIn_mono (h : U ⊆ W) : σ.compactInductionIn U ≤ σ.compactInductionIn W :=
  fun _ hf x hx ↦ hf x fun hx' ↦ hx (h hx')

@[simp]
theorem compactInductionIn_univ : σ.compactInductionIn (univ : Set (G ⧸ H)) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx ↦ (hx (mem_univ _)).elim

@[simp]
theorem compactInductionIn_empty : σ.compactInductionIn (∅ : Set (G ⧸ H)) = ⊥ :=
  eq_bot_iff.2 fun _ hf ↦ Subtype.ext (Subtype.ext (funext fun x ↦ hf x (notMem_empty _)))

end Defs

variable [IsTopologicalGroup G] {σ : Representation A H V}

/-- The restriction of a vector of compact induction supported in `W` to the preimage of
`Z = W \ U`, for `U` open, is a compactly supported section over `Z`. -/
private theorem restrict_mem_compactCoindSections (hU : IsOpen U) (hZ : Z = W \ U)
    {f : σ.compactInduction.toSubmodule} (hf : f ∈ σ.compactInductionIn W) :
    (fun x : H.invCosetPreimage Z ↦ f.val.val x) ∈ σ.compactCoindSections Z := by
  obtain ⟨hfs, hfc⟩ := mem_compactInduction_iff.1 f.property
  have hloc : IsLocallyConstant f.val.val := by
    simpa [comp_def] using
      (isLocallyConstant_coindV_inv_of_mem_smoothVectors hfs).comp_continuous continuous_inv
  refine ⟨⟨hloc.comp_continuous continuous_subtypeVal, fun h x y hxy ↦ ?_⟩, ?_⟩
  · exact (congrArg f.val.val hxy).trans (f.val.property h x)
  · -- The support is the intersection of the compact support of `f` with the closed set `Uᶜ`.
    have h : Subtype.val '' sectionSupport (fun x : H.invCosetPreimage Z ↦ f.val.val x) =
        coindSupport f.val ∩ Uᶜ := by
      subst hZ
      rw [sectionSupport_def, coindSupport_def, image_image]
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, x.property.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, hxU⟩
        exact ⟨⟨x, not_not.1 (mt (hf x) hx), hxU⟩, hx, rfl⟩
    rw [Subtype.isCompact_iff, h]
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
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Subtype.ext (funext fun x ↦ h x x.property.2)⟩
  by_cases hxW : x ∈ H.invCosetPreimage W
  · exact congrFun (congrArg Subtype.val h) ⟨x, hxW, hx⟩
  · exact f.property x hxW

end Restrict

section RestrictSurjective

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommMonoid V] [Module A V] {H : Subgroup G}
  {W U Z : Set (G ⧸ H)} {σ : Representation A H V} [IsSmooth σ]

/-- **Restriction to a stratum is surjective**, for `G` locally profinite, `σ` smooth and `U`, `W`
open. -/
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

section Stratum

variable {A G V : Type*} [Ring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module A V] {H : Subgroup G}
  {W U Z : Set (G ⧸ H)}

/-- The vectors of compact induction supported in `W` form an additive group. -/
instance compactInductionIn.instAddCommGroup (σ : Representation A H V) :
    AddCommGroup (σ.compactInductionIn W) :=
  Submodule.addCommGroup (M := σ.compactInduction.toSubmodule) _

/-- **The successive quotients of the support filtration of compact induction**: for `U` and `W`
open, the vectors supported in `W` modulo those supported in `U` are the compactly supported
sections over `W \ U`. -/
def compactInductionStratumEquiv (σ : Representation A H V) [IsSmooth σ] (hU : IsOpen U)
    (hW : IsOpen W) (hZ : Z = W \ U) :
    (σ.compactInductionIn W ⧸ (σ.compactInductionIn U).comap (σ.compactInductionIn W).subtype)
      ≃ₗ[A] σ.compactCoindSections Z :=
  (Submodule.quotEquivOfEq _ _ (ker_compactInductionRestrict hU hZ).symm).trans
    ((σ.compactInductionRestrict hU hZ).quotKerEquivOfSurjective
      (compactInductionRestrict_surjective hU hW hZ))

@[simp]
theorem compactInductionStratumEquiv_mk (σ : Representation A H V) [IsSmooth σ] (hU : IsOpen U)
    (hW : IsOpen W) (hZ : Z = W \ U) (f : σ.compactInductionIn W) :
    σ.compactInductionStratumEquiv hU hW hZ (Submodule.Quotient.mk f) =
      σ.compactInductionRestrict hU hZ f :=
  (rfl)

end Stratum

section Rep

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] {H Q : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The preimage of a `Q`-stable subset of `G ⧸ H` is stable under right translation by `Q`. -/
theorem _root_.Subgroup.mul_mem_invCosetPreimage_iff (Z : SubMulAction Q (G ⧸ H)) {x : G} {q : Q} :
    x * q ∈ H.invCosetPreimage (Z : Set (G ⧸ H)) ↔ x ∈ H.invCosetPreimage (Z : Set (G ⧸ H)) := by
  have h : (((x * q)⁻¹ : G) : G ⧸ H) = q⁻¹ • ((x⁻¹ : G) : G ⧸ H) := by
    rw [mul_inv_rev, Subgroup.smul_def, Subgroup.coe_inv, MulAction.Quotient.smul_coe, smul_eq_mul]
  rw [mem_preimage, mem_preimage, h]
  exact Z.smul_mem_iff' q⁻¹

/-- Right translation by `q ∈ Q` preserves the compactly supported sections over a `Q`-stable
subset. -/
private theorem translate_mem_compactCoindSections {σ : Representation A H V}
    (Z : SubMulAction Q (G ⧸ H)) (q : Q) {s : H.invCosetPreimage (Z : Set (G ⧸ H)) → V}
    (hs : s ∈ σ.compactCoindSections (Z : Set (G ⧸ H))) :
    (fun x : H.invCosetPreimage (Z : Set (G ⧸ H)) ↦
      s ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_iff Z).2 x.property⟩) ∈
      σ.compactCoindSections (Z : Set (G ⧸ H)) := by
  refine ⟨⟨hs.1.1.comp_continuous (by fun_prop), fun h x y hxy ↦
    hs.1.2 h _ _ ((congrArg (· * (q : G)) hxy).trans (mul_assoc _ _ _))⟩, ?_⟩
  -- The support is the translate of the support of `s` by `q`.
  have h : Subtype.val '' sectionSupport
      (fun x : H.invCosetPreimage (Z : Set (G ⧸ H)) ↦
        s ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_iff Z).2 x.property⟩) =
        ((q : G) • ·) '' (Subtype.val '' sectionSupport s) := by
    simp only [sectionSupport_def, image_image]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : ((y : G) * (q⁻¹ : Q)) * q = y := by simp
      refine ⟨⟨y * (q⁻¹ : Q), (Subgroup.mul_mem_invCosetPreimage_iff Z).2 y.property⟩, ?_, by simp⟩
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

theorem compactCoindSectionsRep_apply (σ : Representation A H V) (Z : SubMulAction Q (G ⧸ H))
    (q : Q) (s : σ.compactCoindSections (Z : Set (G ⧸ H)))
    (x : H.invCosetPreimage (Z : Set (G ⧸ H))) :
    (σ.compactCoindSectionsRep Z q s).val x =
      s.val ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_iff Z).2 x.property⟩ :=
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
  isIntertwining' q := LinearMap.ext fun f ↦ Subtype.ext <| funext fun x ↦
    compactInduction_apply_apply f (q : G) (x : G)

theorem compactInductionRestrictCompl_apply (σ : Representation A H V)
    (Y : SubMulAction Q (G ⧸ H)) (hY : IsOpen (Y : Set (G ⧸ H)))
    (f : σ.compactInduction.toSubmodule) (x : H.invCosetPreimage (↑Yᶜ : Set (G ⧸ H))) :
    (σ.compactInductionRestrictCompl Y hY f).val x = f.val.val x :=
  (rfl)

end Rep

section ExactSequence

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommMonoid V] [Module A V] {H Q : Subgroup G}
  (σ : Representation A H V) [IsSmooth σ] (Y : SubMulAction Q (G ⧸ H))
  (hY : IsOpen (Y : Set (G ⧸ H)))

/-- **Extension by zero from a `Q`-stable open subset `Y`** of `G ⧸ H`, as a map of
representations of `Q` from the compactly supported sections over `Y` to `c-Ind_H^G σ`. -/
def compactCoindSectionsExtendByZero :
    IntertwiningMap (σ.compactCoindSectionsRep Y)
      (σ.compactInduction.toRepresentation.comp Q.subtype) where
  toLinearMap := (σ.compactInductionIn Y).subtype ∘ₗ
    (σ.compactInductionInEquiv hY).symm.toLinearMap
  isIntertwining' q := LinearMap.ext fun s ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    refine Eq.trans ?_ (compactInduction_apply_apply _ (q : G) x).symm
    by_cases hx : x ∈ H.invCosetPreimage (Y : Set (G ⧸ H))
    · exact (compactInductionInEquiv_symm_apply hY _ ⟨x, hx⟩).trans
        (compactInductionInEquiv_symm_apply hY s
          ⟨x * q, (Subgroup.mul_mem_invCosetPreimage_iff Y).2 hx⟩).symm
    · exact (((σ.compactInductionInEquiv hY).symm _).property x hx).trans
        (((σ.compactInductionInEquiv hY).symm s).property _
          (mt (Subgroup.mul_mem_invCosetPreimage_iff Y).1 hx)).symm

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
  · exact congrFun (congrArg Subtype.val h) ⟨x, SubMulAction.mem_compl.2 hx⟩
  · exact h x (SubMulAction.mem_compl.1 x.property)

/-- The sequence `0 → Γ_c(Y, σ) → c-Ind_H^G σ → Γ_c(Yᶜ, σ) → 0` is exact at `Γ_c(Yᶜ, σ)`: every
compactly supported section over the closed complement extends to a vector of compact induction. -/
theorem compactInductionRestrictCompl_surjective :
    Surjective (σ.compactInductionRestrictCompl Y hY) := fun s ↦ by
  obtain ⟨f, hf⟩ := compactInductionRestrict_surjective hY isOpen_univ
    ((SubMulAction.coe_compl Y).trans (compl_eq_univ_sdiff _)) s
  exact ⟨f.val, hf⟩

/-- The compactly supported sections over a stable open subset form a smooth representation. -/
theorem isSmooth_compactCoindSectionsRep_of_isOpen (hY : IsOpen (Y : Set (G ⧸ H))) :
    IsSmooth (σ.compactCoindSectionsRep Y) :=
  .of_injective _ (compactCoindSectionsExtendByZero_injective hY)

/-- The compactly supported sections over the closed complement of a stable open subset form a
smooth representation. -/
theorem isSmooth_compactCoindSectionsRep_compl (hY : IsOpen (Y : Set (G ⧸ H))) :
    IsSmooth (σ.compactCoindSectionsRep Yᶜ) :=
  .of_surjective _ (compactInductionRestrictCompl_surjective hY)

omit [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] in
private theorem isOpen_coe_top : IsOpen ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H)) := by
  have h : ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H)) = univ := rfl
  exact h ▸ isOpen_univ

variable (σ Q) in
/-- **Compact induction is the space of compactly supported sections over `G ⧸ H`**, as a
representation of any subgroup `Q` of `G`. -/
def compactCoindSectionsTopEquiv :
    (σ.compactCoindSectionsRep (⊤ : SubMulAction Q (G ⧸ H))).Equiv
      (σ.compactInduction.toRepresentation.comp Q.subtype) :=
  let f := σ.compactCoindSectionsExtendByZero (⊤ : SubMulAction Q (G ⧸ H)) isOpen_coe_top
  Representation.Equiv.mk (.ofBijective f.toLinearMap
    ⟨compactCoindSectionsExtendByZero_injective _, fun _ ↦
      (mem_range_compactCoindSectionsExtendByZero_iff _).2 fun _ hx ↦ (hx (mem_univ _)).elim⟩)
    f.isIntertwining'

@[simp]
theorem compactCoindSectionsTopEquiv_apply
    (s : σ.compactCoindSections ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H)))
    (x : H.invCosetPreimage ((⊤ : SubMulAction Q (G ⧸ H)) : Set (G ⧸ H))) :
    (compactCoindSectionsTopEquiv Q σ s).val.val x = s.val x :=
  compactCoindSectionsExtendByZero_apply isOpen_coe_top s x

end ExactSequence

end Representation
