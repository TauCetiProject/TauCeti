/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.InvPreimage
public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.Topology.Algebra.Group.Quotient.RightRel
public import TauCeti.Topology.LocallyConstant.CompactSupport
import TauCeti.RepresentationTheory.Coinduced.Spherical

/-!
# Compact induction of smooth representations

`Representation.compactInduction` is the subrepresentation of Mathlib's `Representation.coind`
consisting of smooth vectors with compact support modulo the inducing subgroup. We use the
coset space `G ⧸ H` via `g ↦ g⁻¹H`. Functions satisfy left covariance and `G` acts by translation.
A covariant function is a smooth vector exactly when it is right invariant under an open subgroup
(`Representation.mem_smoothVectors_coind_iff`).
For a topological group `G`, a covariant function with compact support modulo `H` lies in compact
induction as soon as it is locally constant
(`Representation.mem_compactInduction_iff_isLocallyConstant`), because such a function is uniformly
locally constant (`Representation.exists_mem_nhds_one_forall_eq_of_isCompact`).
So a locally constant covariant function, cut off to `H K` for a compact open set `K`, is compactly
induced (`Representation.exists_mem_compactInduction_eq_indicator`).
Up to the action of `H`, a compactly induced vector has only finitely many values
(`Representation.exists_finite_forall_apply_eq_of_mem_compactInduction`).
`Representation.compactInduction_eq_smoothVectors` gives equality with smooth coinduction when
the coset space is compact. `Representation.IntertwiningMap.compactInductionLift` uses
`Representation.IntertwiningMap.coindSummand` to extend intertwiners from an open subgroup.
The extension is characterized by its values on `Representation.compactInductionOfSmooth`
via `Representation.IntertwiningMap.compactInductionLift_unique`.
The decomposition `Representation.compactInduction_eq_sum_translate_compactInductionOfSmooth`
writes every compactly induced vector as a sum of translates of these identity-coset vectors;
hence compact induction of a torsion module is torsion
(`Representation.isTorsion_compactInduction`). Compact induction of a module killed by a set of
scalars is killed by it (`Representation.isTorsionBySet_compactInduction`).
A vector of the inducing representation that is fixed by `H ∩ g K g⁻¹`, for a compact open subgroup
`K`, is the value at `g` of a compactly induced vector fixed by `K`
(`Representation.exists_mem_compactInduction_le_stabilizer_val_eq`).
`Representation.compactInductionIndicator` cuts a compactly induced vector off along a clopen
subset of the coset space. A vector lies in an additive subgroup, for instance a submodule, that is
stable under cutting off as soon as it does so locally on the support of the vector
(`Representation.mem_of_forall_exists_compactInductionIndicator_mem`).
Compact induction of an injective intertwining map is injective
(`Representation.compactInductionMap_injective`).
Compact induction only depends on the smooth vectors of the inducing representation
(`Representation.compactInductionMap_subtype_surjective`). The images, under a map
`f : c-Ind_H^G τ → ρ`, of the compact inductions of the subrepresentations of `τ` form a monotone
family from `⊥` to the range of `f`
(`Representation.IntertwiningMap.range_comp_compactInductionMap_mono`,
`Representation.IntertwiningMap.range_comp_compactInductionMap_bot`,
`Representation.IntertwiningMap.range_comp_compactInductionMap_top`).
`TauCeti.SmoothRep.cIndFunctor` acts by postcomposition and is linear over commutative rings.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, §2.4.
* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5.
-/

public section

open Set Function Topology
open scoped Pointwise

namespace Representation

variable {A G V W : Type*} [Semiring A] [Group G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {H : Subgroup G} {σ : Representation A H V} {τ : Representation A H W}

/-- **Covariance in terms of cosets.** Let `s` be a function on the preimage of a subset `Z` of
`G ⧸ H` under `g ↦ g⁻¹ H`, with `s (h g) = σ(h) s(g)`. If `x` and `y` have the same image in
`G ⧸ H`, then `s y = σ(y x⁻¹) s(x)`. -/
theorem apply_eq_of_mk_inv_eq_mk_inv {Z : Set (G ⧸ H)} {s : H.invCosetPreimage Z → V}
    (hσ : ∀ (h : H) (x y : H.invCosetPreimage Z), (y : G) = h * x → s y = σ h (s x))
    {x y : H.invCosetPreimage Z} (hxy : (((y : G)⁻¹ : G) : G ⧸ H) = (((x : G)⁻¹ : G) : G ⧸ H)) :
    s y = σ ⟨y * (x : G)⁻¹, QuotientGroup.mk_inv_eq_mk_inv_iff.1 hxy⟩ (s x) :=
  hσ _ x y (by simp)

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Inverting the argument of a smooth coinduced function gives a locally constant function.
The open stabilizer provides neighbourhoods even when inversion is not assumed continuous. -/
theorem isLocallyConstant_coindV_inv_of_mem_smoothVectors {f : σ.coindV H.subtype}
    (hf : f ∈ (σ.coind H.subtype).smoothVectors) : IsLocallyConstant fun x : G ↦ f.val x⁻¹ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(· * x⁻¹) ⁻¹' ((σ.coind H.subtype).stabilizer f : Set G),
    (mem_smoothVectors_iff.1 hf).preimage (continuous_mul_const _), by simp, ?_⟩
  intro y hy
  have hm : y * x⁻¹ ∈ (σ.coind H.subtype).stabilizer f := hy
  have hi : x * y⁻¹ ∈ (σ.coind H.subtype).stabilizer f := by
    simpa only [mul_inv_rev, inv_inv] using Subgroup.inv_mem _ hm
  have h := congrArg (fun v : σ.coindV H.subtype ↦ v.val x⁻¹) (mem_stabilizer.1 hi)
  simpa only [coe_coind_apply, inv_mul_cancel_left] using h

/-- A coinduced function is a smooth vector exactly when it is right invariant under an open
subgroup. -/
theorem mem_smoothVectors_coind_iff {f : σ.coindV H.subtype} :
    f ∈ (σ.coind H.subtype).smoothVectors ↔
      IsOpen (TauCeti.rightTranslationStabilizer f.val : Set G) := by
  rw [mem_smoothVectors_iff, stabilizer_coind_eq]

/-- A smooth coinduced function is locally constant. -/
theorem isLocallyConstant_coindV_of_mem_smoothVectors {f : σ.coindV H.subtype}
    (hf : f ∈ (σ.coind H.subtype).smoothVectors) : IsLocallyConstant f.val :=
  TauCeti.isLocallyConstant_of_isOpen_rightTranslationStabilizer (mem_smoothVectors_coind_iff.1 hf)

/-- The support modulo `H` of a smooth vector of coinduction is open and closed. -/
theorem isClopen_coindSupport_of_mem_smoothVectors {f : σ.coindV H.subtype}
    (hf : f ∈ (σ.coind H.subtype).smoothVectors) : IsClopen (coindSupport f) := by
  apply (QuotientGroup.isQuotientMap_mk H).isClopen_preimage.1
  have hs : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' coindSupport f =
      support (fun x : G ↦ f.val x⁻¹) := by
    ext g
    have h := coindSupport_mk_inv_mem_iff (f := f) (g := g⁻¹)
    simpa only [Set.mem_preimage, mem_support, inv_inv] using h
  rw [hs]
  exact LocallyConstant.isClopen_support ⟨_, isLocallyConstant_coindV_inv_of_mem_smoothVectors hf⟩

/-- The support modulo `H` of a smooth vector of coinduction is closed. -/
theorem isClosed_coindSupport_of_mem_smoothVectors {f : σ.coindV H.subtype}
    (hf : f ∈ (σ.coind H.subtype).smoothVectors) : IsClosed (coindSupport f) :=
  (isClopen_coindSupport_of_mem_smoothVectors hf).isClosed

variable (σ) in
/-- Compact induction from `H` consists of the smooth vectors in coinduction whose support
modulo `H` is compact. -/
def compactInduction : Subrepresentation (σ.coind H.subtype) where
  toSubmodule := let S := (σ.coind H.subtype).smoothVectors
    { carrier := {f | f ∈ S ∧ IsCompact (coindSupport f)}
      add_mem' := fun {f k} hf hk ↦ by
        have hs := S.toSubmodule.add_mem hf.1 hk.1
        refine ⟨hs, (hf.2.union hk.2).of_isClosed_subset
          (isClosed_coindSupport_of_mem_smoothVectors hs) ?_⟩
        simp only [coindSupport_def, ← Set.image_union]
        exact Set.image_mono (support_add f.val k.val)
      zero_mem' := ⟨S.toSubmodule.zero_mem,
        (coindSupport_zero (σ := σ)).symm ▸ isCompact_empty⟩
      smul_mem' := fun c f hf ↦ by
        have hs := S.toSubmodule.smul_mem c hf.1
        refine ⟨hs, hf.2.of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hs) ?_⟩
        simpa only [coindSupport_def, Submodule.coe_smul] using
          Set.image_mono (support_const_smul_subset c f.val) }
  apply_mem_toSubmodule g f hf :=
    ⟨apply_mem_smoothVectors hf.1 g, coindSupport_coind_apply f g ▸
      hf.2.image (continuous_const_smul g)⟩

/-- Membership in compact induction is smoothness and compactness of support modulo `H`. -/
@[simp] theorem mem_compactInduction_iff {f : σ.coindV H.subtype} :
    f ∈ σ.compactInduction ↔
      f ∈ (σ.coind H.subtype).smoothVectors ∧ IsCompact (coindSupport f) :=
  (Iff.rfl)

variable (σ) in
/-- A vector of the compact induction takes, up to the action of `H`, only finitely many values:
there is a finite set `s` of vectors such that every value of `f` is `σ h v` with `h : H` and
`v ∈ s`. -/
theorem exists_finite_forall_apply_eq_of_mem_compactInduction {f : σ.coindV H.subtype}
    (hf : f ∈ σ.compactInduction) :
    ∃ s : Set V, s.Finite ∧ ∀ x : G, ∃ h : H, ∃ v ∈ s, f.val x = σ h v := by
  obtain ⟨hs, hc⟩ := mem_compactInduction_iff.1 hf
  let r (x : G) := f.val x⁻¹
  have hr : IsLocallyConstant r := isLocallyConstant_coindV_inv_of_mem_smoothVectors hs
  let O (v : V) : Set (G ⧸ H) := QuotientGroup.mk '' {x | r x = v}
  have hO (v : V) : IsOpen (O v) := QuotientGroup.isOpenMap_coe _ (hr.isOpen_fiber v)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover O hO <| by
    rw [coindSupport_def]
    rintro _ ⟨x, _, rfl⟩
    exact mem_iUnion.2 ⟨r x⁻¹, x⁻¹, rfl, rfl⟩
  refine ⟨insert 0 (t : Set V), t.finite_toSet.insert 0, fun x ↦ ?_⟩
  by_cases hx : f.val x = 0
  · exact ⟨1, 0, .inl rfl, by rw [hx, map_zero]⟩
  obtain ⟨v, hv, y, he, hy⟩ := mem_iUnion₂.1 (ht (coindSupport_mk_inv_mem_iff.2 hx))
  have hm : x * y ∈ H := by simpa only [inv_inv] using QuotientGroup.eq.mp hy.symm
  refine ⟨⟨x * y, hm⟩, v, .inr hv, ?_⟩
  have hcov := f.property ⟨x * y, hm⟩ y⁻¹
  simp only [Subgroup.subtype_apply, mul_inv_cancel_right] at hcov
  exact hcov.trans (congrArg (σ ⟨x * y, hm⟩) he)

/-- **Compactly induced vectors with a prescribed value.** For a compact open subgroup `K` and
`g ∈ G`, every vector `v` fixed by `H ∩ g K g⁻¹` is the value at `g` of a `K`-fixed vector of
`c-Ind_H^G σ` that vanishes outside `H g K`, that is, whose support modulo `H` is contained in the
image of `g K` under `x ↦ x⁻¹ H`. -/
theorem exists_mem_compactInduction_le_stabilizer_val_eq {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (g : G) {v : V}
    (hv : ∀ h : H, g⁻¹ * h * g ∈ K → σ h v = v) :
    ∃ f ∈ σ.compactInduction, (K : Subgroup G) ≤ (σ.coind H.subtype).stabilizer f ∧ f.val g = v ∧
      coindSupport f ⊆ (fun x : G ↦ ((x⁻¹ : G) : G ⧸ H)) '' ((g * ·) '' (K : Set G)) := by
  obtain ⟨f, hfK, hfg, hfs⟩ := σ.exists_coindV_le_stabilizer_val_eq (K := (K : Subgroup G)) g hv
  have hf : f ∈ (σ.coind H.subtype).smoothVectors :=
    mem_smoothVectors_iff_exists_openSubgroup.2 ⟨K, hfK⟩
  refine ⟨f, mem_compactInduction_iff.2 ⟨hf, ?_⟩, hfK, hfg, hfs⟩
  -- the image of `g K` under `x ↦ x⁻¹ H` is the image of the compact set `K g⁻¹` in `G ⧸ H`
  refine ((hK.image (continuous_mul_const g⁻¹)).image
    (QuotientGroup.continuous_mk (N := H))).of_isClosed_subset
      (isClosed_coindSupport_of_mem_smoothVectors hf) (hfs.trans ?_)
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  exact ⟨_, ⟨k⁻¹, inv_mem hk, rfl⟩, congrArg _ (mul_inv_rev g k).symm⟩

section LocallyConstant

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {σ : Representation A H V}

/-- **Uniform local constancy.** Let `s` be a locally constant function on the preimage of a subset
`Z` of `G ⧸ H` under `g ↦ g⁻¹ H`, with `s (h g) = σ(h) s(g)` and with compact support modulo `H`.
Then `s x = s y` whenever `x⁻¹ y` lies in some neighbourhood of `1` that does not depend on `x`
and `y`. -/
theorem exists_mem_nhds_one_forall_eq_of_isCompact {Z : Set (G ⧸ H)}
    {s : H.invCosetPreimage Z → V} (hs : IsLocallyConstant s)
    (hσ : ∀ (h : H) (x y : H.invCosetPreimage Z), (y : G) = h * x → s y = σ h (s x))
    (hc : IsCompact ((fun x : H.invCosetPreimage Z ↦ (((x : G)⁻¹ : G) : G ⧸ H)) '' support s)) :
    ∃ K ∈ 𝓝 (1 : G), ∀ x y : H.invCosetPreimage Z, (x : G)⁻¹ * y ∈ K → s y = s x := by
  -- Near each point of the support, hence near the whole support, one neighbourhood suffices.
  obtain ⟨K, hK1, hK⟩ : ∃ K ∈ 𝓝 (1 : G), ∀ x y : H.invCosetPreimage Z,
      (((x : G)⁻¹ : G) : G ⧸ H) ∈
        (fun x : H.invCosetPreimage Z ↦ (((x : G)⁻¹ : G) : G ⧸ H)) '' support s →
      (x : G)⁻¹ * y ∈ K → s y = s x := by
    refine hc.induction_on (p := fun S ↦ ∃ K ∈ 𝓝 (1 : G), ∀ x y : H.invCosetPreimage Z,
      (((x : G)⁻¹ : G) : G ⧸ H) ∈ S → (x : G)⁻¹ * y ∈ K → s y = s x)
      ⟨univ, Filter.univ_mem, by simp⟩
      (fun S T hST ⟨K, hK1, hK⟩ ↦ ⟨K, hK1, fun x y hx ↦ hK x y (hST hx)⟩)
      (fun S T ⟨K, hK1, hK⟩ ⟨L, hL1, hL⟩ ↦ ⟨K ∩ L, Filter.inter_mem hK1 hL1,
        fun x y hx hxy ↦ hx.elim (hK x y · hxy.1) (hL x y · hxy.2)⟩) ?_
    rintro _ ⟨x, -, rfl⟩
    obtain ⟨N, hN, hNs⟩ := isOpen_induced_iff.1 (hs.isOpen_fiber (s x))
    have hNs' (y : H.invCosetPreimage Z) : (y : G) ∈ N ↔ s y = s x := Set.ext_iff.1 hNs y
    obtain ⟨K, hKo, hK1, hK⟩ := exists_open_nhds_one_mul_subset
      ((hN.preimage (continuous_const_mul (x : G))).mem_nhds
        (by simpa using (hNs' x).2 rfl : (1 : G) ∈ ((x : G) * ·) ⁻¹' N))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds
      ((QuotientGroup.isOpenQuotientMap_mk_inv.isOpenMap _
        (isOpenMap_mul_left (x : G) _ hKo)).mem_nhds ⟨x, ⟨1, hK1, mul_one _⟩, rfl⟩), K,
      hKo.mem_nhds hK1, ?_⟩
    rintro y z ⟨_, ⟨k, hk, rfl⟩, hy⟩ hyz
    -- `y` lies in `H x k` with `k ∈ K`, so `s` is `σ(h) s(x)` at every point of `y K`.
    have hh : (y : G) * (x * k)⁻¹ ∈ H := QuotientGroup.mk_inv_eq_mk_inv_iff.1 hy.symm
    have key (w : H.invCosetPreimage Z) (hw : (y : G)⁻¹ * w ∈ K) : s w = σ ⟨_, hh⟩ (s x) := by
      have hwh : (w : G) * (x * (k * ((y : G)⁻¹ * w)))⁻¹ = y * (x * k)⁻¹ := by simp [mul_assoc]
      have hwx := QuotientGroup.mk_inv_eq_mk_inv_iff.2 (hwh ▸ hh)
      have hwZ : (x : G) * (k * ((y : G)⁻¹ * w)) ∈ H.invCosetPreimage Z :=
        Subgroup.mem_invCosetPreimage.2 (hwx ▸ Subgroup.mem_invCosetPreimage.1 w.property)
      rw [apply_eq_of_mk_inv_eq_mk_inv hσ (x := ⟨_, hwZ⟩) hwx,
        (hNs' ⟨_, hwZ⟩).1 (hK (mul_mem_mul hk hw))]
      simp only [hwh]
    rw [key z hyz, key y (by simpa using hK1)]
  refine ⟨K ∩ (·⁻¹) ⁻¹' K, Filter.inter_mem hK1
    (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hK1)), fun x y hxy ↦ ?_⟩
  by_cases hx : s x = 0
  · by_cases hy : s y = 0
    · rw [hx, hy]
    · exact (hK y x ⟨y, hy, rfl⟩ (by simpa using hxy.2)).symm
  · exact hK x y ⟨x, hx, rfl⟩ hxy.1

/-- A locally constant covariant function with compact support modulo `H` is smooth. -/
private theorem mem_smoothVectors_of_isLocallyConstant {f : σ.coindV H.subtype}
    (hf : IsLocallyConstant f.val) (hc : IsCompact (coindSupport f)) :
    f ∈ (σ.coind H.subtype).smoothVectors := by
  have hZ (x : G) : x ∈ H.invCosetPreimage univ := by simp
  obtain ⟨K, hK1, hK⟩ := exists_mem_nhds_one_forall_eq_of_isCompact (σ := σ) (Z := univ)
    (s := fun x ↦ f.val x) (hf.comp_continuous continuous_subtypeVal)
    (fun h x y hxy ↦ (congrArg f.val hxy).trans (f.property h x)) <| by
      convert hc using 1
      rw [coindSupport_def]
      ext q
      exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x, hx, hq⟩, fun ⟨x, hx, hq⟩ ↦ ⟨⟨x, hZ x⟩, hx, hq⟩⟩
  refine mem_smoothVectors_iff.2 (Subgroup.isOpen_of_mem_nhds _ (g := 1) <|
    Filter.mem_of_superset hK1 fun k hk ↦
      mem_stabilizer.2 <| Subtype.ext <| funext fun x ↦ ?_)
  rw [coe_coind_apply]
  exact hK ⟨x, hZ x⟩ ⟨x * k, hZ _⟩ (by simpa using hk)

/-- **Compact induction consists of the locally constant covariant functions with compact support
modulo `H`**: such a function is automatically fixed by an open subgroup of the topological
group `G`. -/
theorem mem_compactInduction_iff_isLocallyConstant {f : σ.coindV H.subtype} :
    f ∈ σ.compactInduction ↔ IsLocallyConstant f.val ∧ IsCompact (coindSupport f) := by
  rw [mem_compactInduction_iff]
  refine and_congr_left fun hc ↦
    ⟨isLocallyConstant_coindV_of_mem_smoothVectors, fun hf ↦
      mem_smoothVectors_of_isLocallyConstant hf hc⟩

/-- Let `f` be a locally constant covariant function. The function that is `f` on the preimage of a
clopen subset `U` of the coset space and zero elsewhere is covariant and locally constant, and its
support is the part of the support of `f` in `U`. -/
private theorem indicator_mem_coindV {f : σ.coindV H.subtype} (hf : IsLocallyConstant f.val)
    {U : Set (G ⧸ H)} (hU : IsClopen U) :
    ∃ h : (H.invCosetPreimage U).indicator f.val ∈ σ.coindV H.subtype,
      IsLocallyConstant ((H.invCosetPreimage U).indicator f.val) ∧
        coindSupport (⟨_, h⟩ : σ.coindV H.subtype) = coindSupport f ∩ U := by
  have hU' : IsClopen (H.invCosetPreimage U) :=
    H.invCosetPreimage_def U ▸ hU.preimage QuotientGroup.isOpenQuotientMap_mk_inv.continuous
  refine ⟨mem_coindV.2 fun h x ↦ ?_,
    ((⟨f.val, hf⟩ : LocallyConstant G V).indicator hU').isLocallyConstant, ?_⟩
  · by_cases hx : x ∈ H.invCosetPreimage U
    · have hhx := (H.mul_mem_invCosetPreimage_left_iff h).2 hx
      rw [Subgroup.subtype_apply, indicator_of_mem hhx, indicator_of_mem hx]
      exact f.property h x
    · have hhx := mt (H.mul_mem_invCosetPreimage_left_iff h).1 hx
      rw [Subgroup.subtype_apply, indicator_of_notMem hhx, indicator_of_notMem hx, map_zero]
  · rw [coindSupport_def, support_indicator, H.invCosetPreimage_def, image_preimage_inter,
      inter_comm, coindSupport_def]

/-- Let `f` be a vector of compact induction. The function that is `f` on the preimage of a clopen
subset `U` of the coset space and zero elsewhere is a vector of compact induction, and its support
is the part of the support of `f` in `U`. -/
private theorem indicator_mem_compactInduction {f : σ.coindV H.subtype}
    (hf : f ∈ σ.compactInduction) {U : Set (G ⧸ H)} (hU : IsClopen U) :
    ∃ h : (H.invCosetPreimage U).indicator f.val ∈ σ.coindV H.subtype,
      ⟨_, h⟩ ∈ σ.compactInduction ∧
        coindSupport (⟨_, h⟩ : σ.coindV H.subtype) = coindSupport f ∩ U := by
  obtain ⟨hfl, hfc⟩ := mem_compactInduction_iff_isLocallyConstant.1 hf
  obtain ⟨h, hl, hs⟩ := indicator_mem_coindV hfl hU
  exact ⟨h, mem_compactInduction_iff_isLocallyConstant.2
    ⟨hl, hs ▸ hfc.inter_right hU.isClosed⟩, hs⟩

/-- **Cutting off a covariant function.** For a locally constant covariant function `f` and a
compact open set `K`, the function that is `f` on `H K` and zero elsewhere is a vector of compact
induction. -/
theorem exists_mem_compactInduction_eq_indicator {f : σ.coindV H.subtype}
    (hf : IsLocallyConstant f.val) {K : Set G} (hKc : IsCompact K) (hKo : IsOpen K) :
    ∃ f' ∈ σ.compactInduction, f'.val = ((H : Set G) * K).indicator f.val := by
  let q (g : G) : G ⧸ H := (g⁻¹ : G)
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk_inv
  have hHK : H.invCosetPreimage (q '' K) = (H : Set G) * K := by
    ext g
    rw [Subgroup.mem_invCosetPreimage, mem_mul]
    refine ⟨fun ⟨k, hk, h⟩ ↦ ⟨g * k⁻¹, QuotientGroup.mk_inv_eq_mk_inv_iff.1 h.symm, k, hk, by simp⟩,
      ?_⟩
    rintro ⟨x, hx, k, hk, rfl⟩
    exact ⟨k, hk, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simpa using hx)⟩
  have hU : IsClopen (q '' K) := by
    refine hq.isQuotientMap.isClopen_preimage.1 ?_
    rw [← H.invCosetPreimage_def, hHK]
    exact ⟨hKo.closure_mul (H : Set G) ▸ isClosed_closure.mul_right_of_isCompact hKc, hKo.mul_left⟩
  have hfc : IsClosed (coindSupport f) := by
    refine (hq.isQuotientMap.isClopen_preimage.1 ?_).isClosed
    have hs : q ⁻¹' coindSupport f = support f.val := ext fun g ↦ coindSupport_mk_inv_mem_iff
    rw [hs]
    exact LocallyConstant.isClopen_support ⟨_, hf⟩
  obtain ⟨h, hl, hs⟩ := indicator_mem_coindV hf hU
  refine ⟨⟨_, h⟩, mem_compactInduction_iff_isLocallyConstant.2 ⟨hl, ?_⟩,
    congrArg (fun S : Set G ↦ S.indicator f.val) hHK⟩
  rw [hs]
  exact (hKc.image hq.continuous).inter_left hfc

variable (σ) in
/-- **Cutting off** the vectors of compact induction along a clopen subset `U` of the coset space,
as a linear map: a function `f` is replaced by zero outside the preimage of `U`. -/
noncomputable def compactInductionIndicator {U : Set (G ⧸ H)} (hU : IsClopen U) :
    σ.compactInduction.toSubmodule →ₗ[A] σ.compactInduction.toSubmodule where
  toFun f := ⟨⟨(H.invCosetPreimage U).indicator f.val.val,
    (indicator_mem_compactInduction f.property hU).fst⟩,
      (indicator_mem_compactInduction f.property hU).snd.1⟩
  map_add' f f' := Subtype.ext <| Subtype.ext <| indicator_add _ f.val.val f'.val.val
  map_smul' a f := Subtype.ext <| Subtype.ext <| indicator_const_smul _ a f.val.val

/-- The cut-off of `f` along `U` is `f` on the preimage of `U` and zero elsewhere. -/
theorem compactInductionIndicator_apply {U : Set (G ⧸ H)} (hU : IsClopen U)
    (f : σ.compactInduction.toSubmodule) (x : G) :
    (σ.compactInductionIndicator hU f).val.val x =
      (H.invCosetPreimage U).indicator f.val.val x :=
  (rfl)

/-- The cut-off of `f` along `U` agrees with `f` on the preimage of `U`. -/
@[simp]
theorem compactInductionIndicator_apply_of_mem {U : Set (G ⧸ H)} (hU : IsClopen U)
    (f : σ.compactInduction.toSubmodule) {x : G} (hx : ((x⁻¹ : G) : G ⧸ H) ∈ U) :
    (σ.compactInductionIndicator hU f).val.val x = f.val.val x :=
  (compactInductionIndicator_apply hU f x).trans
    (indicator_of_mem (Subgroup.mem_invCosetPreimage.2 hx) _)

/-- The cut-off of `f` along `U` vanishes outside the preimage of `U`. -/
@[simp]
theorem compactInductionIndicator_apply_of_notMem {U : Set (G ⧸ H)} (hU : IsClopen U)
    (f : σ.compactInduction.toSubmodule) {x : G} (hx : ((x⁻¹ : G) : G ⧸ H) ∉ U) :
    (σ.compactInductionIndicator hU f).val.val x = 0 :=
  (compactInductionIndicator_apply hU f x).trans
    (indicator_of_notMem (mt Subgroup.mem_invCosetPreimage.1 hx) _)

/-- The support of the cut-off of `f` along `U` is the part of the support of `f` in `U`. -/
@[simp]
theorem coindSupport_compactInductionIndicator {U : Set (G ⧸ H)} (hU : IsClopen U)
    (f : σ.compactInduction.toSubmodule) :
    coindSupport (σ.compactInductionIndicator hU f).val = coindSupport f.val ∩ U :=
  (indicator_mem_compactInduction f.property hU).snd.2

/-- Cutting off along a set containing the support does nothing. -/
theorem compactInductionIndicator_eq_self {U : Set (G ⧸ H)} (hU : IsClopen U)
    {f : σ.compactInduction.toSubmodule} (hf : coindSupport f.val ⊆ U) :
    σ.compactInductionIndicator hU f = f :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    by_cases hx : ((x⁻¹ : G) : G ⧸ H) ∈ U
    · exact compactInductionIndicator_apply_of_mem hU f hx
    · rw [compactInductionIndicator_apply_of_notMem hU f hx,
        coindV_apply_eq_zero_of_coindSupport_subset hf hx]

/-- Cutting off along the empty set gives zero. -/
@[simp]
theorem compactInductionIndicator_empty (f : σ.compactInduction.toSubmodule) :
    σ.compactInductionIndicator isClopen_empty f = 0 :=
  Subtype.ext <| Subtype.ext <| funext fun _ ↦
    compactInductionIndicator_apply_of_notMem _ f (notMem_empty _)

/-- Cutting off along the whole coset space does nothing. -/
@[simp]
theorem compactInductionIndicator_univ (f : σ.compactInduction.toSubmodule) :
    σ.compactInductionIndicator isClopen_univ f = f :=
  compactInductionIndicator_eq_self _ (subset_univ _)

/-- Cutting off along `U'` and then along `U` is cutting off along `U ∩ U'`. -/
@[simp]
theorem compactInductionIndicator_compactInductionIndicator {U U' : Set (G ⧸ H)} (hU : IsClopen U)
    (hU' : IsClopen U') (f : σ.compactInduction.toSubmodule) :
    σ.compactInductionIndicator hU (σ.compactInductionIndicator hU' f) =
      σ.compactInductionIndicator (hU.inter hU') f :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    rw [compactInductionIndicator_apply, funext (compactInductionIndicator_apply hU' f),
      indicator_indicator, compactInductionIndicator_apply, H.invCosetPreimage_def (U ∩ U'),
      preimage_inter, ← H.invCosetPreimage_def, ← H.invCosetPreimage_def]

/-- Inclusion–exclusion for the cut-offs along `U`, `U'`, `U ∪ U'` and `U ∩ U'`. -/
theorem compactInductionIndicator_union_add_inter {U U' : Set (G ⧸ H)} (hU : IsClopen U)
    (hU' : IsClopen U') (f : σ.compactInduction.toSubmodule) :
    σ.compactInductionIndicator (hU.union hU') f + σ.compactInductionIndicator (hU.inter hU') f =
      σ.compactInductionIndicator hU f + σ.compactInductionIndicator hU' f :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, compactInductionIndicator_apply,
      H.invCosetPreimage_def, preimage_union, preimage_inter, indicator_union_add_inter_apply]

/-- **Equivariance of the cut-offs**: cutting off the translate of `f` by `g` along `g U` gives the
translate by `g` of the cut-off of `f` along `U`. -/
theorem compactInductionIndicator_smul_apply {U : Set (G ⧸ H)} (hU : IsClopen U) (g : G)
    (f : σ.compactInduction.toSubmodule) :
    σ.compactInductionIndicator (U := g • U) ⟨hU.1.smul g, hU.2.smul g⟩
        (σ.compactInduction.toRepresentation g f) =
      σ.compactInduction.toRepresentation g (σ.compactInductionIndicator hU f) :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    classical
    refine (compactInductionIndicator_apply _ _ x).trans ?_
    simp only [Subrepresentation.coe_toRepresentation_apply, coe_coind_apply,
      compactInductionIndicator_apply, indicator_apply, Subgroup.mem_invCosetPreimage,
      mem_smul_set_iff_inv_smul_mem, MulAction.Quotient.smul_coe, smul_eq_mul, mul_inv_rev]

/-- A function in the compact induction that vanishes at `g` has a zero cut-off along a clopen
neighbourhood of `g⁻¹ H`. -/
theorem exists_compactInductionIndicator_eq_zero {f : σ.compactInduction.toSubmodule} {g : G}
    (hf : f.val.val g = 0) : ∃ (U : Set (G ⧸ H)) (hU : IsClopen U),
      ((g⁻¹ : G) : G ⧸ H) ∈ U ∧ σ.compactInductionIndicator hU f = 0 := by
  refine ⟨(coindSupport f.val)ᶜ, (isClopen_coindSupport_of_mem_smoothVectors
    (mem_compactInduction_iff.1 f.property).1).compl, fun hg ↦ coindSupport_mk_inv_mem_iff.1 hg hf,
    Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_⟩
  by_cases hx : ((x⁻¹ : G) : G ⧸ H) ∈ coindSupport f.val
  · exact compactInductionIndicator_apply_of_notMem _ f fun h ↦ h hx
  · exact (compactInductionIndicator_apply_of_mem _ f hx).trans
      (of_not_not (mt coindSupport_mk_inv_mem_iff.2 hx))

end LocallyConstant

section Localisation

variable {A V G : Type*} [Ring A] [AddCommGroup V] [Module A V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H : Subgroup G} {σ : Representation A H V}

/-- **Localisation on the coset space.** Let `S` be an additive subgroup of `c-Ind_H^G σ`, for
instance a submodule, that is stable under cutting off along the members of a family `𝒰` of clopen
subsets of `G ⧸ H`. If every point of the support of `f` has a neighbourhood in `𝒰` along which the
cut-off of `f` lies in `S`, then `f` lies in `S`. -/
theorem mem_of_forall_exists_compactInductionIndicator_mem
    {S : AddSubgroup σ.compactInduction.toSubmodule} {𝒰 : Set (Set (G ⧸ H))}
    (h𝒰 : ∀ U ∈ 𝒰, IsClopen U)
    (hS : ∀ U, ∀ hU : U ∈ 𝒰, ∀ f ∈ S, σ.compactInductionIndicator (h𝒰 U hU) f ∈ S)
    {f : σ.compactInduction.toSubmodule}
    (hf : ∀ y ∈ coindSupport f.val, ∃ U, ∃ hU : U ∈ 𝒰, y ∈ U ∧
      σ.compactInductionIndicator (h𝒰 U hU) f ∈ S) : f ∈ S := by
  -- The compact support of `f` is covered by one clopen set such that cutting off along it
  -- preserves `S` and carries `f` into `S`.
  obtain ⟨U, hU, hsub, -, hfU⟩ : ∃ U, ∃ hU : IsClopen U, coindSupport f.val ⊆ U ∧
      (∀ g ∈ S, σ.compactInductionIndicator hU g ∈ S) ∧ σ.compactInductionIndicator hU f ∈ S := by
    refine (mem_compactInduction_iff.1 f.property).2.induction_on (p := fun s ↦ ∃ U,
      ∃ hU : IsClopen U, s ⊆ U ∧ (∀ g ∈ S, σ.compactInductionIndicator hU g ∈ S) ∧
        σ.compactInductionIndicator hU f ∈ S) ?_ ?_ ?_ ?_
    · exact ⟨∅, isClopen_empty, subset_rfl, by simp, by simp⟩
    · exact fun s t hst ⟨U, hU, ht, h⟩ ↦ ⟨U, hU, hst.trans ht, h⟩
    · rintro s t ⟨U, hU, hs, hSU, hfU⟩ ⟨U', hU', ht, hSU', hfU'⟩
      have key (g : σ.compactInduction.toSubmodule) (h : σ.compactInductionIndicator hU g ∈ S)
          (h' : σ.compactInductionIndicator hU' g ∈ S) :
          σ.compactInductionIndicator (hU.union hU') g ∈ S := by
        refine (S.add_mem_cancel_right (hSU _ h')).1 ?_
        rw [compactInductionIndicator_compactInductionIndicator hU hU',
          compactInductionIndicator_union_add_inter hU hU']
        exact S.add_mem h h'
      exact ⟨U ∪ U', hU.union hU', union_subset_union hs ht,
        fun g hg ↦ key g (hSU g hg) (hSU' g hg), key f hfU hfU'⟩
    · intro y hy
      obtain ⟨U, hU, hy, h⟩ := hf y hy
      exact ⟨U, mem_nhdsWithin_of_mem_nhds ((h𝒰 U hU).isOpen.mem_nhds hy), U, h𝒰 U hU, subset_rfl,
        hS U hU, h⟩
  rwa [compactInductionIndicator_eq_self hU hsub] at hfU

end Localisation

/-- For an open inducing subgroup, compact support modulo the subgroup is finite. -/
theorem finite_coindSupport_of_isOpen (hH : IsOpen (H : Set G))
    (v : τ.compactInduction.toSubmodule) : (coindSupport v.val).Finite := by
  let _ := QuotientGroup.discreteTopology hH
  exact (mem_compactInduction_iff.mp v.property).2.finite_of_discrete

-- The existing simplifier lemmas expand the coinduced action before this rule can fire.
/-- The action of `g` in compact induction is right translation by `g`. -/
theorem compactInduction_apply_apply (f : σ.compactInduction.toSubmodule) (g x : G) :
    (σ.compactInduction.toRepresentation g f).val.val x = f.val.val (x * g) := by
  rw [Subrepresentation.coe_toRepresentation_apply, coe_coind_apply]

/-- Compact induction is a smooth representation. -/
instance : σ.compactInduction.toRepresentation.IsSmooth where
  isOpen_stabilizer f := σ.compactInduction.stabilizer_toRepresentation f ▸
    mem_smoothVectors_iff.1 (mem_compactInduction_iff.1 f.property).1

/-- If the coset space is compact, compact induction equals smooth coinduction. -/
theorem compactInduction_eq_smoothVectors (σ : Representation A H V) [CompactSpace (G ⧸ H)] :
    σ.compactInduction = (σ.coind H.subtype).smoothVectors := by
  ext f
  exact mem_compactInduction_iff.trans
    ⟨And.left, fun hf ↦ ⟨hf, (isClosed_coindSupport_of_mem_smoothVectors hf).isCompact⟩⟩

/-- Postcomposition by an intertwining map of coefficients restricts to compact induction. -/
def compactInductionMap (φ : σ.IntertwiningMap τ) :
    σ.compactInduction.toRepresentation.IntertwiningMap τ.compactInduction.toRepresentation :=
  ((coindMap H.subtype φ).comp σ.compactInduction.subtype).codRestrict _ fun f ↦ by
    simp only [IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]
    have hf := mem_compactInduction_iff.1 f.property
    have hs := (coindMap H.subtype φ).apply_mem_smoothVectors hf.1
    refine mem_compactInduction_iff.2
      ⟨hs, hf.2.of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hs) ?_⟩
    simp only [coindSupport_def]
    exact Set.image_mono (support_comp_subset (map_zero φ) f.val.val)

/-- On left-covariant functions the induced map acts by postcomposition. -/
@[simp]
theorem compactInductionMap_apply_apply (φ : σ.IntertwiningMap τ)
    (f : σ.compactInduction.toSubmodule) (g : G) :
    (compactInductionMap φ f).val.val g = φ (f.val.val g) := by
  rw [compactInductionMap, IntertwiningMap.codRestrict_apply_coe, IntertwiningMap.comp_apply,
    Subrepresentation.coe_subtype, coe_coindMap_apply_apply]

/-- Cutting off along a clopen set of cosets commutes with maps of coefficients. -/
theorem compactInductionMap_compactInductionIndicator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {σ : Representation A H V} {τ : Representation A H W}
    {U : Set (G ⧸ H)} (hU : IsClopen U) (φ : σ.IntertwiningMap τ)
    (f : σ.compactInduction.toSubmodule) :
    compactInductionMap φ (σ.compactInductionIndicator hU f) =
      τ.compactInductionIndicator hU (compactInductionMap φ f) :=
  Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    rw [compactInductionMap_apply_apply, compactInductionIndicator_apply,
      compactInductionIndicator_apply, funext (compactInductionMap_apply_apply φ f)]
    exact (congrFun (indicator_comp_of_zero (map_zero φ)) x).symm

/-- Compact induction of the identity is the identity. -/
@[simp]
theorem compactInductionMap_id (σ : Representation A H V) :
    compactInductionMap (.id σ) = .id σ.compactInduction.toRepresentation := by
  ext f g
  simp

/-- Compact induction of intertwining maps respects composition. -/
theorem compactInductionMap_comp {U : Type*} [AddCommMonoid U] [Module A U]
    {υ : Representation A H U} (ψ : τ.IntertwiningMap υ) (φ : σ.IntertwiningMap τ) :
    compactInductionMap (ψ.comp φ) = (compactInductionMap ψ).comp (compactInductionMap φ) := by
  ext f g
  simp

/-- Compact induction of an injective intertwining map is injective, since it acts by
postcomposition. -/
theorem compactInductionMap_injective {φ : σ.IntertwiningMap τ} (hφ : Function.Injective φ) :
    Function.Injective (compactInductionMap (G := G) φ) := fun f f' h ↦
  Subtype.ext <| Subtype.ext <| funext fun g ↦ hφ <| by
    rw [← compactInductionMap_apply_apply, ← compactInductionMap_apply_apply, h]

variable {ρ : Representation A G V}

/-- For an intertwiner into the restriction of `ρ`, transport the value of a coinduced
function to a value on the coset space. -/
def IntertwiningMap.coindSummand (f : IntertwiningMap τ (ρ.comp H.subtype))
    (v : τ.coindV H.subtype) : G ⧸ H → V :=
  fun q ↦ Quotient.liftOn' q (fun a : G ↦ ρ a (f (v.val a⁻¹))) fun a b hab ↦ by
    have hh : a⁻¹ * b ∈ H :=
      QuotientGroup.eq.mp (Quotient.sound hab : (a : G ⧸ H) = b)
    have hc := v.property ⟨a⁻¹ * b, hh⟩ b⁻¹
    simp only [Subgroup.subtype_apply, mul_inv_cancel_right] at hc
    have he : f (τ ⟨a⁻¹ * b, hh⟩ (v.val b⁻¹)) = ρ (a⁻¹ * b) (f (v.val b⁻¹)) :=
      f.isIntertwining _ _ _ _
    rw [hc, he, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- On the coset of `a`, the summand is the translate by `a` of the value at `a⁻¹`. -/
@[simp]
theorem IntertwiningMap.coindSummand_apply (f : IntertwiningMap τ (ρ.comp H.subtype))
    (v : τ.coindV H.subtype) (a : G) : f.coindSummand v (a : G ⧸ H) = ρ a (f (v.val a⁻¹)) := by
  rw [IntertwiningMap.coindSummand, QuotientGroup.quotient_liftOn_mk]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- The support of a transported summand is contained in the support modulo `H`. -/
theorem IntertwiningMap.support_coindSummand_subset (f : IntertwiningMap τ (ρ.comp H.subtype))
    (v : τ.coindV H.subtype) : Function.support (f.coindSummand v) ⊆ coindSupport v := by
  intro q
  refine QuotientGroup.induction_on q fun a ha ↦ ?_
  have hne : v.val a⁻¹ ≠ 0 := by
    intro hz
    exact ha (by simp only [coindSummand_apply, hz, map_zero])
  simpa only [inv_inv] using (coindSupport_mk_inv_mem_iff.2 hne)

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- Transporting a sum of coinduced vectors adds the transported values. -/
@[simp]
theorem IntertwiningMap.coindSummand_add (f : IntertwiningMap τ (ρ.comp H.subtype))
    (v w : τ.coindV H.subtype) : f.coindSummand (v + w) = f.coindSummand v + f.coindSummand w := by
  funext q
  exact QuotientGroup.induction_on q fun a ↦ by
    simp only [coindSummand_apply, Submodule.coe_add, Pi.add_apply, map_add]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] in
/-- Transporting a scalar multiple of a coinduced vector scales the transported values. -/
@[simp]
theorem IntertwiningMap.coindSummand_smul (f : IntertwiningMap τ (ρ.comp H.subtype))
    (c : A) (v : τ.coindV H.subtype) : f.coindSummand (c • v) = c • f.coindSummand v := by
  funext q
  exact QuotientGroup.induction_on q fun a ↦ by
    simp only [coindSummand_apply, Submodule.coe_smul, Pi.smul_apply, map_smul]

/-- An intertwiner into the restriction of `ρ` extends to compact induction by summing
the translates of its values over the coset space. -/
noncomputable def IntertwiningMap.compactInductionLift (f : IntertwiningMap τ (ρ.comp H.subtype))
    (hH : IsOpen (H : Set G)) : IntertwiningMap τ.compactInduction.toRepresentation ρ :=
  let F (v : τ.compactInduction.toSubmodule) := f.coindSummand v.val
  have hfin (v : τ.compactInduction.toSubmodule) : HasFiniteSupport (F v) :=
    (finite_coindSupport_of_isOpen hH v).subset (f.support_coindSummand_subset v.val)
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    { toFun := fun v ↦ ∑ᶠ q, F v q
      map_add' := fun v w ↦ by
        simpa only [F, Submodule.coe_add, coindSummand_add, Pi.add_apply] using
          (finsum_add_distrib (hfin v) (hfin w))
      map_smul' := fun c v ↦ by
        simpa only [F, Submodule.coe_smul, coindSummand_smul, Pi.smul_apply,
          RingHom.id_apply] using (smul_finsum' c (hfin v)).symm } fun g v ↦ by
    -- Expose the lift on both sides to move the action of `g` inside the sum.
    change (∑ᶠ q, F (τ.compactInduction.toRepresentation g v) q) = ρ g (∑ᶠ q, F v q)
    have hsum : ρ g (∑ᶠ q, F v q) = ∑ᶠ q, ρ g (F v q) :=
      (ρ g).toAddMonoidHom.map_finsum (hfin v)
    rw [hsum]
    -- Reindex the sum by the inverse of the translating element `g`.
    let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm g⁻¹
    refine finsum_eq_of_bijective e e.bijective fun q ↦ ?_
    exact QuotientGroup.induction_on q fun a ↦ by
      simp only [e, MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul,
        F, coindSummand_apply]
      -- Combine the two target actions and simplify the translated source argument.
      rw [compactInduction_apply_apply, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel_left, mul_inv_rev, inv_inv]

/-- The compact induction lift evaluates by summing the coset-indexed transported values. -/
theorem IntertwiningMap.compactInductionLift_eq_finsum (f : IntertwiningMap τ (ρ.comp H.subtype))
    (hH : IsOpen (H : Set G)) (v : τ.compactInduction.toSubmodule) :
    f.compactInductionLift hH v = ∑ᶠ q, f.coindSummand v.val q := by
  rfl

/-- The identity-coset vector attached to a smooth coefficient vector `w`. -/
noncomputable def compactInductionOfSmooth (hH : IsOpen (H : Set G)) {w : W}
    (hw : IsOpen (τ.stabilizer w : Set H)) : τ.compactInduction.toSubmodule :=
  let _ := Classical.propDecidable
  let v : τ.coindV H.subtype :=
    ⟨fun x ↦ if hx : x ∈ H then τ ⟨x, hx⟩ w else 0, by
      rw [mem_coindV]
      intro h x
      by_cases hx : x ∈ H
      · rw [Subgroup.subtype_apply, dite_eq_left hx, dite_eq_left (H.mul_mem h.property hx)]
        exact DFunLike.congr_fun (map_mul τ h ⟨x, hx⟩) w
      · rw [Subgroup.subtype_apply, dite_eq_right hx,
          dite_eq_right (mt (H.mul_mem_cancel_left h.property).1 hx), map_zero]⟩
  ⟨v, by
    refine mem_compactInduction_iff.2 ⟨?_, ?_⟩
    · have ho := hH.isOpenMap_subtypeVal _ hw
      refine mem_smoothVectors_iff.2 (Subgroup.isOpen_mono (H₁ := (τ.stabilizer w).map H.subtype)
        ?_ ho)
      rintro _ ⟨g, hg, rfl⟩
      refine mem_stabilizer.2 (Subtype.ext (funext fun x ↦ ?_))
      rw [coe_coind_apply, Subgroup.subtype_apply]
      by_cases hx : x ∈ H
      · simp only [v, dite_eq_left hx, dite_eq_left (H.mul_mem hx g.property)]
        have hmul : (⟨x * g, H.mul_mem hx g.property⟩ : H) = ⟨x, hx⟩ * g :=
          Subtype.ext (Subgroup.coe_mul H ⟨x, hx⟩ g).symm
        rw [hmul, map_mul, mul_apply_eq_comp]
        exact congrArg (τ ⟨x, hx⟩) (mem_stabilizer.1 hg)
      · simp only [v, dite_eq_right hx, dite_eq_right (mt (H.mul_mem_cancel_right g.property).1 hx)]
    · apply (finite_singleton (((1 : G) : G ⧸ H)) |>.subset ?_).isCompact
      rw [coindSupport_def]
      rintro q ⟨x, hx, rfl⟩
      have hm : x ∈ H := by
        by_contra hn
        exact hx (dite_eq_right hn)
      exact QuotientGroup.eq.mpr (by simpa only [inv_inv, mul_one] using hm)⟩

/-- On `H` the identity-coset vector evaluates by the coefficient action and vanishes elsewhere. -/
@[simp]
theorem compactInductionOfSmooth_apply (hH : IsOpen (H : Set G)) {w : W}
    (hw : IsOpen (τ.stabilizer w : Set H)) (x : G) [Decidable (x ∈ H)] :
    (compactInductionOfSmooth hH hw).val.val x = if hx : x ∈ H then τ ⟨x, hx⟩ w else 0 := by
  classical
  unfold compactInductionOfSmooth
  by_cases hx : x ∈ H
  · simp only [dite_eq_left hx]
  · simp only [dite_eq_right hx]

/-- Scalar multiplication commutes with taking identity-coset vectors: `c` times the
identity-coset vector of `w` is the identity-coset vector of `c • w`. -/
theorem compactInductionOfSmooth_smul (hH : IsOpen (H : Set G)) {w : W}
    (hw : IsOpen (τ.stabilizer w : Set H)) (c : A) (hcw : IsOpen (τ.stabilizer (c • w) : Set H)) :
    c • compactInductionOfSmooth hH hw = compactInductionOfSmooth hH hcw := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  simp only [Submodule.coe_smul, Pi.smul_apply, compactInductionOfSmooth_apply]
  by_cases hx : x ∈ H <;> simp [hx]

/-- Compact induction of an intertwining map `φ` sends the identity-coset vector of `v` to that of
`φ v`. The representations need not be smooth. -/
theorem compactInductionMap_compactInductionOfSmooth (hH : IsOpen (H : Set G))
    (φ : σ.IntertwiningMap τ) {v : V} (hv : IsOpen (σ.stabilizer v : Set H))
    (hφv : IsOpen (τ.stabilizer (φ v) : Set H)) :
    compactInductionMap φ (compactInductionOfSmooth hH hv) = compactInductionOfSmooth hH hφv := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  rw [compactInductionMap_apply_apply, compactInductionOfSmooth_apply,
    compactInductionOfSmooth_apply]
  by_cases hx : x ∈ H
  · rw [dite_eq_left hx, dite_eq_left hx, φ.isIntertwining]
  · rw [dite_eq_right hx, dite_eq_right hx, map_zero]

/-- The identity-coset vector of the zero vector is zero. -/
theorem compactInductionOfSmooth_eq_zero (hH : IsOpen (H : Set G)) {w : W}
    (hw : IsOpen (τ.stabilizer w : Set H)) (h : w = 0) : compactInductionOfSmooth hH hw = 0 := by
  classical
  subst h
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  simp only [compactInductionOfSmooth_apply, map_zero, dite_eq_ite, ite_self,
    ZeroMemClass.coe_zero, Pi.zero_apply]

/-- The compact induction lift restricts to the original map on identity-coset vectors. -/
@[simp]
theorem IntertwiningMap.compactInductionLift_apply_compactInductionOfSmooth
    (f : IntertwiningMap τ (ρ.comp H.subtype)) (hH : IsOpen (H : Set G)) {w : W}
    (hw : IsOpen (τ.stabilizer w : Set H)) :
    f.compactInductionLift hH (compactInductionOfSmooth hH hw) = f w := by
  classical
  rw [compactInductionLift_eq_finsum, finsum_eq_single _ ((1 : G) : G ⧸ H)]
  · simp only [coindSummand_apply, compactInductionOfSmooth_apply, inv_one, Subgroup.one_mem,
      dite_eq_left]
    have hone : (⟨1, H.one_mem⟩ : H) = 1 := (Subgroup.mk_eq_one (H := H)).2 rfl
    simp only [hone, map_one, one_apply_eq_self]
  · intro q
    refine QuotientGroup.induction_on q fun a ha ↦ ?_
    have hn : a⁻¹ ∉ H := fun hm ↦ ha (QuotientGroup.eq.mpr (by simpa only [mul_one] using hm))
    simp only [coindSummand_apply, compactInductionOfSmooth_apply, dite_eq_right hn, map_zero]

/-- The image of each smooth coefficient vector belongs to the range of the lift. -/
theorem IntertwiningMap.mem_range_compactInductionLift
    (f : IntertwiningMap τ (ρ.comp H.subtype)) (hH : IsOpen (H : Set G)) {w : W}
    (hw : IsOpen (τ.stabilizer w : Set H)) : f w ∈ Set.range (f.compactInductionLift hH) :=
  ⟨compactInductionOfSmooth hH hw, f.compactInductionLift_apply_compactInductionOfSmooth hH hw⟩

/-- Lifting commutes with precomposition by an inducing intertwiner. -/
theorem IntertwiningMap.compactInductionLift_comp_compactInductionMap {U : Type*}
    [AddCommMonoid U] [Module A U] {ρ : Representation A G U}
    (f : IntertwiningMap τ (ρ.comp H.subtype)) (φ : IntertwiningMap σ τ)
    (hH : IsOpen (H : Set G)) :
    (f.comp φ).compactInductionLift hH =
      (f.compactInductionLift hH).comp (compactInductionMap φ) := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  simp only [compactInductionLift_eq_finsum, IntertwiningMap.comp_apply]
  congr 1
  funext q
  exact QuotientGroup.induction_on q fun a ↦ by
    simp only [coindSummand_apply, compactInductionMap_apply_apply, IntertwiningMap.comp_apply]

/-- Every value of a compactly induced vector has open stabilizer in the inducing subgroup. -/
theorem isOpen_stabilizer_compactInduction_apply (v : τ.compactInduction.toSubmodule) (x : G) :
    IsOpen (τ.stabilizer (v.val.val x) : Set H) := by
  let _ : SeparatelyContinuousMul H := H.toSubmonoid.separatelyContinuousMul
  let u := τ.compactInduction.toRepresentation x v
  refine Subgroup.isOpen_mono (H₁ := (τ.compactInduction.toRepresentation.stabilizer u).comap
    H.subtype) (fun g hg ↦ mem_stabilizer.2 ?_)
    ((IsSmooth.isOpen_stabilizer u).preimage continuous_subtypeVal)
  have he := congrArg (fun z : τ.compactInduction.toSubmodule ↦ z.val.val 1)
    (mem_stabilizer.1 hg)
  rw [compactInduction_apply_apply, one_mul] at he
  have hfixed : τ g (u.val.val 1) = u.val.val 1 := by
    rw [← u.val.property g 1, mul_one, he]
  simpa only [u, compactInduction_apply_apply, one_mul] using hfixed

/-- **Compact induction only sees the smooth vectors.** If a subrepresentation `S` of `τ` contains
the smooth vectors of `τ`, then every vector of `c-Ind_H^G τ` comes from `c-Ind_H^G S`, because the
values of a compactly induced function are smooth vectors. -/
theorem compactInductionMap_subtype_surjective {S : Subrepresentation τ}
    (hS : τ.smoothVectors ≤ S) : Function.Surjective (compactInductionMap S.subtype) := by
  intro v
  let w : S.toRepresentation.coindV H.subtype :=
    ⟨fun x ↦ ⟨v.val.val x,
        hS (mem_smoothVectors_iff.2 (isOpen_stabilizer_compactInduction_apply v x))⟩,
      mem_coindV.2 fun h x ↦ Subtype.ext <| by
        rw [Subrepresentation.coe_toRepresentation_apply]
        exact v.val.property h x⟩
  have hw : coindMap H.subtype S.subtype w = v.val := Subtype.ext <| funext fun x ↦ by
    rw [coe_coindMap_apply_apply, Subrepresentation.coe_subtype]
  have hinj : Function.Injective (coindMap H.subtype S.subtype) := fun a b hab ↦
    Subtype.ext <| funext fun x ↦ S.subtype_injective <| by
      rw [← coe_coindMap_apply_apply, hab, coe_coindMap_apply_apply]
  have hv := mem_compactInduction_iff.1 v.property
  have hsupp : coindSupport w = coindSupport v.val := by
    have : support w.val = support v.val.val := by
      ext x
      simp only [mem_support, w, ne_eq, Submodule.mk_eq_zero]
    rw [coindSupport_def, coindSupport_def, this]
  refine ⟨⟨w, mem_compactInduction_iff.2
    ⟨((coindMap H.subtype S.subtype).mem_smoothVectors_apply_iff hinj).1 (hw ▸ hv.1),
      hsupp ▸ hv.2⟩⟩, Subtype.ext <| Subtype.ext <| funext fun x ↦ ?_⟩
  rw [compactInductionMap_apply_apply, Subrepresentation.coe_subtype]

section Range

variable {ρ : Representation A G V} (f : IntertwiningMap τ.compactInduction.toRepresentation ρ)

/-- The image under `f : c-Ind_H^G τ → ρ` of the compact induction of a subrepresentation `S` of `τ`
grows with `S`. -/
theorem IntertwiningMap.range_comp_compactInductionMap_mono {S T : Subrepresentation τ}
    (h : S ≤ T) : (f.comp (compactInductionMap S.subtype)).range ≤
      (f.comp (compactInductionMap T.subtype)).range := by
  rintro _ ⟨v, rfl⟩
  refine ⟨compactInductionMap (S.subtype.codRestrict T fun x ↦ by
    simpa only [Subrepresentation.coe_subtype] using
      Subrepresentation.toSubmodule_le_toSubmodule.2 h x.property) v, ?_⟩
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply]
  congr 1
  exact Subtype.ext (Subtype.ext (funext fun x ↦ by simp))

/-- The compact induction of the zero subrepresentation has zero image under
`f : c-Ind_H^G τ → ρ`. -/
@[simp]
theorem IntertwiningMap.range_comp_compactInductionMap_bot :
    (f.comp (compactInductionMap (⊥ : Subrepresentation τ).subtype)).range = ⊥ := by
  refine (IntertwiningMap.eq_zero_iff_range_eq_bot _).1 (DFunLike.ext _ _ fun v ↦ ?_)
  have hv : v = 0 := Subtype.ext <| Subtype.ext <| funext fun x ↦
    Subtype.ext (Subrepresentation.mem_bot.1 (v.val.val x).property)
  rw [hv, map_zero, map_zero]

/-- The compact induction of the whole representation has the same image under
`f : c-Ind_H^G τ → ρ` as `c-Ind_H^G τ`. -/
@[simp]
theorem IntertwiningMap.range_comp_compactInductionMap_top :
    (f.comp (compactInductionMap (⊤ : Subrepresentation τ).subtype)).range = f.range :=
  SetLike.coe_injective <|
    (compactInductionMap_subtype_surjective (τ := τ) le_top).range_comp f

end Range

-- Keep this rule explicit: the simp lemmas for the action and identity-coset evaluation
-- already simplify the left-hand side.
open Classical in
/-- The translate of the identity-coset vector attached to the value at `q.out⁻¹` agrees with
the original vector on the coset indexed by `q` and vanishes off it. -/
theorem translate_compactInductionOfSmooth_apply (hH : IsOpen (H : Set G))
    (v : τ.compactInduction.toSubmodule) (q : G ⧸ H) (x : G) :
    (τ.compactInduction.toRepresentation q.out
      (compactInductionOfSmooth hH
        (isOpen_stabilizer_compactInduction_apply v q.out⁻¹))).val.val x =
      if q = ((x⁻¹ : G) : G ⧸ H) then v.val.val x else 0 := by
  simp only [compactInduction_apply_apply, compactInductionOfSmooth_apply]
  have hq : q = ((x⁻¹ : G) : G ⧸ H) ↔ x * q.out ∈ H := by
    calc
      q = ((x⁻¹ : G) : G ⧸ H) ↔ (↑(x⁻¹) : G ⧸ H) = ↑q.out := by
        have hout : (q.out : G ⧸ H) = q := Quotient.out_eq q
        rw [hout]
        exact eq_comm
      _ ↔ x * q.out ∈ H := by rw [QuotientGroup.eq, inv_inv]
  by_cases hm : x * q.out ∈ H
  · rw [dite_eq_left hm, ite_eq_left (hq.mpr hm)]
    have hc := v.val.property (⟨x * q.out, hm⟩ : H) q.out⁻¹
    simpa only [Subgroup.subtype_apply, mul_inv_cancel_right] using hc.symm
  · rw [dite_eq_right hm, ite_eq_right (mt hq.mp hm)]

/-- A compactly induced vector is the sum over its coset support of the translates of its
identity-coset vectors. -/
theorem compactInduction_eq_sum_translate_compactInductionOfSmooth (hH : IsOpen (H : Set G))
    (v : τ.compactInduction.toSubmodule) :
    v = ∑ q ∈ (finite_coindSupport_of_isOpen hH v).toFinset,
      τ.compactInduction.toRepresentation q.out
        (compactInductionOfSmooth hH (isOpen_stabilizer_compactInduction_apply v q.out⁻¹)) := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  let ev : τ.compactInduction.toSubmodule →ₗ[A] W :=
    (LinearMap.proj x).comp ((τ.coindV H.subtype).subtype.comp
      τ.compactInduction.toSubmodule.subtype)
  -- Use linear evaluation to move the sum outside the evaluation at `x`.
  change v.val.val x = ev _
  rw [map_sum]
  simp only [ev, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
    translate_compactInductionOfSmooth_apply, Finset.sum_ite_eq', Set.Finite.mem_toFinset]
  by_cases hx : ((x⁻¹ : G) : G ⧸ H) ∈ coindSupport v.val
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    exact not_ne_iff.mp (mt coindSupport_mk_inv_mem_iff.2 hx)

/-- Intertwiners from compact induction along an open subgroup agree if they agree on the
identity-coset vectors of all smooth coefficients. -/
theorem IntertwiningMap.compactInduction_ext (hH : IsOpen (H : Set G))
    {F F' : IntertwiningMap τ.compactInduction.toRepresentation ρ}
    (h : ∀ (w : W) (hw : IsOpen (τ.stabilizer w : Set H)),
      F (compactInductionOfSmooth hH hw) = F' (compactInductionOfSmooth hH hw)) : F = F' := by
  refine DFunLike.ext _ _ fun v ↦ ?_
  rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp only [F.isIntertwining, F'.isIntertwining, h]

/-- The compact induction lift is the unique extension on smooth identity-coset vectors. -/
theorem IntertwiningMap.compactInductionLift_unique
    (f : IntertwiningMap τ (ρ.comp H.subtype)) (hH : IsOpen (H : Set G))
    {F : IntertwiningMap τ.compactInduction.toRepresentation ρ}
    (h : ∀ (w : W) (hw : IsOpen (τ.stabilizer w : Set H)),
      F (compactInductionOfSmooth hH hw) = f w) : F = f.compactInductionLift hH :=
  compactInduction_ext hH fun w hw ↦ (h w hw).trans
    (f.compactInductionLift_apply_compactInductionOfSmooth hH hw).symm

end Representation

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid W] [Module A W] {H : Subgroup G}

/-- Compact induction from an open subgroup of a torsion representation is torsion: each vector is
a finite sum of translates of identity-coset vectors, each killed by an annihilator of its
value. -/
theorem isTorsion_compactInduction (hH : IsOpen (H : Set G)) (τ : Representation A H W)
    (hW : Module.IsTorsion A W) :
    Module.IsTorsion A τ.compactInduction.toSubmodule := by
  classical
  have htop : Submodule.torsion A τ.compactInduction.toSubmodule = ⊤ := by
    refine eq_top_iff.2 fun v _ ↦ ?_
    rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH v]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    obtain ⟨a, ha⟩ := hW (x := v.val.val q.out⁻¹)
    refine (Submodule.mem_torsion_iff _).2 ⟨a, ?_⟩
    rw [Submonoid.smul_def] at ha ⊢
    have hcw : IsOpen (τ.stabilizer ((a : A) • v.val.val q.out⁻¹) : Set H) := by
      rw [ha, stabilizer_zero, Subgroup.coe_top]
      exact isOpen_univ
    rw [← map_smul, compactInductionOfSmooth_smul hH _ _ hcw,
      compactInductionOfSmooth_eq_zero hH hcw ha, map_zero]
  exact fun x ↦ (Submodule.mem_torsion_iff x).1 (htop ▸ Submodule.mem_top)

/-- Compact induction of a representation killed by a set `s` of scalars is killed by `s`, the
action of scalars being pointwise. -/
theorem isTorsionBySet_compactInduction (τ : Representation A H W) {s : Set A}
    (hW : Module.IsTorsionBySet A W s) : Module.IsTorsionBySet A τ.compactInduction.toSubmodule s :=
  fun v a ↦ Subtype.ext (Subtype.ext (funext fun x ↦ hW (x := v.val.val x) (a := a)))

end Representation

namespace TauCeti.SmoothRep

open CategoryTheory
universe u v w
variable {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Compact induction on smooth representations, with postcomposition on morphisms. -/
-- As for `smoothPart`, the object carrier must reduce to the subrepresentation for evaluation.
abbrev cIndFunctor (A : Type u) [Ring A] (H : Subgroup G) :
    SmoothRep.{max v w} A H ⥤ SmoothRep.{max v w} A G where
  obj X := SmoothRep.of (V := X.obj.ρ.compactInduction.toSubmodule)
    X.obj.ρ.compactInduction.toRepresentation
  map f := ObjectProperty.homMk (Rep.ofHom (Representation.compactInductionMap f.hom.hom))
  map_id X := ObjectProperty.hom_ext _ (Rep.hom_ext (by
    ext x g
    simp))
  map_comp f g := ObjectProperty.hom_ext _ (Rep.hom_ext (by
    ext x h
    simp))

/-- The object of the compact induction functor carries the compactly supported coinduced action. -/
@[simp] theorem cIndFunctor_obj (A : Type u) [Ring A] (H : Subgroup G)
    (X : SmoothRep.{max v w} A H) :
    (cIndFunctor A H).obj X = SmoothRep.of (V := X.obj.ρ.compactInduction.toSubmodule)
      X.obj.ρ.compactInduction.toRepresentation := (rfl)

/-- The underlying intertwining map of compact induction is postcomposition by the coefficient
morphism. -/
theorem cIndFunctor_map_hom_hom {A : Type u} [Ring A] {H : Subgroup G}
    {X Y : SmoothRep.{max v w} A H} (f : X ⟶ Y) :
    ((cIndFunctor A H).map f).hom.hom = Representation.compactInductionMap f.hom.hom := (rfl)

/-- Compact induction acts on morphisms by postcomposition. -/
theorem cIndFunctor_map_hom_hom_apply_val_val {A : Type u} [Ring A] {H : Subgroup G}
    {X Y : SmoothRep.{max v w} A H} (f : X ⟶ Y) (x : ((cIndFunctor A H).obj X).obj) (g : G) :
    (((cIndFunctor A H).map f).hom.hom x).val.val g = f.hom.hom (x.val.val g) :=
  Representation.compactInductionMap_apply_apply _ _ _

/-- `G` acts on compact induction by right translation. -/
theorem cIndFunctor_obj_ρ_apply_val_val {A : Type u} [Ring A] {H : Subgroup G}
    (X : SmoothRep.{max v w} A H) (g : G) (f : ((cIndFunctor A H).obj X).obj) (x : G) :
    (((cIndFunctor A H).obj X).obj.ρ g f).val.val x = f.val.val (x * g) :=
  -- by definition, `cIndFunctor A H` sends `X` to `X.obj.ρ.compactInduction`
  Representation.compactInduction_apply_apply (σ := X.obj.ρ) f g x

/-- Two vectors of `c-Ind_H^G σ` are equal if they are equal as functions on `G`. -/
@[ext]
theorem cIndFunctor_obj_ext {A : Type u} [Ring A] {H : Subgroup G} {X : SmoothRep.{max v w} A H}
    {f f' : ((cIndFunctor A H).obj X).obj} (h : ∀ g, f.val.val g = f'.val.val g) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

/-- Compact induction preserves addition of morphisms over a ring. -/
instance additive_cIndFunctor (A : Type u) [Ring A] (H : Subgroup G) :
    (cIndFunctor.{u, v, w} A H).Additive where
  map_add {_ _ f k} := by
    have h : (f + k).hom = f.hom + k.hom := (SmoothRep.ι A H).map_add
    apply (SmoothRep.ι A G).map_injective
    rw [(SmoothRep.ι A G).map_add (f := (cIndFunctor A H).map f) (g := (cIndFunctor A H).map k)]
    apply Rep.hom_ext
    simp only [ObjectProperty.ι_map, Rep.add_hom]
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext g
    simp [h, Rep.add_hom]

/-- Compact induction is linear over a commutative coefficient ring. -/
instance linear_cIndFunctor (A : Type u) [CommRing A] (H : Subgroup G) :
    (cIndFunctor.{u, v, w} A H).Linear A where
  map_smul f r := by
    have h : (r • f).hom = r • f.hom := (SmoothRep.ι A H).map_smul r f
    apply (SmoothRep.ι A G).map_injective
    rw [(SmoothRep.ι A G).map_smul r ((cIndFunctor A H).map f)]
    apply Rep.hom_ext
    simp only [ObjectProperty.ι_map, Rep.smul_hom]
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext g
    simp [h, Rep.smul_hom]

/-- **Compact induction preserves monomorphisms**, since it acts by postcomposition. Here `H` is
any subgroup of any topological group. -/
instance preservesMonomorphisms_cIndFunctor (A : Type u) [Ring A] (H : Subgroup G) :
    (cIndFunctor.{u, v, w} A H).PreservesMonomorphisms where
  preserves f _ := (mono_iff_injective _).2 <|
    Representation.compactInductionMap_injective ((mono_iff_injective f).1 inferInstance)

end TauCeti.SmoothRep
