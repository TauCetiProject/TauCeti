/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Mackey
public import TauCeti.RepresentationTheory.Induction.Mackey.Topology
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Sections

/-!
# Compactly supported sections over an orbit are compactly induced

Let `H` and `Q` be subgroups of a topological group `G`, `σ` a smooth representation of `H` and
`s : G`. The orbit of `s H` under `Q` is a subset `Z` of `G ⧸ H`, and `H s⁻¹ Q` is its preimage
under `g ↦ g⁻¹ H`. If the orbit map `Q ⧸ (Q ∩ s H s⁻¹) → G ⧸ H` is a topological embedding, then
`t ↦ (q ↦ t (s⁻¹ q))` is an isomorphism of representations of `Q` from the compactly supported
sections `Γ_c(Z, σ)` to the compact induction from `Q ∩ s H s⁻¹` to `Q` of the orbit representation
`y ↦ σ(s⁻¹ y s)` (`Representation.compactCoindSectionsMackeyEquiv`). The subgroup `Q` need not be
open. The hypothesis holds if `G` is locally compact, `H` is closed, `Q` is σ-compact and the orbit
is locally closed (`TauCeti.isEmbedding_mackeyCoset_of_isLocallyClosed_range`).

Now let `G` be locally profinite, and let `U ⊆ W` be open `Q`-stable subsets of `G ⧸ H` that differ
by the orbit of `s H`. The vectors of `c-Ind_H^G σ` supported in `W`, modulo those supported in `U`,
are the sections over the orbit, so they form the same compactly induced representation of `Q`
(`Representation.compactInductionStratumMackeyEquiv`). The isomorphism sends the class of `f` to
`q ↦ f (s⁻¹ q)`, and it is natural in `σ`.

Smoothness of `σ` is needed: for `Q = 1` and `H = G`, the sections over the point `G ⧸ G` are the
smooth vectors of `σ`, while compact induction from `1` to `1` is the whole space.

## Main definitions

* `Representation.compactCoindSectionsMackeyEquiv`: sections over an orbit are compactly induced.
* `Representation.compactInductionStratumMackeyEquiv`: the vectors supported in `W` modulo those
  supported in `U`, if `W \ U` is an orbit.

## Main results

* `Representation.isLocallyConstant_coindMackeyExtend`: extension by zero from a double coset
  preserves local constancy there.
* `Representation.compactInductionStratumMackeyEquiv_mk_apply`: the class of `f` goes to
  `q ↦ f (s⁻¹ q)`.
* `Representation.compactInductionStratumMackeyEquiv_compactInductionMap`: naturality in `σ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5.1–5.2, pp. 459–460, and §5.10–5.14,
  pp. 463–465.
-/

public section

noncomputable section

open Function Set Topology

open TauCeti

namespace Representation

section Sections

variable {A G V : Type*} [Semiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] {H Q : Subgroup G} {σ : Representation A H V} {s : G}
  {Z : SubMulAction Q (G ⧸ H)}

/-- A compactly supported section `t` over the orbit of `s H` gives a vector `q ↦ t (s⁻¹ q)` of
compact induction from the Mackey subgroup. -/
private theorem exists_mk_mem_compactInduction_mackeyRep
    (hZ : (Z : Set (G ⧸ H)) = range (mackeyCoset s H Q))
    (hs : IsInducing (mackeyCoset s H Q)) {t : H.invCosetPreimage (Z : Set (G ⧸ H)) → V}
    (ht : t ∈ σ.compactCoindSections (Z : Set (G ⧸ H))) :
    ∃ hf : (fun q : Q ↦ t ⟨s⁻¹ * q, hZ ▸ inv_mul_mem_invCosetPreimage_range_mackeyCoset s H q⟩) ∈
        (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype,
      (⟨_, hf⟩ : (σ.mackeyRep Q s).coindV _) ∈ (σ.mackeyRep Q s).compactInduction := by
  obtain ⟨ht, hc⟩ := mem_compactCoindSections_iff.1 ht
  obtain ⟨hl, hσ⟩ := mem_coindSections_iff.1 ht
  refine ⟨mem_coindV.2 fun y q ↦ hσ (mackeyToH s H Q y) _ _ (by simp [mul_assoc]),
    mem_compactInduction_iff_isLocallyConstant.2 ⟨hl.comp_continuous (by fun_prop), ?_⟩⟩
  have hc' := Subtype.isCompact_iff.1 hc
  convert (hs.isCompact_preimage_iff (K := Subtype.val '' sectionSupport t)
    (hZ ▸ Subtype.coe_image_subset _ _)).2 hc' using 1
  ext u
  induction u using QuotientGroup.induction_on with | H u =>
  obtain ⟨q, rfl⟩ := inv_surjective u
  have h : mackeyCoset s H Q ((q⁻¹ : Q) : Q ⧸ _) = (((s⁻¹ * q)⁻¹ : G) : G ⧸ H) := by simp
  rw [coindSupport_mk_inv_mem_iff, mem_preimage, h, ← mk_inv_mem_sectionSupport_iff ht]
  constructor
  · exact fun h ↦ ⟨_, h, rfl⟩
  · rintro ⟨x, hx, e⟩
    convert hx
    exact e.symm

/-- For `σ` smooth, the extension by zero of a locally constant covariant function `φ` on `Q` is
locally constant on the double coset `H s⁻¹ Q`, if the orbit map of `s H` is inducing: the map
`(h, q) ↦ h s⁻¹ q` is open, and `(h, q) ↦ σ(h) φ(q)` is locally constant. -/
theorem isLocallyConstant_coindMackeyExtend [IsSmooth σ] (hs : IsInducing (mackeyCoset s H Q))
    {φ : (σ.mackeyRep Q s).coindV ((mackeySubgroup s H Q).subgroupOf Q).subtype}
    (hφ : IsLocallyConstant φ.val) :
    IsLocallyConstant fun x : H.invCosetPreimage (range (mackeyCoset s H Q)) ↦
      (σ.coindMackeyExtend Q s φ).val x := by
  rw [IsLocallyConstant.iff_exists_open]
  rintro ⟨x, hx⟩
  obtain ⟨h, q, rfl⟩ := mem_invCosetPreimage_range_mackeyCoset_iff.1 hx
  obtain ⟨B, hB, hqB, hBφ⟩ := (IsLocallyConstant.iff_exists_open _).1 hφ q
  refine ⟨_, isOpenMap_mul_inv_mul hs _ (((σ.isLocallyConstant_orbit (φ.val q)).isOpen_fiber
    (σ h (φ.val q))).prod hB), ⟨(h, q), ⟨rfl, hqB⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨h', q'⟩, ⟨hh, hq⟩, rfl⟩
  rw [coindMackeyExtend_apply_mul, coindMackeyExtend_apply_mul, hBφ q' hq]
  exact hh

/-- The extension by zero of a vector `φ` of compact induction from the Mackey subgroup, restricted
to the orbit, is a compactly supported section over the orbit. -/
private theorem coindMackeyExtend_mem_compactCoindSections [IsSmooth σ]
    (hZ : (Z : Set (G ⧸ H)) = range (mackeyCoset s H Q))
    (hs : IsInducing (mackeyCoset s H Q)) (φ : (σ.mackeyRep Q s).compactInduction.toSubmodule) :
    (fun x : H.invCosetPreimage (Z : Set (G ⧸ H)) ↦ (σ.coindMackeyExtend Q s φ.val).val x) ∈
      σ.compactCoindSections (Z : Set (G ⧸ H)) := by
  obtain ⟨hl, hc⟩ := mem_compactInduction_iff_isLocallyConstant.1 φ.property
  refine mem_compactCoindSections_iff.2 ⟨mem_coindSections_iff.2 ⟨?_, fun h x y hxy ↦
    (congrArg _ hxy).trans (mem_coindV.1 (σ.coindMackeyExtend Q s φ.val).property h x)⟩, ?_⟩
  · rw [hZ]
    exact isLocallyConstant_coindMackeyExtend hs hl
  · rw [Subtype.isCompact_iff]
    convert hc.image (continuous_mackeyCoset s H Q) using 1
    rw [← coindSupport_coindMackeyExtend, coindSupport_def, sectionSupport_def, image_image]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, ?_⟩, hx, rfl⟩
      by_contra h
      exact hx (coindMackeyExtend_apply_eq_zero _ (hZ ▸ mt Subgroup.mem_invCosetPreimage.2 h))

variable (σ) in
/-- **Compactly supported sections over an orbit are compactly induced.** Let `σ` be a smooth
representation of `H`, and let the orbit map `Q ⧸ (Q ∩ s H s⁻¹) → G ⧸ H` of `s H` be inducing, hence
an embedding, with image `Z`. Then `t ↦ (q ↦ t (s⁻¹ q))` identifies `Γ_c(Z, σ)` with the compact
induction from `Q ∩ s H s⁻¹` to `Q` of the orbit representation. -/
def compactCoindSectionsMackeyEquiv [IsSmooth σ]
    (hZ : (Z : Set (G ⧸ H)) = range (mackeyCoset s H Q)) (hs : IsInducing (mackeyCoset s H Q)) :
    (σ.compactCoindSectionsRep Z).Equiv (σ.mackeyRep Q s).compactInduction.toRepresentation :=
  .mk
    { toFun t := ⟨⟨_, (exists_mk_mem_compactInduction_mackeyRep hZ hs t.property).fst⟩,
        (exists_mk_mem_compactInduction_mackeyRep hZ hs t.property).snd⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun φ := ⟨_, coindMackeyExtend_mem_compactCoindSections hZ hs φ⟩
      left_inv t := Subtype.ext <| funext fun ⟨x, hx⟩ ↦ by
        obtain ⟨h, q, rfl⟩ := mem_invCosetPreimage_range_mackeyCoset_iff.1 (hZ ▸ hx)
        refine (coindMackeyExtend_apply_mul _ h q).trans ?_
        exact ((mem_coindSections_iff.1 (mem_compactCoindSections_iff.1 t.property).1).2 h _ _
          (mul_assoc _ _ _)).symm
      right_inv φ := Subtype.ext <| Subtype.ext <| funext fun q ↦
        (coindMackeyRes_apply _ q).symm.trans
          (congrFun (congrArg Subtype.val (coindMackeyRes_coindMackeyExtend φ.val)) q) }
    fun q ↦ LinearMap.ext fun t ↦ Subtype.ext <| Subtype.ext <| funext fun q' ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        compactInduction_apply_apply, compactCoindSectionsRep_apply]
      exact congrArg t.val (Subtype.ext (mul_assoc _ _ _))

variable [IsSmooth σ] (hZ : (Z : Set (G ⧸ H)) = range (mackeyCoset s H Q))
  (hs : IsInducing (mackeyCoset s H Q))

@[simp]
theorem compactCoindSectionsMackeyEquiv_apply (t : σ.compactCoindSections (Z : Set (G ⧸ H)))
    (q : Q) : (σ.compactCoindSectionsMackeyEquiv hZ hs t).val.val q =
      t.val ⟨s⁻¹ * q, hZ ▸ inv_mul_mem_invCosetPreimage_range_mackeyCoset s H q⟩ := (rfl)

/-- The section attached to `φ` is its extension by zero to `G`. -/
@[simp]
theorem compactCoindSectionsMackeyEquiv_symm_apply
    (φ : (σ.mackeyRep Q s).compactInduction.toSubmodule)
    (x : H.invCosetPreimage (Z : Set (G ⧸ H))) :
    ((σ.compactCoindSectionsMackeyEquiv hZ hs).symm φ).val x =
      (σ.coindMackeyExtend Q s φ.val).val x := (rfl)

end Sections

section Stratum

variable {A G V V' : Type*} [Ring A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V']
  {H Q : Subgroup G} {σ : Representation A H V} [IsSmooth σ] {τ : Representation A H V'}
  [IsSmooth τ] {s : G} {U W : SubMulAction Q (G ⧸ H)}

variable (σ) in
/-- **Two open subsets that differ by an orbit.** Let `U` and `W` be open `Q`-stable subsets of
`G ⧸ H` whose difference `W \ U` is the orbit of `s H`. The vectors of `c-Ind_H^G σ` supported in
`W`, modulo those supported in `U`, are the compact induction from `Q ∩ s H s⁻¹` to `Q` of the orbit
representation `y ↦ σ(s⁻¹ y s)`. -/
def compactInductionStratumMackeyEquiv (hU : IsOpen (U : Set (G ⧸ H)))
    (hW : IsOpen (W : Set (G ⧸ H)))
    (hs : range (mackeyCoset s H Q) = (W : Set (G ⧸ H)) \ U)
    (hs' : IsInducing (mackeyCoset s H Q)) :
    (σ.compactInductionInSubrepOf U W).quotient.Equiv
      (σ.mackeyRep Q s).compactInduction.toRepresentation :=
  (σ.compactInductionStratumRepEquiv (Z := W ⊓ Uᶜ) hU hW (SubMulAction.coe_inf_compl W U)).trans
    (σ.compactCoindSectionsMackeyEquiv ((SubMulAction.coe_inf_compl W U).trans hs.symm) hs')

variable (hU : IsOpen (U : Set (G ⧸ H))) (hW : IsOpen (W : Set (G ⧸ H)))
  (hs : range (mackeyCoset s H Q) = (W : Set (G ⧸ H)) \ U) (hs' : IsInducing (mackeyCoset s H Q))

/-- The class of a vector `f` supported in `W` goes to the function `q ↦ f (s⁻¹ q)`. -/
@[simp]
theorem compactInductionStratumMackeyEquiv_mk_apply (f : σ.compactInductionIn (W : Set (G ⧸ H)))
    (q : Q) :
    (σ.compactInductionStratumMackeyEquiv hU hW hs hs' (Submodule.Quotient.mk f)).val.val q =
      f.val.val.val (s⁻¹ * q) := by
  rw [compactInductionStratumMackeyEquiv, Equiv.trans_apply, compactInductionStratumRepEquiv_mk,
    compactCoindSectionsMackeyEquiv_apply, compactInductionRestrict_apply]

/-- **Naturality in the inducing representation**: an intertwining map `φ : σ → τ` acts on the
stratum through the map of orbit representations given by `φ`. -/
theorem compactInductionStratumMackeyEquiv_compactInductionMap (φ : σ.IntertwiningMap τ)
    (f : σ.compactInductionIn (W : Set (G ⧸ H))) :
    τ.compactInductionStratumMackeyEquiv hU hW hs hs' (Submodule.Quotient.mk
        ⟨compactInductionMap φ f.val, compactInductionMap_mem_compactInductionIn φ f.property⟩) =
      compactInductionMap (φ.res (mackeyToH s H Q))
        (σ.compactInductionStratumMackeyEquiv hU hW hs hs' (Submodule.Quotient.mk f)) := by
  refine Subtype.ext (Subtype.ext (funext fun q ↦ ?_))
  rw [compactInductionStratumMackeyEquiv_mk_apply, compactInductionMap_apply_apply,
    compactInductionMap_apply_apply, compactInductionStratumMackeyEquiv_mk_apply,
    IntertwiningMap.coe_res]

end Stratum

end Representation
