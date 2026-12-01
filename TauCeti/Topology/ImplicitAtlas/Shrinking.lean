/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Shrinkings of implicit atlases

A *shrinking* of an implicit atlas `𝒜` on `X` (Pardon, Section 5.2) keeps its index set, isotropy
groups and obstruction spaces and replaces its thickenings `X_I` and regular loci `X_I^reg` by
open subsets. Shrinkings appear whenever two atlases are compared: refinements and common
refinements pass through atlases whose charts have been cut down, and Pardon shows that the virtual
class does not change under them. This file constructs the two kinds of shrinking and shows that
they preserve local orientability.

* **Shrinking the thickenings** (`TauCeti.ImplicitAtlas.restrictThickening`). Let `O_I ⊆ X_I` be
  open `Γ_I`-invariant subsets with `ψ_IJ⁻¹(O_I) = Z_IJ ∩ O_J`, that is, an open subthickening
  (`TauCeti.ImplicitAtlas.Core.IsSubthickening`), and let `Y ⊆ X` correspond to `O_∅` under
  `X_∅ ≃ₜ X`. The restrictions of the data of `𝒜` to the `O_I` form an implicit atlas of the same
  virtual dimension on `Y`: the data and the axioms other than the product model restrict to any
  subthickening (`TauCeti.ImplicitAtlas.Core.restrictThickening`), and because the `O_I` are open,
  the product charts of `𝒜` restrict to product charts of the `O_I`. Its regular footprints are
  the traces on `Y` of those of `𝒜`
  (`TauCeti.ImplicitAtlas.Core.footprint_restrictThickening`). Taking `Y = X`, so `O_∅ = X_∅`,
  shrinks the charts of an atlas on a fixed base. The compatibility then forces `O_J` to contain
  the zero set `Z_∅J`, since `ψ_∅J⁻¹(X_∅) = Z_∅J`. In the atlas `s(x) = xᵐ` on a point,
  shrinking the thickening `ℝ` to `(-1, 1)` is such a shrinking, while shrinking it to `(1, 2)`
  removes the only zero `0` and forces `O_∅ = ∅`: it restricts the atlas to the empty base, and
  on the point itself the regular footprints would no longer cover. Other choices of `Y` restrict
  an atlas to an open subset of its base, such as a union of connected components.
* **Shrinking the regular loci** (`TauCeti.ImplicitAtlas.restrictRegLocus`). Open
  `Γ_I`-invariant subsets `R_I ⊆ X_I^reg` with `ψ_IJ⁻¹(R_I) ⊆ R_J` whose footprints
  `ψ_∅I(R_I ∩ Z_∅I)` still cover `X` (`TauCeti.ImplicitAtlas.Core.IsRegLocusShrinking`) can
  replace the regular loci: every axiom involving the regular locus only asks for points over it,
  and these are among the points over `X_I^reg`.
* **Atlases with boundary** (`TauCeti.ImplicitAtlasWithBoundary.restrictThickening`,
  `TauCeti.ImplicitAtlasWithBoundary.restrictRegLocus`). Both shrinkings apply to implicit atlases
  with boundary. Shrinking the thickenings gives boundaries `∂X_I ∩ O_I` over the boundary
  `∂X ∩ Y` of the base, and the half-space charts restrict to the `O_J` as well.
* **Local orientability** (`TauCeti.ImplicitAtlas.IsLocallyOrientable.restrictThickening`,
  `TauCeti.ImplicitAtlas.IsLocallyOrientable.restrictRegLocus`). Local orientability is a
  condition at each regular zero `x` of each thickening: every element of `Γ_I` fixing `x` acts on
  the local orientation line `Hₙ(X_I, X_I ∖ {x}; ℤ)` by the sign of its determinant on `E_I`. A
  shrinking of the regular loci only removes regular zeros. For a shrinking of the thickenings,
  the inclusion `O_I → X_I` is an open embedding, so it identifies the local homology of `O_I` at
  `x` with that of `X_I` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`), compatibly with the
  action of the stabilizer.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definitions 3.1.1 (implicit
  atlases), 3.2.1 (implicit atlases with boundary) and 4.1.2 (local orientability), and
  Section 5.2 (shrinkings, Lemmas 5.2.2 and 5.2.3).
-/

public section

open CategoryTheory Set Topology

universe w

namespace TauCeti.ImplicitAtlas

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}

/-! ### Shrinking the thickenings -/

section Thickening

variable (𝒜 : ImplicitAtlas Γ E ρ T act X d) {O : ∀ I : Finset A, Set (T I)}
  (hO : 𝒜.toCore.IsSubthickening O) (hO' : ∀ I, IsOpen (O I)) (Y : Set X)
  (hY : O ∅ = 𝒜.baseHomeomorph ⁻¹' Y)

/-- **The shrinking of an implicit atlas to open subthickenings** (Pardon, Section 5.2). Open
`Γ_I`-invariant subsets `O_I ⊆ X_I` with `ψ_IJ⁻¹(O_I) = Z_IJ ∩ O_J`, with the restricted actions,
Kuranishi maps, regular loci and footprint maps (`TauCeti.ImplicitAtlas.Core.restrictThickening`),
form an implicit atlas of the same virtual dimension on the subset `Y` of the base corresponding
to `O_∅`. Its product charts are the restrictions of those of `𝒜` to the open sets `O_J`. -/
noncomputable def restrictThickening :
    ImplicitAtlas Γ E ρ (fun I ↦ O I) (restrictAct act O hO.act_mem) Y d where
  toCore := 𝒜.toCore.restrictThickening hO Y hY
  exists_openPartialHomeomorph I J h x hx := by
    simp only [Core.regLocus_restrictThickening, mem_preimage,
      Core.coe_footprintMap_restrictThickening] at hx
    obtain ⟨n, hn, e, hxe, he⟩ := 𝒜.exists_openPartialHomeomorph h _ hx
    refine ⟨n, hn, e.subtypeRestr (s := ⟨O J, hO' J⟩) ⟨x.val⟩,
      by rwa [OpenPartialHomeomorph.subtypeRestr_source], fun y hy ↦ ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
    rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, he _ hy,
      Core.kuranishiSdiff_restrictThickening]

/-- The data of the shrinking other than its product charts are the restrictions of those of `𝒜`
(`TauCeti.ImplicitAtlas.Core.restrictThickening`); for instance its regular footprints are the
traces on `Y` of those of `𝒜` (`TauCeti.ImplicitAtlas.Core.footprint_restrictThickening`). -/
@[simp]
theorem toCore_restrictThickening :
    (𝒜.restrictThickening hO hO' Y hY).toCore = 𝒜.toCore.restrictThickening hO Y hY :=
  (rfl)

end Thickening

/-! ### Shrinking the regular loci -/

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- A **shrinking of the regular loci** of an implicit atlas: open `Γ_I`-invariant subsets
`R_I ⊆ X_I^reg` with `ψ_IJ⁻¹(R_I) ⊆ R_J` for all `I ⊆ J`, whose footprints `ψ_∅I(R_I ∩ Z_∅I)`
still cover the base. They can replace the regular loci
(`TauCeti.ImplicitAtlas.Core.restrictRegLocus`). -/
structure IsRegLocusShrinking (R : ∀ I : Finset A, Set (T I)) : Prop where
  /-- Each `R_I` is open in `X_I`. -/
  isOpen : ∀ I : Finset A, IsOpen (R I)
  /-- Each `R_I` lies in the regular locus `X_I^reg`. -/
  subset_regLocus : ∀ I : Finset A, R I ⊆ 𝒜.regLocus I
  /-- Each `R_I` is invariant under `Γ_I`. -/
  act_mem : ∀ (I : Finset A) (g : (α : I) → Γ α) (x : T I), x ∈ R I → act I g x ∈ R I
  /-- `ψ_IJ⁻¹(R_I) ⊆ R_J`. -/
  mem_of_footprintMap_mem : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J), 𝒜.footprintMap h x ∈ R I → x.val ∈ R J
  /-- The footprints `ψ_∅I(R_I ∩ Z_∅I)` cover the base. -/
  exists_footprintMap_eq : ∀ y : X, ∃ (I : Finset A) (x : kuranishiZeroSet 𝒜.kuranishi ∅ I),
    x.val ∈ R I ∧ 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) x) = y

variable {𝒜} {R : ∀ I : Finset A, Set (T I)}

/-- **The shrinking of the regular loci of an implicit atlas.** The data of `𝒜` with the regular
loci `X_I^reg` replaced by open invariant subsets `R_I` with `ψ_IJ⁻¹(R_I) ⊆ R_J` whose footprints
cover the base. -/
def restrictRegLocus (hR : 𝒜.IsRegLocusShrinking R) : ImplicitAtlas.Core Γ E ρ T act X where
  __ := 𝒜
  regLocus := R
  isOpen_regLocus := hR.isOpen
  act_mem_regLocus := hR.act_mem
  mem_regLocus_of_footprintMap_mem := hR.mem_of_footprintMap_mem
  eq_one_of_act_eq _ _ h x hx := 𝒜.eq_one_of_act_eq h x (hR.subset_regLocus _ hx)
  exists_footprintMap_eq := hR.exists_footprintMap_eq

variable (hR : 𝒜.IsRegLocusShrinking R)

/-- The regular loci of the shrinking are the `R_I`. -/
@[simp]
theorem regLocus_restrictRegLocus (I : Finset A) : (𝒜.restrictRegLocus hR).regLocus I = R I :=
  (rfl)

/-- The Kuranishi maps of the shrinking are those of `𝒜`. -/
@[simp]
theorem kuranishi_restrictRegLocus : (𝒜.restrictRegLocus hR).kuranishi = 𝒜.kuranishi :=
  (rfl)

/-- The zero sets of the shrinking are those of `𝒜`. -/
theorem mem_kuranishiZeroSet_restrictRegLocus {I J : Finset A} {x : T J} :
    x ∈ kuranishiZeroSet (𝒜.restrictRegLocus hR).kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜.kuranishi I J :=
  Iff.rfl

/-- The footprint maps of the shrinking are those of `𝒜`. -/
@[simp]
theorem footprintMap_restrictRegLocus {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet (𝒜.restrictRegLocus hR).kuranishi I J) :
    (𝒜.restrictRegLocus hR).footprintMap h x =
      𝒜.footprintMap h ⟨x.val, (mem_kuranishiZeroSet_restrictRegLocus hR).1 x.property⟩ :=
  (rfl)

/-- The base identification of the shrinking is that of `𝒜`. -/
@[simp]
theorem baseHomeomorph_restrictRegLocus :
    (𝒜.restrictRegLocus hR).baseHomeomorph = 𝒜.baseHomeomorph :=
  (rfl)

/-- The regular footprints of the shrinking lie in those of `𝒜`. -/
theorem footprint_restrictRegLocus_subset (I : Finset A) :
    (𝒜.restrictRegLocus hR).footprint I ⊆ 𝒜.footprint I := fun _ hy ↦ by
  obtain ⟨x, hx, rfl⟩ := (mem_footprint _).1 hy
  exact (mem_footprint _).2 ⟨⟨x.val, x.property⟩, hR.subset_regLocus I hx, rfl⟩

end Core

variable {R : ∀ I : Finset A, Set (T I)}

/-- **The shrinking of the regular loci of an implicit atlas** (Pardon, Section 5.2). The data of
`𝒜` with the regular loci replaced by open invariant subsets `R_I ⊆ X_I^reg` with
`ψ_IJ⁻¹(R_I) ⊆ R_J` whose footprints cover the base form an implicit atlas of the same virtual
dimension: its product charts are those of `𝒜`. -/
def restrictRegLocus (𝒜 : ImplicitAtlas Γ E ρ T act X d) (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    ImplicitAtlas Γ E ρ T act X d where
  toCore := 𝒜.toCore.restrictRegLocus hR
  exists_openPartialHomeomorph _ _ h x hx :=
    𝒜.exists_openPartialHomeomorph h x (hR.subset_regLocus _ hx)

/-- The data of the shrinking other than its product charts are those of
`TauCeti.ImplicitAtlas.Core.restrictRegLocus`. -/
@[simp]
theorem toCore_restrictRegLocus (𝒜 : ImplicitAtlas Γ E ρ T act X d)
    (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    (𝒜.restrictRegLocus hR).toCore = 𝒜.toCore.restrictRegLocus hR :=
  (rfl)

/-! ### Local orientability -/

variable {𝒜 : ImplicitAtlas Γ E ρ T act X d}

/-- **Local orientability of shrinkings of the regular loci.** Shrinking the regular loci of a
locally orientable implicit atlas keeps it locally orientable (Pardon, Lemma 5.2.3): it only
removes regular zeros. -/
theorem IsLocallyOrientable.restrictRegLocus (h : 𝒜.IsLocallyOrientable)
    (hR : 𝒜.toCore.IsRegLocusShrinking R) : (𝒜.restrictRegLocus hR).IsLocallyOrientable :=
  isLocallyOrientable_iff.2 fun _ _ hx hx₀ _ hg _ hn ↦
    h.localHomologyMap_eq (hR.subset_regLocus _ hx)
      ((Core.mem_kuranishiZeroSet_restrictRegLocus hR).1 hx₀) hg hn

/-- **Local orientability of shrinkings of the thickenings.** Shrinking the thickenings of a
locally orientable implicit atlas to open subthickenings keeps it locally orientable (Pardon,
Lemma 5.2.3): the inclusion `O_I → X_I` is an open embedding, which identifies the local homology
of `O_I` at a point with that of `X_I`, compatibly with the action of the stabilizer. -/
theorem IsLocallyOrientable.restrictThickening (h : 𝒜.IsLocallyOrientable)
    {O : ∀ I : Finset A, Set (T I)} (hO : 𝒜.toCore.IsSubthickening O) (hO' : ∀ I, IsOpen (O I))
    (Y : Set X) (hY : O ∅ = 𝒜.baseHomeomorph ⁻¹' Y) :
    (𝒜.restrictThickening hO hO' Y hY).IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 fun I x hx hx₀ g hg n hn ↦ ?_
  rw [toCore_restrictThickening, Core.regLocus_restrictThickening, mem_preimage] at hx
  rw [toCore_restrictThickening, Core.mem_kuranishiZeroSet_restrictThickening] at hx₀
  have hgx : act I g x = x := by simpa using congrArg Subtype.val hg
  -- The inclusion `ι : O_I → X_I` identifies the local homology groups at `x`, and it intertwines
  -- the actions of `g` on `O_I` and on `X_I`.
  have hι := (hO' I).isOpenEmbedding_subtypeVal
  let φ := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ)) hι x n
  have hcomm : (⟨Subtype.val, continuous_subtypeVal⟩ : C(O I, T I)).comp
      (restrictAct act O hO.act_mem I g : C(O I, O I)) =
      (act I g : C(T I, T I)).comp ⟨Subtype.val, continuous_subtypeVal⟩ :=
    ContinuousMap.ext fun _ ↦ coe_restrictAct_apply _ _
  refine (cancel_mono φ.hom).1 ?_
  rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp,
    localHomologyMap_congr _ hcomm,
    ← localHomologyMap_comp (h' := act_preimage_singleton_subset hgx),
    h.localHomologyMap_eq hx hx₀ hgx hn,
    Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

end TauCeti.ImplicitAtlas

/-! ### Shrinking atlases with boundary -/

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) {O : ∀ I : Finset A, Set (T I)}
  (hO : 𝒜.toCore.IsSubthickening O) (hO' : ∀ I, IsOpen (O I)) (Y : Set X)
  (hY : O ∅ = 𝒜.baseHomeomorph ⁻¹' Y)

/-- **The shrinking of an implicit atlas with boundary to open subthickenings.** Open
`Γ_I`-invariant subsets `O_I ⊆ X_I` with `ψ_IJ⁻¹(O_I) = Z_IJ ∩ O_J`, with the restricted actions,
Kuranishi maps, regular loci and footprint maps (`TauCeti.ImplicitAtlas.Core.restrictThickening`)
and the boundaries `∂X_I ∩ O_I`, form an implicit atlas with boundary of the same virtual dimension
on the subset `Y` of the base corresponding to `O_∅`, with boundary `∂X ∩ Y`. Its product charts,
on either side of the boundary, are the restrictions of those of `𝒜` to the open sets `O_J`. -/
noncomputable def restrictThickening :
    ImplicitAtlasWithBoundary Γ E ρ (fun I ↦ O I) (restrictAct act O hO.act_mem) Y
      (Subtype.val ⁻¹' bd) d where
  toCore := 𝒜.toCore.restrictThickening hO Y hY
  boundary I := Subtype.val ⁻¹' 𝒜.boundary I
  isClosed_boundary I := (𝒜.isClosed_boundary I).preimage continuous_subtypeVal
  act_mem_boundary I g x hx := by
    simpa only [mem_preimage, coe_restrictAct_apply] using 𝒜.act_mem_boundary I g x hx
  boundary_empty := by
    ext x
    simp only [mem_preimage, Core.coe_baseHomeomorph_restrictThickening, 𝒜.boundary_empty]
  footprintMap_mem_boundary_iff _ _ h x := by
    rw [mem_preimage, Core.coe_footprintMap_restrictThickening]
    exact 𝒜.footprintMap_mem_boundary_iff h _
  exists_openPartialHomeomorph I J h x hx := by
    simp only [Core.regLocus_restrictThickening, mem_preimage,
      Core.coe_footprintMap_restrictThickening] at hx
    -- The charts of `𝒜` restrict to the open subsets `O_J`.
    rcases 𝒜.exists_openPartialHomeomorph h _ hx with
      ⟨n, hn, e, hxe, hdisj, he⟩ | ⟨n, hn, e, hxe, hbd, he⟩
    · refine Or.inl ⟨n, hn, e.subtypeRestr (s := ⟨O J, hO' J⟩) ⟨x.val⟩,
        by rwa [OpenPartialHomeomorph.subtypeRestr_source], ?_, fun y hy ↦ ?_⟩
      · rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact disjoint_left.2 fun y hy ↦ disjoint_left.1 hdisj hy
      · rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
        rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, he _ hy,
          Core.kuranishiSdiff_restrictThickening]
    · refine Or.inr ⟨n, hn, e.subtypeRestr (s := ⟨O J, hO' J⟩) ⟨x.val⟩,
        by rwa [OpenPartialHomeomorph.subtypeRestr_source], fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
        rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
        exact hbd _ hy
      · rw [OpenPartialHomeomorph.subtypeRestr_source] at hy
        rw [OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply, he _ hy,
          Core.kuranishiSdiff_restrictThickening]

/-- The data of the shrinking other than its boundaries and product charts are the restrictions of
those of `𝒜` (`TauCeti.ImplicitAtlas.Core.restrictThickening`). -/
@[simp]
theorem toCore_restrictThickening :
    (𝒜.restrictThickening hO hO' Y hY).toCore = 𝒜.toCore.restrictThickening hO Y hY :=
  (rfl)

/-- The boundaries of the shrinking are the boundaries of `𝒜` intersected with the `O_I`. -/
@[simp]
theorem boundary_restrictThickening (I : Finset A) :
    (𝒜.restrictThickening hO hO' Y hY).boundary I = Subtype.val ⁻¹' 𝒜.boundary I :=
  (rfl)

variable {R : ∀ I : Finset A, Set (T I)}

/-- **The shrinking of the regular loci of an implicit atlas with boundary.** The data of `𝒜` with
the regular loci replaced by open invariant subsets `R_I ⊆ X_I^reg` with `ψ_IJ⁻¹(R_I) ⊆ R_J` whose
footprints cover the base (`TauCeti.ImplicitAtlas.Core.restrictRegLocus`) form an implicit atlas
with boundary of the same virtual dimension, with the same boundaries and product charts. -/
def restrictRegLocus (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    ImplicitAtlasWithBoundary Γ E ρ T act X bd d where
  toCore := 𝒜.toCore.restrictRegLocus hR
  boundary := 𝒜.boundary
  isClosed_boundary := 𝒜.isClosed_boundary
  act_mem_boundary := 𝒜.act_mem_boundary
  boundary_empty := 𝒜.boundary_empty
  footprintMap_mem_boundary_iff := 𝒜.footprintMap_mem_boundary_iff
  exists_openPartialHomeomorph _ _ h x hx :=
    𝒜.exists_openPartialHomeomorph h x (hR.subset_regLocus _ hx)

/-- The data of the shrinking other than its boundaries and product charts are those of
`TauCeti.ImplicitAtlas.Core.restrictRegLocus`. -/
@[simp]
theorem toCore_restrictRegLocus (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    (𝒜.restrictRegLocus hR).toCore = 𝒜.toCore.restrictRegLocus hR :=
  (rfl)

/-- The boundaries of the shrinking of the regular loci are those of `𝒜`. -/
@[simp]
theorem boundary_restrictRegLocus (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    (𝒜.restrictRegLocus hR).boundary = 𝒜.boundary :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
