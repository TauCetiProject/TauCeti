/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Prod
public import TauCeti.Topology.ImplicitAtlas.Shrinking
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Transverse cuts and fiber products of implicit atlases

Moduli spaces of pseudoholomorphic curves with incidence or matching conditions are fiber
products: a pair of curves whose evaluation maps agree, or a curve whose evaluation lies on a
cycle. This file builds the implicit atlas of such a fiber product from implicit atlases of the
factors, in two steps.

**Transverse cuts.** Let `𝒜` be the data and axioms of an implicit atlas on `X`, other than its
local product model (`TauCeti.ImplicitAtlas.Core`). Let `C_I ⊆ X_I` be a subthickening
(`TauCeti.ImplicitAtlas.Core.IsSubthickening`) over a subset `Y ⊆ X`, and let `R_I ⊆ C_I` be open
invariant subsets that may serve as regular loci of the restriction of `𝒜` to the `C_I`
(`TauCeti.ImplicitAtlas.Core.IsRegLocusShrinking`). The restriction and shrinking of `𝒜`
(`TauCeti.ImplicitAtlas.Core.restrictThickening`, `TauCeti.ImplicitAtlas.Core.restrictRegLocus`)
carry every datum and axiom of an implicit atlas on `Y` except the local product model. That
model comes from *joint charts* (`TauCeti.ImplicitAtlas.Core.HasJointCharts`): at every point
`x ∈ Z_IJ ∩ C_J` over `R_I`, a chart `e` of the ambient thickening `X_J` around `x`, with values
in `V × ℝ^n × E_(J \ I)` for `(n : ℤ) = d + m_I`, whose last coordinate is the extra obstruction
`s_(J \ I)` and which cuts out `C_J` on its source as the zero set of its first, *normal*,
coordinate. Imposing the normal coordinate `0` gives a chart of `C_J` with values in
`ℝ^n × E_(J \ I)` whose second coordinate is `s_(J \ I)` (`OpenPartialHomeomorph.subtypeFst`), so
the restriction is an implicit atlas of virtual dimension `d` on `Y`
(`TauCeti.ImplicitAtlas.Core.transverseCut`). The ambient thickenings need not be manifolds
anywhere, and the product model of `𝒜` itself is not used.

**Fiber products.** Let `𝒜₁` and `𝒜₂` be implicit atlases on `X₁` and `X₂`, of virtual dimensions
`d₁` and `d₂`, and let `M` be a space. Compatible maps to `M`
(`TauCeti.ImplicitAtlas.Core.IsCompatibleMap`) are continuous `Γ_I`-invariant maps
`f_I : X₁_I → M` with `f_I ∘ ψ_IJ = f_J` on `Z_IJ`; they induce a map `f : X₁ → M` of the base
(`TauCeti.ImplicitAtlas.Core.baseMap`). For compatible maps
`f` of `𝒜₁` and `g` of `𝒜₂`, the matching fiber products
`X₁_(I₁) ×_M X₂_(I₂) = {(x, y) | f_(I₁) x = g_(I₂) y}` (`TauCeti.ImplicitAtlas.fiberThickening`)
form a subthickening of the product atlas `𝒜₁.prod 𝒜₂`
(`TauCeti.ImplicitAtlas.isSubthickening_fiberThickening`) over the fiber product
`Z = X₁ ×_M X₂` of the bases (`TauCeti.ImplicitAtlas.fiberBase`), with the groups `Γ_(I₁) × Γ_(I₂)`
and obstruction spaces `E_(I₁) ⊕ E_(I₂)` of the product. When `M` is Hausdorff `Z` is closed
(`TauCeti.ImplicitAtlas.isClosed_fiberBase`), hence compact when `X₁` and `X₂` are
(`TauCeti.ImplicitAtlas.compactSpace_fiberBase`). Given open invariant regular parts
`W_I ⊆ X₁_(I₁)^reg ×_M X₂_(I₂)^reg` whose regular zeros cover `Z`, and joint charts with `n`
normal coordinates, for instance `ν_Δ ∘ (f × g)` for normal coordinates `ν_Δ` of the diagonal of
an `n`-manifold `M`, the transverse cut is an implicit atlas of virtual dimension `d₁ + d₂ - n` on
`Z` (`TauCeti.ImplicitAtlas.fiberProd`). The regular charts then have the dimension
`d₁ + d₂ - n + m_I`, and the vanishing of the regular locus where this integer is negative
(`TauCeti.ImplicitAtlas.regLocus_eq_empty_of_neg`) applies to it, not to `d₁ + d₂ - n` alone.

Over a point, such as `M = PUnit`, the matching condition is empty and every product chart of
`𝒜₁.prod 𝒜₂` is a joint chart with no normal coordinates
(`TauCeti.ImplicitAtlas.hasJointCharts_fiberThickening_of_subsingleton`). So the fiber product
over a point exists for every choice of regular loci, with the thickenings, groups, obstruction
spaces and virtual dimension `d₁ + d₂` of the product atlas: it is cut down by no equation.

The fiber product of locally orientable atlases is locally orientable when, at each regular
zero, a joint chart has normal coordinate `ν_Δ ∘ (f_(I₁) × g_(I₂))` for a local normal
coordinate `ν_Δ` of the diagonal (`TauCeti.ImplicitAtlas.IsLocallyOrientable.fiberProd`, in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.FiberProduct`). The inclusion of the
deformation pairs, partial virtual complexes and virtual cochain complexes of a restriction such
as the fiber product into those of the ambient atlas, here the product, is in
`TauCeti.Topology.ImplicitAtlas.DeformationSpace.Restrict`,
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict`,
`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Restrict` and
`TauCeti.Topology.ImplicitAtlas.Trace.Restrict`, and its comparison with the virtual complex of the
product in its own virtual dimension in `TauCeti.Topology.ImplicitAtlas.VirtualComplex.Codimension`
and `TauCeti.Topology.ImplicitAtlas.Trace.Codimension`. The supported Gysin map relating the two
virtual classes is not treated here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases), Definition 6.3.1 (product atlases) and the introduction to Section 5, which names the
  fiber-product property of virtual classes.
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlas

/-! ### Compatible maps and transverse cuts -/

section TransverseCut

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X]

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) {M : Type*} [TopologicalSpace M]

/-- A **compatible map** of an implicit atlas to a space `M`: continuous maps `f_I : X_I → M` on
the thickenings, invariant under `Γ_I` and compatible with the footprint maps,
`f_I ∘ ψ_IJ = f_J` on `Z_IJ`. They induce a map of the base
(`TauCeti.ImplicitAtlas.Core.baseMap`); evaluation maps of moduli spaces of curves are of this
kind. -/
structure IsCompatibleMap (f : ∀ I : Finset A, T I → M) : Prop where
  /-- Each `f_I` is continuous. -/
  continuous : ∀ I : Finset A, Continuous (f I)
  /-- Each `f_I` is invariant under `Γ_I`. -/
  apply_act : ∀ (I : Finset A) (g : (α : I) → Γ α) (x : T I), f I (act I g x) = f I x
  /-- `f_I ∘ ψ_IJ = f_J` on the zero set `Z_IJ`. -/
  apply_footprintMap : ∀ ⦃I J : Finset A⦄ (h : I ⊆ J) (x : kuranishiZeroSet 𝒜.kuranishi I J),
    f I (𝒜.footprintMap h x) = f J x

/-- The map of the base `X ≃ₜ X_∅ → M` induced by maps `f_I : X_I → M` of the thickenings. -/
def baseMap (f : ∀ I : Finset A, T I → M) (y : X) : M :=
  f ∅ (𝒜.baseHomeomorph.symm y)

omit [TopologicalSpace M] in
/-- The base map at a point `y` of the base is `f_∅` at the corresponding point of `X_∅`. -/
theorem baseMap_apply (f : ∀ I : Finset A, T I → M) (y : X) :
    𝒜.baseMap f y = f ∅ (𝒜.baseHomeomorph.symm y) :=
  (rfl)

omit [TopologicalSpace M] in
@[simp]
theorem baseMap_baseHomeomorph (f : ∀ I : Finset A, T I → M) (x : T ∅) :
    𝒜.baseMap f (𝒜.baseHomeomorph x) = f ∅ x := by
  simp [baseMap]

variable {𝒜}

/-- The base map of a compatible map reads the value of `f_J` at a point `x ∈ Z_∅J` at its image
`ψ_∅J(x)` in the base. -/
theorem IsCompatibleMap.baseMap_footprintMap {f : ∀ I : Finset A, T I → M}
    (hf : 𝒜.IsCompatibleMap f) {J : Finset A} (x : kuranishiZeroSet 𝒜.kuranishi ∅ J) :
    𝒜.baseMap f (𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset J) x)) = f J x := by
  rw [baseMap_baseHomeomorph, hf.apply_footprintMap]

/-- The base map of a compatible map is continuous. -/
theorem IsCompatibleMap.continuous_baseMap {f : ∀ I : Finset A, T I → M}
    (hf : 𝒜.IsCompatibleMap f) : Continuous (𝒜.baseMap f) :=
  (hf.continuous ∅).comp 𝒜.baseHomeomorph.symm.continuous

variable (𝒜) in
/-- Constant maps are compatible maps of every implicit atlas. -/
theorem isCompatibleMap_const (c : M) : 𝒜.IsCompatibleMap fun _ _ ↦ c where
  continuous _ := continuous_const
  apply_act _ _ _ := rfl
  apply_footprintMap _ _ _ _ := rfl

variable (𝒜) {C : ∀ I : Finset A, Set (T I)} (hC : 𝒜.IsSubthickening C) {Y : Set X}
  (hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y) {R : ∀ I : Finset A, Set (C I)}
  (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R) (V : Type*) [TopologicalSpace V]
  [Zero V] (d : ℤ)

/-- **Joint charts** cutting a subthickening `C_I ⊆ X_I` out of an implicit atlas transversally,
for regular loci `R_I ⊆ C_I` and virtual dimension `d`: at every point `x ∈ Z_IJ ∩ C_J` lying over
`R_I`, a chart `e` of the ambient thickening `X_J` around `x`, with values in
`V × ℝ^n × E_(J \ I)` for `(n : ℤ) = d + m_I`, such that on the source of `e` a point lies in
`C_J` exactly when its first coordinate is `0`, and the last coordinate is the extra obstruction
`s_(J \ I)`. The first coordinate is the normal coordinate of `C_J`; for a fiber product it is a
normal coordinate of the diagonal composed with the matching maps. The transverse cut
(`TauCeti.ImplicitAtlas.Core.transverseCut`) turns joint charts into the local product model of
the restriction of the atlas to the `C_I`. -/
def HasJointCharts : Prop :=
  ∀ ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).kuranishi I J),
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).footprintMap h x ∈ R I →
      ∃ n : ℕ, (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) ∧
        ∃ e : OpenPartialHomeomorph (T J)
            (V × EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → E α)),
          x.val.val ∈ e.source ∧
            ∀ y ∈ e.source, (y ∈ C J ↔ (e y).1 = 0) ∧
              (e y).2.2 = kuranishiSdiff 𝒜.kuranishi I J y

/-- Unfolding `TauCeti.ImplicitAtlas.Core.HasJointCharts`, so that joint charts can be built and
used outside this file. -/
theorem hasJointCharts_iff : 𝒜.HasJointCharts hC hY hR V d ↔
    ∀ ⦃I J : Finset A⦄ (h : I ⊆ J)
      (x : kuranishiZeroSet ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).kuranishi I J),
      ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).footprintMap h x ∈ R I →
        ∃ n : ℕ, (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) ∧
          ∃ e : OpenPartialHomeomorph (T J)
              (V × EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → E α)),
            x.val.val ∈ e.source ∧
              ∀ y ∈ e.source, (y ∈ C J ↔ (e y).1 = 0) ∧
                (e y).2.2 = kuranishiSdiff 𝒜.kuranishi I J y :=
  Iff.rfl

variable {𝒜 hC hY hR V d}

/-- **The transverse cut of an implicit atlas** along a subthickening `C_I ⊆ X_I` with regular
loci `R_I ⊆ C_I` and joint charts: the restriction of the data and axioms of `𝒜` to the `C_I`
(`TauCeti.ImplicitAtlas.Core.restrictThickening`), with the regular loci replaced by the `R_I`
(`TauCeti.ImplicitAtlas.Core.restrictRegLocus`), is an implicit atlas of virtual dimension `d` on
the subset `Y` of the base corresponding to `C_∅`. Its product model at a point is the joint
chart there with the normal coordinate set to `0`. -/
noncomputable def transverseCut (hJ : 𝒜.HasJointCharts hC hY hR V d) :
    ImplicitAtlas Γ E ρ (fun I ↦ C I) (restrictAct act C hC.act_mem) Y d where
  toCore := (𝒜.restrictThickening hC Y hY).restrictRegLocus hR
  exists_openPartialHomeomorph I J h x hx := by
    obtain ⟨n, hn, e, hxe, he⟩ := hJ h x (by rwa [regLocus_restrictRegLocus] at hx)
    have : Nonempty (C J) := ⟨x.val⟩
    -- Impose the normal coordinate `0`: on the source of `e`, `C_J` is read as `{0} × ℝⁿ × E`.
    let e' := e.subtypeFst (t := {(0 : V)}) fun y hy ↦ (he y hy).1.trans mem_singleton_iff.symm
    refine ⟨n, hn, e'.transHomeomorph (Homeomorph.uniqueProd _ _), ?_, fun y hy ↦ ?_⟩
    · simpa only [e', OpenPartialHomeomorph.transHomeomorph_source,
        OpenPartialHomeomorph.subtypeFst_source, mem_preimage] using hxe
    simp only [e', OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.subtypeFst_source, mem_preimage] at hy
    simp only [e', OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.coe_uniqueProd, OpenPartialHomeomorph.snd_subtypeFst_apply, (he y.val hy).2,
      kuranishi_restrictRegLocus, kuranishiSdiff_restrictThickening]

/-- The data of the transverse cut other than its product charts are the restriction of those of
`𝒜` to the subthickening, with the regular loci `R_I`. -/
@[simp]
theorem toCore_transverseCut (hJ : 𝒜.HasJointCharts hC hY hR V d) :
    (transverseCut hJ).toCore = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR :=
  (rfl)

/-- The regular footprints of the transverse cut lie in the traces on `Y` of those of `𝒜`. -/
theorem footprint_transverseCut_subset (hJ : 𝒜.HasJointCharts hC hY hR V d) (I : Finset A) :
    (transverseCut hJ).footprint I ⊆ Subtype.val ⁻¹' 𝒜.footprint I := by
  rw [← footprint_restrictThickening hC hY, toCore_transverseCut]
  exact footprint_restrictRegLocus_subset hR I

end Core

end TransverseCut

/-! ### Fiber products -/

section FiberThickening

variable {A₁ A₂ : Type*} {T₁ : Finset A₁ → Type*} {T₂ : Finset A₂ → Type*} {M : Type*}

/-- The **matching fiber product** `X₁_(I.toLeft) ×_M X₂_(I.toRight)` of the thickenings of two
implicit atlases over maps `f_I` and `g_I` to `M`: the pairs on which the two maps agree. These
are the thickenings of the fiber-product atlas (`TauCeti.ImplicitAtlas.fiberProd`). -/
def fiberThickening (f : ∀ I : Finset A₁, T₁ I → M) (g : ∀ I : Finset A₂, T₂ I → M)
    (I : Finset (A₁ ⊕ A₂)) : Set (T₁ I.toLeft × T₂ I.toRight) :=
  {p | f I.toLeft p.1 = g I.toRight p.2}

@[simp]
theorem mem_fiberThickening {f : ∀ I : Finset A₁, T₁ I → M} {g : ∀ I : Finset A₂, T₂ I → M}
    {I : Finset (A₁ ⊕ A₂)} {p : T₁ I.toLeft × T₂ I.toRight} :
    p ∈ fiberThickening f g I ↔ f I.toLeft p.1 = g I.toRight p.2 :=
  Iff.rfl

end FiberThickening

section FiberProduct

universe u v

variable {A₁ A₂ : Type*} [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁]
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂]
  {M : Type*} [TopologicalSpace M]

section Core

variable (𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂)

/-- The **fiber product** `X₁ ×_M X₂` of the bases of two implicit atlases over the maps
`X₁ → M` and `X₂ → M` induced by maps `f_I` and `g_I` of their thickenings
(`TauCeti.ImplicitAtlas.Core.baseMap`). It is the base of the fiber-product atlas
(`TauCeti.ImplicitAtlas.fiberProd`). -/
def fiberBase (f : ∀ I : Finset A₁, T₁ I → M) (g : ∀ I : Finset A₂, T₂ I → M) : Set (X₁ × X₂) :=
  {p | 𝒜₁.baseMap f p.1 = 𝒜₂.baseMap g p.2}

omit [TopologicalSpace M] in
@[simp]
theorem mem_fiberBase {f : ∀ I : Finset A₁, T₁ I → M} {g : ∀ I : Finset A₂, T₂ I → M}
    {p : X₁ × X₂} : p ∈ fiberBase 𝒜₁ 𝒜₂ f g ↔ 𝒜₁.baseMap f p.1 = 𝒜₂.baseMap g p.2 :=
  Iff.rfl

variable {𝒜₁ 𝒜₂} {f : ∀ I : Finset A₁, T₁ I → M} {g : ∀ I : Finset A₂, T₂ I → M}

/-- The fiber product of the bases over continuous maps to a Hausdorff space is closed. -/
theorem isClosed_fiberBase [T2Space M] (hf : 𝒜₁.IsCompatibleMap f) (hg : 𝒜₂.IsCompatibleMap g) :
    IsClosed (fiberBase 𝒜₁ 𝒜₂ f g) :=
  isClosed_eq (hf.continuous_baseMap.comp continuous_fst)
    (hg.continuous_baseMap.comp continuous_snd)

/-- The fiber product of compact bases over continuous maps to a Hausdorff space is compact. -/
theorem compactSpace_fiberBase [T2Space M] [CompactSpace X₁] [CompactSpace X₂]
    (hf : 𝒜₁.IsCompatibleMap f) (hg : 𝒜₂.IsCompatibleMap g) :
    CompactSpace (fiberBase 𝒜₁ 𝒜₂ f g) :=
  isCompact_iff_compactSpace.1 (isClosed_fiberBase hf hg).isCompact

/-- The matching fiber products of the thickenings form a subthickening of the product atlas:
they are invariant, since the maps are, and `ψ_IJ⁻¹(X₁_(I₁) ×_M X₂_(I₂)) = Z_IJ ∩
(X₁_(J₁) ×_M X₂_(J₂))`, since the maps are compatible with the footprint maps. -/
theorem isSubthickening_fiberThickening (hf : 𝒜₁.IsCompatibleMap f)
    (hg : 𝒜₂.IsCompatibleMap g) : (𝒜₁.prod 𝒜₂).IsSubthickening (fiberThickening f g) where
  act_mem I γ p hp := by
    rw [mem_fiberThickening, prodAct_apply]
    exact (hf.apply_act _ _ _).trans (hp.trans (hg.apply_act _ _ _).symm)
  footprintMap_mem_iff I J h p := by
    rw [Core.footprintMap_prod, mem_fiberThickening, mem_fiberThickening, hf.apply_footprintMap,
      hg.apply_footprintMap]

omit [TopologicalSpace M] in
/-- The matching fiber product at `I = ∅` corresponds to the fiber product of the bases. -/
theorem fiberThickening_empty :
    fiberThickening f g ∅ = (𝒜₁.prod 𝒜₂).baseHomeomorph ⁻¹' fiberBase 𝒜₁ 𝒜₂ f g := by
  ext p
  have hp : (𝒜₁.prod 𝒜₂).baseHomeomorph p = (𝒜₁.baseHomeomorph p.1, 𝒜₂.baseHomeomorph p.2) := by
    rw [Core.baseHomeomorph_prod]
    exact congrFun (Homeomorph.coe_prodCongr _ _) p
  rw [mem_fiberThickening, mem_preimage, mem_fiberBase, hp]
  -- `Finset.toLeft ∅` and `Finset.toRight ∅` are `∅` by definition.
  exact Iff.of_eq (congrArg₂ (· = ·) (Core.baseMap_baseHomeomorph 𝒜₁ f p.1).symm
    (Core.baseMap_baseHomeomorph 𝒜₂ g p.2).symm)

end Core

variable {f : ∀ I : Finset A₁, T₁ I → M} {g : ∀ I : Finset A₂, T₂ I → M}
  {W : ∀ I : Finset (A₁ ⊕ A₂), Set (fiberThickening f g I)} {d₁ d₂ : ℤ}

/-- **The fiber product of two implicit atlases.** Let `𝒜₁` and `𝒜₂` be
implicit atlases of virtual dimensions `d₁` and `d₂` on `X₁` and `X₂`, with compatible maps `f`
and `g` to `M`. Over the fiber product `X₁ ×_M X₂` of the bases, the matching fiber products
`X₁_(I₁) ×_M X₂_(I₂)` of the thickenings, with the groups `Γ_(I₁) × Γ_(I₂)`, the obstruction spaces
`E_(I₁) ⊕ E_(I₂)` and the Kuranishi and footprint maps of the product atlas `𝒜₁.prod 𝒜₂`, form an
implicit atlas of virtual dimension `d₁ + d₂ - n`. Its regular loci are open invariant subsets
`W_I` of the regular loci of the product (with `ψ_IJ⁻¹(W_I) ⊆ W_J` and covering regular
footprints), and its product model comes from joint charts of the product thickenings with `n`
normal coordinates of the matching condition, as for a transverse intersection with the diagonal
of an `n`-manifold `M`. The factors are implicit atlases, not only their data
(`TauCeti.ImplicitAtlas.Core`), so that `d₁ + d₂` is the virtual dimension of the product atlas
`𝒜₁.prod 𝒜₂`, whose thickenings the joint charts chart. -/
noncomputable def fiberProd (𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d₁)
    (𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d₂) (hf : 𝒜₁.toCore.IsCompatibleMap f)
    (hg : 𝒜₂.toCore.IsCompatibleMap g)
    (hW : ((𝒜₁.toCore.prod 𝒜₂.toCore).restrictThickening (isSubthickening_fiberThickening hf hg)
      (fiberBase 𝒜₁.toCore 𝒜₂.toCore f g) fiberThickening_empty).IsRegLocusShrinking W)
    (n : ℕ) (hJ : (𝒜₁.toCore.prod 𝒜₂.toCore).HasJointCharts
      (isSubthickening_fiberThickening hf hg) fiberThickening_empty hW
      (EuclideanSpace ℝ (Fin n)) (d₁ + d₂ - n)) :
    ImplicitAtlas (Sum.elim Γ₁ Γ₂) (Sum.elim E₁ E₂) (sumElimRep ρ₁ ρ₂)
      (fun I ↦ fiberThickening f g I)
      (restrictAct (prodAct act₁ act₂) (fiberThickening f g)
        (isSubthickening_fiberThickening hf hg).act_mem)
      (fiberBase 𝒜₁.toCore 𝒜₂.toCore f g) (d₁ + d₂ - n) :=
  Core.transverseCut hJ

/-- The data of the fiber-product atlas other than its product charts are the restriction of those
of the product atlas to the matching fiber products, with the regular loci `W_I`. -/
@[simp]
theorem toCore_fiberProd (𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d₁)
    (𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d₂) (hf : 𝒜₁.toCore.IsCompatibleMap f)
    (hg : 𝒜₂.toCore.IsCompatibleMap g)
    (hW : ((𝒜₁.toCore.prod 𝒜₂.toCore).restrictThickening (isSubthickening_fiberThickening hf hg)
      (fiberBase 𝒜₁.toCore 𝒜₂.toCore f g) fiberThickening_empty).IsRegLocusShrinking W)
    (n : ℕ) (hJ : (𝒜₁.toCore.prod 𝒜₂.toCore).HasJointCharts
      (isSubthickening_fiberThickening hf hg) fiberThickening_empty hW
      (EuclideanSpace ℝ (Fin n)) (d₁ + d₂ - n)) :
    (fiberProd 𝒜₁ 𝒜₂ hf hg hW n hJ).toCore =
      ((𝒜₁.toCore.prod 𝒜₂.toCore).restrictThickening (isSubthickening_fiberThickening hf hg)
        (fiberBase 𝒜₁.toCore 𝒜₂.toCore f g) fiberThickening_empty).restrictRegLocus hW :=
  (rfl)

/-- **Fiber products over a point.** When `M` has at most one point, the matching condition is
empty, and the product charts of `𝒜₁.prod 𝒜₂` at the points over any regular loci `W_I` of the
fiber product are joint charts with no normal coordinates. So the fiber product over a point
(`TauCeti.ImplicitAtlas.fiberProd` with `n = 0`) exists, of virtual dimension `d₁ + d₂ - 0`. -/
theorem hasJointCharts_fiberThickening_of_subsingleton [Subsingleton M]
    (𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d₁) (𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d₂)
    (hf : 𝒜₁.toCore.IsCompatibleMap f) (hg : 𝒜₂.toCore.IsCompatibleMap g)
    (hW : ((𝒜₁.toCore.prod 𝒜₂.toCore).restrictThickening (isSubthickening_fiberThickening hf hg)
      (fiberBase 𝒜₁.toCore 𝒜₂.toCore f g) fiberThickening_empty).IsRegLocusShrinking W) :
    (𝒜₁.toCore.prod 𝒜₂.toCore).HasJointCharts (isSubthickening_fiberThickening hf hg)
      fiberThickening_empty hW (EuclideanSpace ℝ (Fin 0)) (d₁ + d₂ - (0 : ℕ)) := by
  intro I J h x hx
  -- The ambient point of `x` lies in the zero set `Z_IJ` of the product, over its regular locus.
  have hz : x.val.val ∈ kuranishiZeroSet (𝒜₁.toCore.prod 𝒜₂.toCore).kuranishi I J :=
    (Core.mem_kuranishiZeroSet_restrictThickening _ _).1
      ((Core.mem_kuranishiZeroSet_restrictRegLocus hW).1 x.property)
  have hreg : (𝒜₁.toCore.prod 𝒜₂.toCore).footprintMap h ⟨x.val.val, hz⟩ ∈
      (𝒜₁.toCore.prod 𝒜₂.toCore).regLocus I := by
    simpa using hW.subset_regLocus I hx
  have key := (𝒜₁.prod 𝒜₂).exists_openPartialHomeomorph
  rw [toCore_prod] at key
  obtain ⟨n, hn, e, hxe, he⟩ := key h ⟨x.val.val, hz⟩ hreg
  -- Prepend the single point of `ℝ⁰` as the normal coordinate.
  let F := (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0))
    (EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → Sum.elim E₁ E₂ α))).symm
  refine ⟨n, by rw [hn]; push_cast; ring, e.transHomeomorph F, hxe, fun y hy ↦ ⟨?_, ?_⟩⟩
  · exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · -- The second coordinate of `F z` is `z`, since `F` inverts the projection `uniqueProd`.
    have hF := (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) _).apply_symm_apply (e y)
    rw [Homeomorph.coe_uniqueProd] at hF
    simpa only [F, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply, hF,
      Core.kuranishi_prod] using he y hy

end FiberProduct

end TauCeti.ImplicitAtlas
