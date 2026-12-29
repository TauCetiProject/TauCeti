/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.DeformationRetract
public import TauCeti.Topology.FiberBundle.Associated.Map

/-!
# Equivariant homotopies of the fibres of associated bundles

Let `P → B` be a principal `G`-bundle. A continuous `G`-equivariant map `f : F → F'` induces the
map `[p, v] ↦ [p, f v]` of the associated bundles `P ×_G F → P ×_G F'`
(`TauCeti.AssociatedBundle.totalSpaceMap`). This file shows that these induced maps are invariant
under equivariant homotopy, so that the associated bundle construction `F ↦ P ×_G F` preserves
equivariant homotopy equivalences.

* **Continuity in a parameter.** A family of equivariant maps `f z`, jointly continuous in the
  parameter `z` and the point, induces a jointly continuous family of maps of associated bundles
  (`TauCeti.AssociatedBundle.continuous_uncurry_totalSpaceMap`). The associated bundle is the open
  quotient of `P × F` by `(p, v) ∼ (p • g, g⁻¹ • v)`, so it suffices to check continuity of
  `(z, p, v) ↦ [p, f z v]`.
* **Equivariant homotopies.** A homotopy `H` from `f₀` to `f₁` through equivariant maps,
  `H (s, g • v) = g • H (s, v)`, induces the homotopy `(s, [p, v]) ↦ [p, H (s, v)]` between the
  induced maps (`TauCeti.AssociatedBundle.totalSpaceMapHomotopy`). A homotopy from a composite
  `g ∘ f` to the identity induces one from the composite of the induced maps to the identity
  (`TauCeti.AssociatedBundle.compTotalSpaceMapHomotopy`).
* **Equivariant homotopy equivalences.** Continuous equivariant maps `f : F → F'` and
  `g : F' → F` whose composites are joined to the identities by equivariant homotopies induce a
  homotopy equivalence `P ×_G F ≃ₕ P ×_G F'`
  (`TauCeti.AssociatedBundle.totalSpaceHomotopyEquiv`). An equivariant deformation retraction
  onto an invariant subspace, a retraction `r : F → A` of the inclusion `i : A → F` with `i ∘ r`
  equivariantly homotopic to the identity, induces the homotopy equivalence
  `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` of associated bundles
  (`TauCeti.AssociatedBundle.totalSpaceHomotopyEquivOfDeformationRetraction`).

For the finite Borel constructions `ETₙ ×_T M` of a torus space this says that the cohomology of
each finite Borel construction is an invariant of equivariant homotopy type. In particular, for an
invariant neighbourhood of the fixed locus that retracts onto it through equivariant maps, each
finite Borel construction has the cohomology of the corresponding finite Borel construction of the
fixed locus (see `TauCeti.AlgebraicTopology.Cohomology.TorusBorel.Homotopy`), the comparison on
which the localization theorem rests.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, §I.8 and §III.1
  (the Borel construction and equivariant homotopy).
* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §2.
-/

public section

noncomputable section

open Bundle ContinuousMap Topology

namespace TauCeti.AssociatedBundle

variable {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F F' : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']

/-- **Continuous families of equivariant maps induce continuous families of bundle maps.** If a
family of equivariant maps `f z : F → F'` is jointly continuous in the parameter `z` and the
point, then so is the family of induced maps `[p, v] ↦ [p, f z v]` of associated bundles. -/
theorem continuous_uncurry_totalSpaceMap {Z : Type*} [TopologicalSpace Z] {f : Z → F →[G] F'}
    (hf : Continuous fun x : Z × F ↦ f x.1 x.2) :
    Continuous fun x : Z × TotalSpace F (AssociatedBundle G P F) ↦
      totalSpaceMap (f x.1) x.2 := by
  -- The source is the open quotient of `Z × (P × F)`, on which the map is `[p, f z v]`.
  rw [((IsOpenQuotientMap.id (X := Z)).prodMap
    (isOpenQuotientMap_totalSpaceMk_mk G P F)).isQuotientMap.continuous_iff]
  have hcomp : (fun x : Z × TotalSpace F (AssociatedBundle G P F) ↦ totalSpaceMap (f x.1) x.2) ∘
      Prod.map id (fun x : TotalSpace G P × F ↦
        (⟨x.1.proj, mk G x.1.snd x.2⟩ : TotalSpace F (AssociatedBundle G P F))) =
      fun x : Z × (TotalSpace G P × F) ↦
        (⟨x.2.1.proj, mk G x.2.1.snd (f x.1 x.2.2)⟩ : TotalSpace F' (AssociatedBundle G P F')) :=
    funext fun x ↦ totalSpaceMap_mk (f x.1) x.2.1.snd x.2.2
  rw [hcomp]
  exact Continuous.totalSpaceMk_associatedBundleMk
    (f := fun x : Z × (TotalSpace G P × F) ↦ x.2.1.proj) (p := fun x ↦ x.2.1.snd)
    continuous_snd.fst
    (hf.comp (continuous_fst.prodMk continuous_snd.snd))

variable (P) in
/-- **Equivariant homotopies induce homotopies of associated bundles.** A homotopy `H` from `f₀`
to `f₁` through `G`-equivariant maps, `H (s, g • v) = g • H (s, v)`, induces the homotopy
`(s, [p, v]) ↦ [p, H (s, v)]` from the map `P ×_G F → P ×_G F'` induced by `f₀` to the one induced
by `f₁`. -/
def totalSpaceMapHomotopy {f₀ f₁ : F →[G] F'} {hf₀ : Continuous f₀} {hf₁ : Continuous f₁}
    (H : Homotopy ⟨f₀, hf₀⟩ ⟨f₁, hf₁⟩)
    (hH : ∀ (s : unitInterval) (g : G) (v : F), H (s, g • v) = g • H (s, v)) :
    Homotopy (⟨totalSpaceMap f₀, continuous_totalSpaceMap f₀ hf₀⟩ :
        C(TotalSpace F (AssociatedBundle G P F), TotalSpace F' (AssociatedBundle G P F')))
      ⟨totalSpaceMap f₁, continuous_totalSpaceMap f₁ hf₁⟩ where
  toFun x := totalSpaceMap (⟨fun v ↦ H (x.1, v), hH x.1⟩ : F →[G] F') x.2
  continuous_toFun := continuous_uncurry_totalSpaceMap (f := fun s ↦ ⟨fun v ↦ H (s, v), hH s⟩)
    H.continuous
  map_zero_left x := by
    rw [show (⟨fun v ↦ H (0, v), hH 0⟩ : F →[G] F') = f₀ from MulActionHom.ext H.apply_zero]
    rfl
  map_one_left x := by
    rw [show (⟨fun v ↦ H (1, v), hH 1⟩ : F →[G] F') = f₁ from MulActionHom.ext H.apply_one]
    rfl

/-- At time `s`, the homotopy induced by an equivariant homotopy `H` is the map of associated
bundles induced by the equivariant map `H (s, ·)`. -/
theorem totalSpaceMapHomotopy_apply {f₀ f₁ : F →[G] F'} {hf₀ : Continuous f₀}
    {hf₁ : Continuous f₁} (H : Homotopy ⟨f₀, hf₀⟩ ⟨f₁, hf₁⟩)
    (hH : ∀ (s : unitInterval) (g : G) (v : F), H (s, g • v) = g • H (s, v))
    (x : unitInterval × TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceMapHomotopy P H hH x =
      totalSpaceMap (⟨fun v ↦ H (x.1, v), hH x.1⟩ : F →[G] F') x.2 :=
  (rfl)

/-- The homotopy induced by an equivariant homotopy stays in each fibre over the base. -/
@[simp]
theorem totalSpaceMapHomotopy_proj {f₀ f₁ : F →[G] F'} {hf₀ : Continuous f₀}
    {hf₁ : Continuous f₁} (H : Homotopy ⟨f₀, hf₀⟩ ⟨f₁, hf₁⟩)
    (hH : ∀ (s : unitInterval) (g : G) (v : F), H (s, g • v) = g • H (s, v))
    (x : unitInterval × TotalSpace F (AssociatedBundle G P F)) :
    (totalSpaceMapHomotopy P H hH x).proj = x.2.proj :=
  totalSpaceMap_proj _ x.2

/-- The homotopy induced by an equivariant homotopy `H` sends `(s, [p, v])` to `[p, H (s, v)]`. -/
@[simp]
theorem totalSpaceMapHomotopy_mk {f₀ f₁ : F →[G] F'} {hf₀ : Continuous f₀}
    {hf₁ : Continuous f₁} (H : Homotopy ⟨f₀, hf₀⟩ ⟨f₁, hf₁⟩)
    (hH : ∀ (s : unitInterval) (g : G) (v : F), H (s, g • v) = g • H (s, v))
    (s : unitInterval) {b : B} (p : P b) (v : F) :
    totalSpaceMapHomotopy P H hH (s, ⟨b, mk G p v⟩) = ⟨b, mk G p (H (s, v))⟩ :=
  totalSpaceMap_mk _ p v

/-- A homotopy through equivariant maps from `g ∘ f` to the identity of `F` induces a homotopy from
the composite of the induced maps `P ×_G F → P ×_G F' → P ×_G F` to the identity. -/
def compTotalSpaceMapHomotopy (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v)) :
    Homotopy ((⟨totalSpaceMap g, continuous_totalSpaceMap g hg⟩ :
        C(TotalSpace F' (AssociatedBundle G P F'), TotalSpace F (AssociatedBundle G P F))).comp
        ⟨totalSpaceMap f, continuous_totalSpaceMap f hf⟩)
      (ContinuousMap.id (TotalSpace F (AssociatedBundle G P F))) :=
  (totalSpaceMapHomotopy P (f₀ := g.comp f) (f₁ := MulActionHom.id G) (hf₀ := hg.comp hf)
    (hf₁ := continuous_id) H hH).cast
    (ContinuousMap.ext fun x ↦ totalSpaceMap_comp f g x)
    (ContinuousMap.ext fun x ↦ totalSpaceMap_id x)

/-- The homotopy to the identity induced by an equivariant homotopy `H` sends `(s, [p, v])` to
`[p, H (s, v)]`. -/
@[simp]
theorem compTotalSpaceMapHomotopy_mk (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v))
    (s : unitInterval) {b : B} (p : P b) (v : F) :
    compTotalSpaceMapHomotopy f g hf hg H hH (s, ⟨b, mk G p v⟩) = ⟨b, mk G p (H (s, v))⟩ := by
  rw [compTotalSpaceMapHomotopy, Homotopy.cast_apply]
  -- The endpoints `g ∘ f` and `id` of `H` are by definition the functions underlying `g.comp f` and
  -- `MulActionHom.id G`.
  exact totalSpaceMapHomotopy_mk (f₀ := g.comp f) (f₁ := MulActionHom.id G) H hH s p v

variable (P) in
/-- **Equivariant homotopy equivalences induce homotopy equivalences of associated bundles.** Let
`f : F → F'` and `g : F' → F` be continuous equivariant maps, with homotopies through equivariant
maps from `g ∘ f` and `f ∘ g` to the identities. Then the induced maps of associated bundles are
mutually inverse homotopy equivalences `P ×_G F ≃ₕ P ×_G F'`. -/
def totalSpaceHomotopyEquiv (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v))
    (K : Homotopy ⟨f ∘ g, hf.comp hg⟩ (ContinuousMap.id F'))
    (hK : ∀ (s : unitInterval) (a : G) (v : F'), K (s, a • v) = a • K (s, v)) :
    TotalSpace F (AssociatedBundle G P F) ≃ₕ TotalSpace F' (AssociatedBundle G P F') where
  toFun := ⟨totalSpaceMap f, continuous_totalSpaceMap f hf⟩
  invFun := ⟨totalSpaceMap g, continuous_totalSpaceMap g hg⟩
  left_inv := ⟨compTotalSpaceMapHomotopy f g hf hg H hH⟩
  right_inv := ⟨compTotalSpaceMapHomotopy g f hg hf K hK⟩

/-- The forward continuous map of `TauCeti.AssociatedBundle.totalSpaceHomotopyEquiv` is the map
induced by `f`. -/
@[simp]
theorem totalSpaceHomotopyEquiv_toFun (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v))
    (K : Homotopy ⟨f ∘ g, hf.comp hg⟩ (ContinuousMap.id F'))
    (hK : ∀ (s : unitInterval) (a : G) (v : F'), K (s, a • v) = a • K (s, v)) :
    (totalSpaceHomotopyEquiv P f g hf hg H hH K hK).toFun =
      ⟨totalSpaceMap f, continuous_totalSpaceMap f hf⟩ :=
  (rfl)

/-- The inverse continuous map of `TauCeti.AssociatedBundle.totalSpaceHomotopyEquiv` is the map
induced by `g`. -/
@[simp]
theorem totalSpaceHomotopyEquiv_invFun (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v))
    (K : Homotopy ⟨f ∘ g, hf.comp hg⟩ (ContinuousMap.id F'))
    (hK : ∀ (s : unitInterval) (a : G) (v : F'), K (s, a • v) = a • K (s, v)) :
    (totalSpaceHomotopyEquiv P f g hf hg H hH K hK).invFun =
      ⟨totalSpaceMap g, continuous_totalSpaceMap g hg⟩ :=
  (rfl)

/-- The forward map of `TauCeti.AssociatedBundle.totalSpaceHomotopyEquiv` is induced by `f`. -/
theorem totalSpaceHomotopyEquiv_apply (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v))
    (K : Homotopy ⟨f ∘ g, hf.comp hg⟩ (ContinuousMap.id F'))
    (hK : ∀ (s : unitInterval) (a : G) (v : F'), K (s, a • v) = a • K (s, v))
    (x : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceHomotopyEquiv P f g hf hg H hH K hK x = totalSpaceMap f x :=
  (rfl)

/-- The inverse of `TauCeti.AssociatedBundle.totalSpaceHomotopyEquiv` is induced by `g`. -/
@[simp]
theorem totalSpaceHomotopyEquiv_symm_apply (f : F →[G] F') (g : F' →[G] F) (hf : Continuous f)
    (hg : Continuous g) (H : Homotopy ⟨g ∘ f, hg.comp hf⟩ (ContinuousMap.id F))
    (hH : ∀ (s : unitInterval) (a : G) (v : F), H (s, a • v) = a • H (s, v))
    (K : Homotopy ⟨f ∘ g, hf.comp hg⟩ (ContinuousMap.id F'))
    (hK : ∀ (s : unitInterval) (a : G) (v : F'), K (s, a • v) = a • K (s, v))
    (x : TotalSpace F' (AssociatedBundle G P F')) :
    (totalSpaceHomotopyEquiv P f g hf hg H hH K hK).symm x = totalSpaceMap g x :=
  (rfl)

variable (P) in
/-- **Equivariant deformation retractions induce homotopy equivalences of associated bundles.**
Let `i : F → F'` and `r : F' → F` be continuous equivariant maps with `r ∘ i = id`, such as the
inclusion of an invariant subspace and a retraction onto it, and let `i ∘ r` be joined to the
identity of `F'` by a homotopy through equivariant maps. Then the map `P ×_G F → P ×_G F'` induced
by `i` is a homotopy equivalence, with homotopy inverse induced by `r`. -/
def totalSpaceHomotopyEquivOfDeformationRetraction (i : F →[G] F') (r : F' →[G] F)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id F'))
    (hH : ∀ (s : unitInterval) (a : G) (v : F'), H (s, a • v) = a • H (s, v)) :
    TotalSpace F (AssociatedBundle G P F) ≃ₕ TotalSpace F' (AssociatedBundle G P F') :=
  HomotopyEquiv.ofDeformationRetraction ⟨totalSpaceMap i, continuous_totalSpaceMap i hi⟩
    ⟨totalSpaceMap r, continuous_totalSpaceMap r hr⟩
    (fun x ↦ by
      rw [ContinuousMap.coe_mk, ContinuousMap.coe_mk, ← totalSpaceMap_comp,
        show r.comp i = MulActionHom.id G from MulActionHom.ext hri, totalSpaceMap_id])
    ⟨compTotalSpaceMapHomotopy r i hr hi H hH⟩

/-- The forward continuous map of
`TauCeti.AssociatedBundle.totalSpaceHomotopyEquivOfDeformationRetraction` is the map induced by the
inclusion `i`. -/
@[simp]
theorem totalSpaceHomotopyEquivOfDeformationRetraction_toFun (i : F →[G] F') (r : F' →[G] F)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id F'))
    (hH : ∀ (s : unitInterval) (a : G) (v : F'), H (s, a • v) = a • H (s, v)) :
    (totalSpaceHomotopyEquivOfDeformationRetraction P i r hi hr hri H hH).toFun =
      ⟨totalSpaceMap i, continuous_totalSpaceMap i hi⟩ :=
  HomotopyEquiv.ofDeformationRetraction_toFun ..

/-- The inverse continuous map of
`TauCeti.AssociatedBundle.totalSpaceHomotopyEquivOfDeformationRetraction` is the map induced by the
retraction `r`. -/
@[simp]
theorem totalSpaceHomotopyEquivOfDeformationRetraction_invFun (i : F →[G] F') (r : F' →[G] F)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id F'))
    (hH : ∀ (s : unitInterval) (a : G) (v : F'), H (s, a • v) = a • H (s, v)) :
    (totalSpaceHomotopyEquivOfDeformationRetraction P i r hi hr hri H hH).invFun =
      ⟨totalSpaceMap r, continuous_totalSpaceMap r hr⟩ :=
  HomotopyEquiv.ofDeformationRetraction_invFun ..

/-- The forward map of `TauCeti.AssociatedBundle.totalSpaceHomotopyEquivOfDeformationRetraction` is
induced by the inclusion `i`. -/
theorem totalSpaceHomotopyEquivOfDeformationRetraction_apply (i : F →[G] F') (r : F' →[G] F)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id F'))
    (hH : ∀ (s : unitInterval) (a : G) (v : F'), H (s, a • v) = a • H (s, v))
    (x : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceHomotopyEquivOfDeformationRetraction P i r hi hr hri H hH x = totalSpaceMap i x :=
  HomotopyEquiv.ofDeformationRetraction_apply ..

/-- The inverse of `TauCeti.AssociatedBundle.totalSpaceHomotopyEquivOfDeformationRetraction` is
induced by the retraction `r`. -/
@[simp]
theorem totalSpaceHomotopyEquivOfDeformationRetraction_symm_apply (i : F →[G] F') (r : F' →[G] F)
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ v, r (i v) = v)
    (H : Homotopy ⟨i ∘ r, hi.comp hr⟩ (ContinuousMap.id F'))
    (hH : ∀ (s : unitInterval) (a : G) (v : F'), H (s, a • v) = a • H (s, v))
    (x : TotalSpace F' (AssociatedBundle G P F')) :
    (totalSpaceHomotopyEquivOfDeformationRetraction P i r hi hr hri H hH).symm x =
      totalSpaceMap r x :=
  HomotopyEquiv.ofDeformationRetraction_symm_apply ..

end TauCeti.AssociatedBundle
