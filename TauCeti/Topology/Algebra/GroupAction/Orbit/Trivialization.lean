/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Algebra.Group.Quotient.LocalSection
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Trivializations of orbit projections from equivariant maps

Let a topological group `G` act continuously on `X`, and let `π : X → X ⧸ G` be the projection
to the orbit space, with its quotient topology. Over an open set `W` of orbits, a continuous map
`u : π⁻¹ W → G` with `u (g • x) = g * u x` trivializes `π` as a principal `G`-bundle: the map
`x ↦ (π x, u x)` is a homeomorphism `π⁻¹ W ≃ W × G`. Its inverse sends `(π x, g)` to
`(g * (u x)⁻¹) • x`; the point `(u x)⁻¹ • x` depends only on the orbit of `x`, so it defines a
continuous local section of `π` over `W`, by the universal property of the quotient topology.

This is the standard passage from an equivariant map to a local product structure for free
actions; see for instance Husemoller, *Fibre Bundles*, Chapter 4. It turns the construction of
equivariant maps into the construction of principal-bundle charts, using Mathlib's
`Trivialization`.

Dually, for a single orbit: if `G` acts on `X` with continuous orbit map `g ↦ g • x₀`, a section
`s` of the orbit map, continuous on an open set `U`, trivializes the orbit map over `U` with fibre
the stabilizer of `x₀`, by `g ↦ (g • x₀, s (g • x₀)⁻¹ * g)` with inverse `(z, h) ↦ s z * h`. This
is `Subgroup.localSectionTrivializationOfCosetFibers` for the orbit map, whose fibres are the left
cosets of the stabilizer; see Steenrod, *The Topology of Fibre Bundles*, §7. A section continuous
on all of `X` makes the orbit map a trivial bundle: `G ≃ₜ X × stabilizer G x₀`.

The same local section trivializes any continuous `G`-equivariant map `p : E → X` over `U`, with
fibre `p⁻¹ {x₀}`, by `e ↦ (p e, s (p e)⁻¹ • e)` with inverse `(z, e) ↦ s z • e`. This adapts the
chart of `Subgroup.localSectionTrivializationOfCosetFibers` from right multiplication on a group
to an action on `E`.

For a free proper action, a continuous section `σ` of the whole orbit projection trivializes the
action globally: `(g, q) ↦ g • σ q` is a homeomorphism `G × X ⧸ G ≃ₜ X`. Its inverse is continuous
because `(g, x) ↦ (g • x, x)` is an embedding.

## Main definitions and results

* `TauCeti.orbitTrivialization`: the trivialization of the orbit projection over `W` determined
  by a continuous equivariant map `u : π⁻¹ W → G`.
* `TauCeti.orbitTrivialization_apply` and `TauCeti.orbitTrivialization_symm_apply_mk`: the chart
  and its inverse.
* `TauCeti.orbitTrivialization_apply_smul`: the chart intertwines the action on `X` with left
  multiplication on the fibre `G`.
* `TauCeti.orbitMapTrivialization`: the trivialization of the orbit map `g ↦ g • x₀` over an open
  set, with fibre the stabilizer of `x₀`, determined by a continuous local section.
* `TauCeti.orbitMapTrivialization_apply_mul`: it intertwines right multiplication by the
  stabilizer on `G` with right multiplication on the fibre.
* `TauCeti.orbitMapHomeomorph`: the homeomorphism `G ≃ₜ X × stabilizer G x₀` determined by a
  continuous global section of the orbit map.
* `TauCeti.orbitMap_mem_serreFibrations`: an orbit map with continuous local sections around
  every point is a Serre fibration, with fibre the stabilizer.
* `ContinuousMap.comp_mulRight_eq_of_mem_stabilizer`: right translation by an element of the
  stabilizer does not change the orbit map.
* `TauCeti.equivariantLocalSectionTrivialization`: the trivialization of a continuous equivariant
  map over an open set, with fibre the preimage of `x₀`, determined by a continuous local section
  of the orbit map of `x₀`.
* `ContinuousMap.smulSectionHomeomorph`: the homeomorphism `G × X ⧸ G ≃ₜ X` determined by a
  continuous section of the orbit projection of a free proper action.
-/

public section

open Bundle MulAction Set Topology

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {W : Set (Quotient (orbitRel G X))} {u : X → G}

/-- The point `(u x)⁻¹ • x` only depends on the orbit of `x` when `u` is equivariant on a
saturated set containing `x`. -/
private theorem inv_smul_eq_of_smul_eq_mul
    (hu_smul : ∀ g : G, ∀ x ∈ Quotient.mk (orbitRel G X) ⁻¹' W, u (g • x) = g * u x)
    {x y : X} (hx : Quotient.mk (orbitRel G X) x ∈ W)
    (hxy : Quotient.mk (orbitRel G X) y = Quotient.mk (orbitRel G X) x) :
    (u y)⁻¹ • y = (u x)⁻¹ • x := by
  obtain ⟨g, rfl⟩ : ∃ g : G, g • x = y := Quotient.exact hxy
  rw [hu_smul g x hx, mul_inv_rev, mul_smul, inv_smul_smul]

variable [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace X] [ContinuousSMul G X]

/-- The trivialization of the orbit projection `X → X ⧸ G` over an open set `W` of orbits,
determined by a continuous map `u : X → G` that is equivariant on the preimage of `W`. It sends
`x` to `(π x, u x)`, and its inverse sends `(π x, g)` to `(g * (u x)⁻¹) • x`. -/
noncomputable def orbitTrivialization (W : Set (Quotient (orbitRel G X))) (hW : IsOpen W)
    (u : X → G) (hu : ContinuousOn u (Quotient.mk (orbitRel G X) ⁻¹' W))
    (hu_smul : ∀ g : G, ∀ x ∈ Quotient.mk (orbitRel G X) ⁻¹' W, u (g • x) = g * u x) :
    Trivialization G (Quotient.mk (orbitRel G X)) where
  toFun x := (Quotient.mk _ x, u x)
  invFun p := p.2 • (u p.1.out)⁻¹ • p.1.out
  source := Quotient.mk (orbitRel G X) ⁻¹' W
  target := W ×ˢ univ
  map_source' _ hx := ⟨hx, mem_univ _⟩
  map_target' p hp := by simpa using hp.1
  left_inv' x hx := by
    simp only [inv_smul_eq_of_smul_eq_mul hu_smul hx (Quotient.out_eq _), smul_inv_smul]
  right_inv' p hp := by
    have hout : p.1.out ∈ Quotient.mk (orbitRel G X) ⁻¹' W := by simpa using hp.1
    have hsec : (u p.1.out)⁻¹ • p.1.out ∈ Quotient.mk (orbitRel G X) ⁻¹' W := by
      simpa using hp.1
    simp [hu_smul _ _ hsec, hu_smul _ _ hout]
  open_source := hW.preimage continuous_quot_mk
  open_target := hW.prod isOpen_univ
  continuousOn_toFun := continuous_quot_mk.continuousOn.prodMk hu
  continuousOn_invFun := by
    have hsec : ContinuousOn (fun y : Quotient (orbitRel G X) ↦ (u y.out)⁻¹ • y.out) W := by
      rw [isQuotientMap_quotient_mk'.continuousOn_isOpen_iff hW]
      refine ((hu.inv).smul continuousOn_id).congr fun x hx ↦ ?_
      exact inv_smul_eq_of_smul_eq_mul hu_smul hx (Quotient.out_eq _)
    exact continuousOn_snd.smul (hsec.comp continuousOn_fst fun _ hp ↦ hp.1)
  baseSet := W
  open_baseSet := hW
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable {hW : IsOpen W} {hu : ContinuousOn u (Quotient.mk (orbitRel G X) ⁻¹' W)}
  {hu_smul : ∀ g : G, ∀ x ∈ Quotient.mk (orbitRel G X) ⁻¹' W, u (g • x) = g * u x}

/-- `orbitTrivialization` sends `x` to its orbit together with `u x`. -/
@[simp]
theorem orbitTrivialization_apply (x : X) :
    orbitTrivialization W hW u hu hu_smul x = (Quotient.mk (orbitRel G X) x, u x) :=
  (rfl)

/-- The base of `orbitTrivialization` is the given open set of orbits. -/
@[simp]
theorem orbitTrivialization_baseSet : (orbitTrivialization W hW u hu hu_smul).baseSet = W :=
  (rfl)

/-- The inverse of `orbitTrivialization` sends `(π x, g)` to `(g * (u x)⁻¹) • x`. -/
@[simp]
theorem orbitTrivialization_symm_apply_mk {x : X} (hx : Quotient.mk (orbitRel G X) x ∈ W)
    (g : G) :
    (orbitTrivialization W hW u hu hu_smul).toOpenPartialHomeomorph.symm
      (Quotient.mk _ x, g) = (g * (u x)⁻¹) • x := by
  have hsrc : (g * (u x)⁻¹) • x ∈ (orbitTrivialization W hW u hu hu_smul).source := by
    simpa [Trivialization.mem_source] using hx
  have happly : orbitTrivialization W hW u hu hu_smul ((g * (u x)⁻¹) • x) =
      (Quotient.mk _ x, g) := by
    simp [hu_smul _ _ hx]
  rw [← happly]
  exact (orbitTrivialization W hW u hu hu_smul).toOpenPartialHomeomorph.left_inv hsrc

/-- `orbitTrivialization` intertwines the action of `G` on `X` with left multiplication on the
fibre `G`. -/
theorem orbitTrivialization_apply_smul (g : G) {x : X} (hx : Quotient.mk (orbitRel G X) x ∈ W) :
    orbitTrivialization W hW u hu hu_smul (g • x) =
      ((orbitTrivialization W hW u hu hu_smul x).1,
        g * (orbitTrivialization W hW u hu hu_smul x).2) := by
  simp only [orbitTrivialization_apply, hu_smul g x hx, orbitRel.Quotient.quotient_smul_eq]

end TauCeti

/-! ### Orbit maps with local sections -/

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]
variable [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G] [TopologicalSpace X]

/-- Let `G` act on `X` with continuous orbit map `g ↦ g • x₀`. A section `s` of the orbit map,
continuous on an open set `U`, defines the local trivialization of the orbit map over `U` with
fibre the stabilizer of `x₀`: it sends `g` over `U` to `(g • x₀, s (g • x₀)⁻¹ * g)`, and its
inverse sends `(z, h)` to `s z * h`. -/
noncomputable def orbitMapTrivialization (x₀ : X) (hx₀ : Continuous fun g : G ↦ g • x₀)
    (U : Set X) (hU : IsOpen U) (s : X → G) (hs : ContinuousOn s U)
    (hsec : ∀ z ∈ U, s z • x₀ = z) :
    Trivialization (stabilizer G x₀) fun g : G ↦ g • x₀ :=
  (stabilizer G x₀).localSectionTrivializationOfCosetFibers hx₀
    (smul_eq_smul_iff_inv_mul_mem_stabilizer x₀) U hU s hs hsec

variable {x₀ : X} {hx₀ : Continuous fun g : G ↦ g • x₀} {U : Set X} {hU : IsOpen U} {s : X → G}
  {hs : ContinuousOn s U} {hsec : ∀ z ∈ U, s z • x₀ = z}

/-- The base of `orbitMapTrivialization` is the domain of the local section. -/
@[simp]
theorem orbitMapTrivialization_baseSet :
    (orbitMapTrivialization x₀ hx₀ U hU s hs hsec).baseSet = U :=
  Subgroup.localSectionTrivializationOfCosetFibers_baseSet

/-- On the chart source, the fiber coordinate of `orbitMapTrivialization` is
`s (g • x₀)⁻¹ * g`. -/
@[simp]
theorem orbitMapTrivialization_fiberCoordinate {g : G} (hg : g • x₀ ∈ U) :
    ((orbitMapTrivialization x₀ hx₀ U hU s hs hsec g).2 : G) = (s (g • x₀))⁻¹ * g :=
  Subgroup.localSectionTrivializationOfCosetFibers_fiberCoordinate (K := stabilizer G x₀) hg

/-- The inverse of `orbitMapTrivialization` reconstructs a group element by multiplying the
section by the fiber. -/
@[simp]
theorem orbitMapTrivialization_symm_apply (p : X × stabilizer G x₀) :
    (orbitMapTrivialization x₀ hx₀ U hU s hs hsec).toOpenPartialHomeomorph.symm p =
      s p.1 * p.2 :=
  Subgroup.localSectionTrivializationOfCosetFibers_symm_apply p

/-- `orbitMapTrivialization` intertwines right multiplication by the stabilizer of `x₀` on `G`
with right multiplication on the fibre. -/
theorem orbitMapTrivialization_apply_mul {g : G} (hg : g • x₀ ∈ U) (h : stabilizer G x₀) :
    orbitMapTrivialization x₀ hx₀ U hU s hs hsec (g * h) =
      ((orbitMapTrivialization x₀ hx₀ U hU s hs hsec g).1,
        (orbitMapTrivialization x₀ hx₀ U hU s hs hsec g).2 * h) :=
  Subgroup.localSectionTrivializationOfCosetFibers_apply_mul (K := stabilizer G x₀) hg h

end TauCeti

/-! ### Orbit maps with global sections -/

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]
variable [TopologicalSpace G] [ContinuousMul G] [ContinuousInv G] [TopologicalSpace X]
  {x₀ : X} {hx₀ : Continuous fun g : G ↦ g • x₀} {s : X → G} {hs : Continuous s}
  {hsec : ∀ z, s z • x₀ = z}

/-- **A continuous global section trivializes the orbit map.** Let `G` act on `X` with continuous
orbit map `g ↦ g • x₀`, and let `s` be a continuous section of it defined on all of `X`. Then
`g ↦ (g • x₀, s (g • x₀)⁻¹ * g)` is a homeomorphism `G ≃ₜ X × stabilizer G x₀`, with inverse
`(z, h) ↦ s z * h`: the orbit map is a trivial principal bundle with fibre the stabilizer of `x₀`.
This is the chart `TauCeti.orbitMapTrivialization` of `s` over all of `X`. -/
noncomputable def orbitMapHomeomorph (x₀ : X) (hx₀ : Continuous fun g : G ↦ g • x₀) (s : X → G)
    (hs : Continuous s) (hsec : ∀ z, s z • x₀ = z) : G ≃ₜ X × stabilizer G x₀ :=
  let e := orbitMapTrivialization x₀ hx₀ univ isOpen_univ s hs.continuousOn fun z _ ↦ hsec z
  e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [e.source_eq, orbitMapTrivialization_baseSet, preimage_univ])
    (by rw [e.target_eq, orbitMapTrivialization_baseSet, univ_prod_univ])

/-- The base coordinate of `orbitMapHomeomorph` is the orbit map. -/
@[simp]
theorem orbitMapHomeomorph_apply_fst (g : G) :
    (orbitMapHomeomorph x₀ hx₀ s hs hsec g).1 = g • x₀ :=
  Trivialization.coe_fst' _ (by rw [orbitMapTrivialization_baseSet]; exact mem_univ _)

/-- The fibre coordinate of `orbitMapHomeomorph` is `s (g • x₀)⁻¹ * g`. -/
@[simp]
theorem coe_orbitMapHomeomorph_apply_snd (g : G) :
    ((orbitMapHomeomorph x₀ hx₀ s hs hsec g).2 : G) = (s (g • x₀))⁻¹ * g :=
  orbitMapTrivialization_fiberCoordinate (mem_univ _)

/-- The inverse of `orbitMapHomeomorph` multiplies the section by the fibre coordinate. -/
@[simp]
theorem orbitMapHomeomorph_symm_apply (p : X × stabilizer G x₀) :
    (orbitMapHomeomorph x₀ hx₀ s hs hsec).symm p = s p.1 * p.2 :=
  orbitMapTrivialization_symm_apply p

end TauCeti

namespace TauCeti

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousMul G] [ContinuousInv G] [ContinuousSMul G X]

/-- If the orbit map `g ↦ g • x` has a continuous local section around every point, it is a Serre
fibration, with fibre the stabilizer of `x`; the charts are `TauCeti.orbitMapTrivialization`. -/
theorem orbitMap_mem_serreFibrations (x : X)
    (h : ∀ y : X, ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ ∃ s : X → G, ContinuousOn s U ∧
      ∀ z ∈ U, s z • x = z) :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨fun g : G ↦ g • x, by fun_prop⟩ :
        _root_.TopCat.of G ⟶ _root_.TopCat.of X) := by
  refine TopCat.mem_serreFibrations_of_exists_trivialization (F := stabilizer G x) fun y ↦ ?_
  obtain ⟨U, hU, hy, s, hs, hsec⟩ := h y
  exact ⟨orbitMapTrivialization x (by fun_prop) U hU s hs hsec, by
    rwa [orbitMapTrivialization_baseSet]⟩

end TauCeti

namespace ContinuousMap

variable {G X : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace X]
  [MulAction G X]

/-- Right translation by an element of the stabilizer of `x₀` does not change the orbit map
`g ↦ g • x₀`. -/
theorem comp_mulRight_eq_of_mem_stabilizer {x₀ : X} (f : C(G, X)) (hf : ∀ g, f g = g • x₀)
    {h : G} (hh : h ∈ stabilizer G x₀) : f.comp (ContinuousMap.mulRight h) = f :=
  ContinuousMap.ext fun g ↦ by simp [hf, mul_smul, mem_stabilizer_iff.1 hh]

end ContinuousMap

/-! ### Equivariant maps over an orbit map with local sections -/

namespace TauCeti

variable {G E X : Type*} [Group G] [MulAction G E] [MulAction G X] {p : E → X}
  {x : X} {U : Set X} {s : X → G}

/-- Translating a point of the fibre over `x` by the local section lands over the point of `U`. -/
private theorem map_smul_eq_of_localSection (hp : ∀ (g : G) (e : E), p (g • e) = g • p e)
    (hsec : ∀ y ∈ U, s y • x = y) {y : X} (hy : y ∈ U) {e : E} (he : p e = x) :
    p (s y • e) = y := by
  rw [hp, he, hsec y hy]

/-- The fiber coordinate of `equivariantLocalSectionTrivialization`: over `U` it is
`s (p e)⁻¹ • e`, and elsewhere it is the given point `e₀` of the fibre. -/
private noncomputable def equivariantSectionFiber (hp : ∀ (g : G) (e : E), p (g • e) = g • p e)
    (U : Set X) (s : X → G) (hsec : ∀ y ∈ U, s y • x = y) (e₀ : {e : E // p e = x}) (e : E) :
    {e : E // p e = x} :=
  letI := Classical.dec (p e ∈ U)
  if he : p e ∈ U then
    ⟨(s (p e))⁻¹ • e, by rw [hp, inv_smul_eq_iff, hsec _ he]⟩
  else e₀

private theorem coe_equivariantSectionFiber {hp : ∀ (g : G) (e : E), p (g • e) = g • p e}
    {hsec : ∀ y ∈ U, s y • x = y} {e₀ : {e : E // p e = x}} {e : E} (he : p e ∈ U) :
    (equivariantSectionFiber hp U s hsec e₀ e : E) = (s (p e))⁻¹ • e := by
  simp only [equivariantSectionFiber, he, ↓reduceDIte]

variable [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace E] [ContinuousSMul G E]
  [TopologicalSpace X]

/-- Let `p : E → X` be a continuous `G`-equivariant map, and `s` a section of the orbit map
`g ↦ g • x`, continuous on an open set `U`. Then `p` is trivial over `U` with fibre `p⁻¹ {x}`:
the chart sends `e` over `U` to `(p e, s (p e)⁻¹ • e)`, and its inverse sends `(y, e)` to
`s y • e`. The point `e₀` of the fibre is only used to make the chart total. This adapts the
chart of `Subgroup.localSectionTrivializationOfCosetFibers` from right multiplication on a group
to an action on `E`; see Steenrod, *The Topology of Fibre Bundles*, §7. -/
noncomputable def equivariantLocalSectionTrivialization (p : E → X) (hpc : Continuous p)
    (hp : ∀ (g : G) (e : E), p (g • e) = g • p e) (x : X) (e₀ : {e : E // p e = x})
    (U : Set X) (hU : IsOpen U) (s : X → G) (hs : ContinuousOn s U)
    (hsec : ∀ y ∈ U, s y • x = y) : Trivialization {e : E // p e = x} p where
  toFun e := (p e, equivariantSectionFiber hp U s hsec e₀ e)
  invFun q := s q.1 • (q.2 : E)
  source := p ⁻¹' U
  target := U ×ˢ univ
  map_source' _ he := ⟨he, mem_univ _⟩
  map_target' q hq := by
    rw [mem_preimage, map_smul_eq_of_localSection hp hsec hq.1 q.2.property]
    exact hq.1
  left_inv' e he := by
    simp only [coe_equivariantSectionFiber he, smul_inv_smul]
  right_inv' q hq := by
    have hq' := map_smul_eq_of_localSection hp hsec hq.1 q.2.property
    refine Prod.ext hq' (Subtype.ext ?_)
    rw [coe_equivariantSectionFiber (hq'.symm ▸ hq.1 : p (s q.1 • (q.2 : E)) ∈ U), hq',
      inv_smul_smul]
  open_source := hU.preimage hpc
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    refine hpc.continuousOn.prodMk ?_
    refine (IsEmbedding.subtypeVal (p := fun e : E ↦ p e = x)).isInducing.continuousOn_iff.2 ?_
    exact ((hs.comp hpc.continuousOn fun _ he ↦ he).inv.smul continuousOn_id).congr
      fun e he ↦ coe_equivariantSectionFiber he
  continuousOn_invFun :=
    (hs.comp (continuousOn_fst (s := U ×ˢ univ)) fun _ hq ↦ hq.1).smul
      (continuous_subtypeVal.comp_continuousOn continuousOn_snd)
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

variable {hpc : Continuous p} {hp : ∀ (g : G) (e : E), p (g • e) = g • p e}
  {e₀ : {e : E // p e = x}} {hU : IsOpen U} {hs : ContinuousOn s U}
  {hsec : ∀ y ∈ U, s y • x = y}

/-- The base of `equivariantLocalSectionTrivialization` is the domain of the local section. -/
@[simp]
theorem equivariantLocalSectionTrivialization_baseSet :
    (equivariantLocalSectionTrivialization p hpc hp x e₀ U hU s hs hsec).baseSet = U :=
  (rfl)

/-- On the chart source, the fiber coordinate of `equivariantLocalSectionTrivialization` is
`s (p e)⁻¹ • e`. -/
@[simp]
theorem equivariantLocalSectionTrivialization_fiberCoordinate {e : E} (he : p e ∈ U) :
    ((equivariantLocalSectionTrivialization p hpc hp x e₀ U hU s hs hsec e).2 : E) =
      (s (p e))⁻¹ • e :=
  coe_equivariantSectionFiber (hp := hp) (hsec := hsec) he

/-- The inverse of `equivariantLocalSectionTrivialization` translates a point of the fibre by
the local section. -/
@[simp]
theorem equivariantLocalSectionTrivialization_symm_apply (q : X × {e : E // p e = x}) :
    (equivariantLocalSectionTrivialization p hpc hp x e₀ U hU s hs
      hsec).toOpenPartialHomeomorph.symm q = s q.1 • (q.2 : E) :=
  (rfl)

end TauCeti

/-! ### Free proper actions with a global section -/

namespace ContinuousMap

variable {G S : Type*} [Group G] [MulAction G S] [TopologicalSpace G] [TopologicalSpace S]
  [ProperSMul G S] [IsCancelSMul G S]
  (σ : C(orbitRel.Quotient G S, S)) (hσ : ∀ q, Quotient.mk (orbitRel G S) (σ q) = q)

/-- A continuous section `σ` of the orbit projection of a free proper action of `G` on `S`
trivializes the action: `(g, q) ↦ g • σ q` is a homeomorphism from `G × (S / G)` to `S`. -/
noncomputable def smulSectionHomeomorph : G × orbitRel.Quotient G S ≃ₜ S where
  toEquiv := (Equiv.prodComm _ _).trans
    (selfEquivOrbitsQuotientProd' (φ := σ) hσ IsCancelSMul.stabilizer_eq_bot).symm
  continuous_toFun := (continuous_fst.smul (σ.continuous.comp continuous_snd)).congr fun p ↦
    (selfEquivOrbitsQuotientProd'_symm_apply hσ IsCancelSMul.stabilizer_eq_bot p.2 p.1).symm
  continuous_invFun := by
    let e := (Equiv.prodComm _ _).trans
      (selfEquivOrbitsQuotientProd' (φ := σ) hσ IsCancelSMul.stabilizer_eq_bot).symm
    have he (p : G × orbitRel.Quotient G S) : e p = p.1 • σ p.2 :=
      selfEquivOrbitsQuotientProd'_symm_apply hσ IsCancelSMul.stabilizer_eq_bot p.2 p.1
    have hsnd (x : S) : (e.symm x).2 = Quotient.mk (orbitRel G S) x := by
      conv_rhs => rw [← e.apply_symm_apply x, he, orbitRel.Quotient.quotient_smul_eq, hσ]
    -- the action map `(g, x) ↦ (g • x, x)` is an embedding, and it sends
    -- `((e.symm x).1, σ [x])` to `(x, σ [x])`
    have hemb : IsClosedEmbedding fun p : G × S ↦ (p.1 • p.2, p.2) :=
      .of_continuous_injective_isClosedMap ProperSMul.isProperMap_smul_pair.continuous
        (fun p q h ↦ by
          obtain ⟨h₁, h₂⟩ := Prod.mk_inj.mp h
          exact Prod.ext (IsCancelSMul.right_cancel _ _ q.2 (h₂ ▸ h₁)) h₂)
        ProperSMul.isProperMap_smul_pair.isClosedMap
    have hσmk : Continuous fun x : S ↦ σ (Quotient.mk (orbitRel G S) x) :=
      σ.continuous.comp continuous_quot_mk
    have hpair : Continuous fun x : S ↦ ((e.symm x).1, σ (Quotient.mk (orbitRel G S) x)) := by
      refine hemb.isInducing.continuous_iff.mpr ((continuous_id.prodMk hσmk).congr fun x ↦ ?_)
      simp only [Function.comp_apply, id_eq, ← hsnd, ← he, e.apply_symm_apply]
    exact (hpair.fst.prodMk continuous_quot_mk).congr fun x ↦ Prod.ext rfl (hsnd x).symm

@[simp]
theorem smulSectionHomeomorph_apply (p : G × orbitRel.Quotient G S) :
    σ.smulSectionHomeomorph hσ p = p.1 • σ p.2 :=
  selfEquivOrbitsQuotientProd'_symm_apply hσ IsCancelSMul.stabilizer_eq_bot p.2 p.1

/-- The second coordinate of the inverse is the orbit. -/
@[simp]
theorem smulSectionHomeomorph_symm_snd (x : S) :
    ((σ.smulSectionHomeomorph hσ).symm x).2 = Quotient.mk (orbitRel G S) x := by
  conv_rhs => rw [← (σ.smulSectionHomeomorph hσ).apply_symm_apply x, smulSectionHomeomorph_apply,
    orbitRel.Quotient.quotient_smul_eq, hσ]

/-- The first coordinate of the inverse moves the chosen point of the orbit of `x` to `x`. -/
@[simp]
theorem smulSectionHomeomorph_symm_fst_smul (x : S) :
    ((σ.smulSectionHomeomorph hσ).symm x).1 • σ (Quotient.mk (orbitRel G S) x) = x := by
  rw [← smulSectionHomeomorph_symm_snd σ hσ, ← smulSectionHomeomorph_apply σ hσ,
    Homeomorph.apply_symm_apply]

/-- The inverse of the trivialization sends the chosen point of an orbit to the identity and that
orbit. -/
@[simp]
theorem smulSectionHomeomorph_symm_section (q : orbitRel.Quotient G S) :
    (σ.smulSectionHomeomorph hσ).symm (σ q) = (1, q) := by
  rw [Homeomorph.symm_apply_eq, smulSectionHomeomorph_apply, one_smul]

/-- The inverse of the trivialization is equivariant for left multiplication on the first factor. -/
@[simp]
theorem smulSectionHomeomorph_symm_smul (g : G) (x : S) :
    (σ.smulSectionHomeomorph hσ).symm (g • x) =
      (g * ((σ.smulSectionHomeomorph hσ).symm x).1, ((σ.smulSectionHomeomorph hσ).symm x).2) := by
  simp [Homeomorph.symm_apply_eq, mul_smul]

end ContinuousMap
