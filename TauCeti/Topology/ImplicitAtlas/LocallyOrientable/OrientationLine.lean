/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Slice.Basic
public import TauCeti.Topology.ImplicitAtlas.LocalHomeomorph
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transport
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.SignDet

/-!
# The comparison of orientation lines along a coordinate change of an implicit atlas

Let `𝒜` be an implicit atlas of virtual dimension `d`, let `I ⊆ J` be finite sets of indices, and
let `x` be a point of the zero set `Z_IJ = s_(J ∖ I)⁻¹(0) ⊆ X_J` whose footprint `ψ_IJ x` lies in
the regular locus of `X_I`. If `𝒜` is locally orientable, the virtual orientation sheaf `o_X` has at
the image of `x` in `X` the line `o_x(X_J) ⊗ o(E_J)^∨`, read in the chart `J`, and the line
`o_(ψ_IJ x)(X_I) ⊗ o(E_I)^∨`, read in the chart `I` (Pardon, Definition 4.1.3). Since
`E_J = E_(J ∖ I) × E_I`, to identify them is to identify `o_x(X_J)` with
`o(E_(J ∖ I)) ⊗ o_(ψ_IJ x)(X_I)`. This file constructs that
identification: the **coordinate change** of a class `o` of `H_r(E_(J ∖ I), E_(J ∖ I) ∖ 0; ℤ)` is
the map

`Hₖ(X_I, X_I ∖ {ψ_IJ x}; ℤ) ⟶ H_(r+k)(X_J, X_J ∖ {x}; ℤ)`, `c ↦ o × c`

(`TauCeti.ImplicitAtlas.localHomologyCoordinateChange`). It reads `c` in the zero set `Z_IJ`
through the local homeomorphism `ψ_IJ` (`TauCeti.ImplicitAtlas.Core.localHomologyFootprintMapIso`),
and multiplies it by `o` in the normal directions of `Z_IJ` in `X_J`, on which `s_(J ∖ I)` is a
coordinate (`OpenPartialHomeomorph.localHomologySliceCross`).

* **Orientation lines.** The line `o_x(X_I) ⊗ o(E_I)^∨` is treated as the group of homomorphisms
  `o(E_I) → o_x(X_I)` (`TauCeti.ImplicitAtlas.OrientationLine`), which evaluation at an orientation
  of `E_I` identifies with `o_x(X_I)` (`TauCeti.ImplicitAtlas.OrientationLine.evalEquiv`). At a
  regular point `x`, in the degree `d + dim E_I`, the local homology of `X_I` is isomorphic to the
  coefficients, so `o_x(X_I)` is isomorphic to `ℤ`
  (`TauCeti.ImplicitAtlas.nonempty_localHomology_iso_of_mem_regLocus`).
* **Independence of the chart.** The atlas only asserts that charts of `X_J` at `x` exist in which
  `s_(J ∖ I)` is a linear projection
  (`TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_fst`). The coordinate change is the same for
  all of them (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_eq`).
* **Isomorphism.** If `o` is an orientation of `E_(J ∖ I)`, it is an isomorphism
  (`TauCeti.ImplicitAtlas.isIso_localHomologyCoordinateChange`,
  `TauCeti.ImplicitAtlas.localHomologyCoordinateChangeIso`), and it is additive in `o`
  (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_add`).
* **Equivariance.** For `g ∈ Γ_J` with `g x = y`, it intertwines the action of `g` on the local
  homology of `X_J` with `sign (det ρ_(J ∖ I)(g))` times the action of the restriction `g|_I` on
  that of `X_I` (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_comp_localHomologyMap_act`),
  because `g` transforms `s_(J ∖ I)` linearly (`TauCeti.ImplicitAtlas.Core.kuranishiSdiff_act`).
  As `det ρ_J(g) = det ρ_(J ∖ I)(g) * det ρ_I(g|_I)`, it intertwines the orientation transports of
  `X_I` and `X_J`, the actions on the lines `o_(ψ_IJ x)(X_I) ⊗ o(E_I)^∨` and
  `o_x(X_J) ⊗ o(E_J)^∨`
  (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_comp_orientationTransport`).
* **Descent to the footprints.** In a locally orientable atlas the lines at the lifts to `X_J` of a
  point of `V_J` are identified by the lift transports. The coordinate change commutes with the lift
  transports of `X_I` and `X_J`
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.localHomologyCoordinateChange_comp_liftTransport`),
  so over `V_I ∩ V_J` it depends only on the point of `X`, not on its lift.

The coordinate changes change sign with `o`, so they do not themselves identify the lines
`o_x(X_J) ⊗ o(E_J)^∨` and `o_(ψ_IJ x)(X_I) ⊗ o(E_I)^∨`. They are the ingredients of the transitions
between these lines, which combine them with the dual lines `o(E_I)^∨` and `o(E_J)^∨` so that `o`
cancels (`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transition`). The cocycle condition of
the coordinate changes for `I ⊆ J ⊆ K` is in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Cocycle`, and their local constancy in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.LocallyConstant`. The sheaf `o_X` is constructed
in `TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Sheaf.Basic`.

The thickenings and the obstruction spaces are taken in `Type`, as for
`TauCeti.localHomologyCross`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases), Definitions 4.1.1–4.1.3 (orientation lines, local orientability and the virtual
  orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Set Module

universe v u

namespace TauCeti.ImplicitAtlas

/-! ### Orientation lines -/

section Line

variable {A : Type} [DecidableEq A] {E : A → Type} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)]

variable (E) in
/-- The line `Hₙ(M, M ∖ {x}; ℤ) ⊗ H_m(E_I, E_I ∖ 0; ℤ)^∨`, as the group of homomorphisms from the
local homology of the obstruction space `E_I` at `0` to that of the space `M` at the point `x`. For
`M = X_I`, `m = dim E_I` and `n = d + dim E_I` it is the line `o_x(X_I) ⊗ o(E_I)^∨` of a regular
zero `x`. -/
abbrev OrientationLine {M : Type} [TopologicalSpace M] (I : Finset A) (x : M) (m n : ℕ) : Type :=
  (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(I \ ∅)) → E α)) m :
      ModuleCat.{0} ℤ) →+
    (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} n : ModuleCat.{0} ℤ)

variable [∀ α, FiniteDimensional ℝ (E α)] {I : Finset A}

/-- **A line is a local homology group.** A local orientation `o` of `E_I` identifies the group of
homomorphisms from the local homology of `E_I` in the dimension `m = dim E_I` to `Hₙ(M, M ∖ {x}; ℤ)`
with `Hₙ(M, M ∖ {x}; ℤ)`, by evaluation at `o`. -/
def OrientationLine.evalEquiv {M : Type} [TopologicalSpace M] (x : M) {m : ℕ}
    (hm : finrank ℝ ((α : ↥(I \ ∅)) → E α) = m) (o : LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 m)
    (n : ℕ) : OrientationLine E I x m n ≃+
      (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} n : ModuleCat.{0} ℤ) :=
  (LocalOrientation.linearEquiv hm o).toAddEquiv.symm.addMonoidHomCongrLeft.trans
    (zmultiplesAddHom _).symm

/-- `TauCeti.ImplicitAtlas.OrientationLine.evalEquiv` is evaluation at the orientation. -/
@[simp]
theorem OrientationLine.evalEquiv_apply {M : Type} [TopologicalSpace M] (x : M) {m : ℕ}
    (hm : finrank ℝ ((α : ↥(I \ ∅)) → E α) = m) (o : LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 m)
    (n : ℕ) (ℓ : OrientationLine E I x m n) : evalEquiv x hm o n ℓ = ℓ o.val := by
  simp [evalEquiv]

end Line

/-! ### The coordinate change -/

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d)

/-- The local homology `Hₙ(X_I, X_I ∖ {x}; R)` at a point `x` of the regular locus of `X_I`, in the
degree `n = d + dim E_I` of the orientation lines, is isomorphic to the coefficients `R`, an object
of any abelian category with coproducts. -/
theorem nonempty_localHomology_iso_of_mem_regLocus {C : Type u} [Category.{v} C]
    [Limits.HasCoproducts.{0} C] [Abelian C] (R : C) {I : Finset A} {x : T I}
    (hx : x ∈ 𝒜.regLocus I) :
    Nonempty (localHomology R {x} (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat ≅ R) := by
  obtain ⟨n, hn, φ, hφ⟩ := 𝒜.exists_openPartialHomeomorph_of_mem_regLocus hx
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat := by
    rw [finrank_euclideanSpace_fin, ← hn, Int.toNat_natCast]
  rw [← hd]
  exact ⟨singularHomologyComplSingletonFinrankIso R φ hφ⟩

/-- The chart of `X_J` at `x` whose first coordinate is the extra obstruction `s_(J ∖ I)`, chosen
by `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_fst`. -/
private def sliceChart {I J : Finset A} (hIJ : I ⊆ J) (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) :
    OpenPartialHomeomorph (T J) (((α : ↥(J \ I)) → E α) ×
      EuclideanSpace ℝ (Fin (𝒜.exists_openPartialHomeomorph_fst hIJ x hx).choose)) :=
  (𝒜.exists_openPartialHomeomorph_fst hIJ x hx).choose_spec.2.choose

private theorem mem_sliceChart_source {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) :
    x.val ∈ (𝒜.sliceChart hIJ x hx).source :=
  (𝒜.exists_openPartialHomeomorph_fst hIJ x hx).choose_spec.2.choose_spec.1

private theorem sliceChart_fst {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) :
    ∀ y ∈ (𝒜.sliceChart hIJ x hx).source,
      (𝒜.sliceChart hIJ x hx y).1 = kuranishiSdiff 𝒜.kuranishi I J y :=
  (𝒜.exists_openPartialHomeomorph_fst hIJ x hx).choose_spec.2.choose_spec.2

/-- **The coordinate change of orientation lines.** For `I ⊆ J`, a point `x ∈ Z_IJ` over the
regular locus of `X_I` and a class `o` of `H_r(E_(J ∖ I), E_(J ∖ I) ∖ 0; ℤ)`, the map
`Hₖ(X_I, X_I ∖ {ψ_IJ x}; ℤ) ⟶ H_(r+k)(X_J, X_J ∖ {x}; ℤ)` which reads a class `c` in `Z_IJ`
through the local homeomorphism `ψ_IJ` and sends it to the cross product `o × c`, with `o` in the
normal directions, measured by `s_(J ∖ I)`. It is defined through a chart of the atlas, on which it
does not depend (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange_eq`). -/
def localHomologyCoordinateChange {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        {𝒜.footprintMap hIJ x} k ⟶
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {x.val} (r + k) :=
  (𝒜.localHomologyFootprintMapIso _ hIJ x hx k).inv ≫
    (𝒜.sliceChart hIJ x hx).localHomologySliceCross
      (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero (𝒜.sliceChart_fst hIJ x hx))
      (𝒜.mem_sliceChart_source hIJ x hx) o k

/-- **The coordinate change can be computed in every chart** `e` of `X_J` at `x` whose first
coordinate is the extra obstruction `s_(J ∖ I)`. -/
theorem localHomologyCoordinateChange_eq {F : Type} [TopologicalSpace F] {I J : Finset A}
    (hIJ : I ⊆ J) (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I)
    (e : OpenPartialHomeomorph (T J) (((α : ↥(J \ I)) → E α) × F)) (hxe : x.val ∈ e.source)
    (he : ∀ y ∈ e.source, (e y).1 = kuranishiSdiff 𝒜.kuranishi I J y) {r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    𝒜.localHomologyCoordinateChange hIJ x hx o k =
      (𝒜.localHomologyFootprintMapIso _ hIJ x hx k).inv ≫
        e.localHomologySliceCross (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he) hxe o k := by
  rw [localHomologyCoordinateChange, OpenPartialHomeomorph.localHomologySliceCross_eq _ e _
    (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he) _ hxe fun y hy hy' ↦ by
    rw [he y hy', 𝒜.sliceChart_fst hIJ x hx y hy]]

/-- The coordinate change commutes with identifications of the degree of the normal class. -/
theorem localHomologyCoordinateChange_eqToHom {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I)
    {r r' : ℕ} (e : r = r')
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    𝒜.localHomologyCoordinateChange hIJ x hx
        (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _) e) o) k =
      𝒜.localHomologyCoordinateChange hIJ x hx o k ≫
        eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) _)
          (congrArg (· + k) e)) := by
  subst e
  simp

/-- The coordinate change is additive in the normal class. -/
@[simp]
theorem localHomologyCoordinateChange_add {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (o o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    𝒜.localHomologyCoordinateChange hIJ x hx (o + o') k =
      𝒜.localHomologyCoordinateChange hIJ x hx o k +
        𝒜.localHomologyCoordinateChange hIJ x hx o' k := by
  rw [localHomologyCoordinateChange, localHomologyCoordinateChange, localHomologyCoordinateChange,
    OpenPartialHomeomorph.localHomologySliceCross_add, Preadditive.comp_add]

/-- The coordinate change is linear in the normal class. -/
@[simp]
theorem localHomologyCoordinateChange_zsmul {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (c : ℤ) (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    𝒜.localHomologyCoordinateChange hIJ x hx (c • o) k =
      c • 𝒜.localHomologyCoordinateChange hIJ x hx o k := by
  rw [localHomologyCoordinateChange, localHomologyCoordinateChange,
    OpenPartialHomeomorph.localHomologySliceCross_zsmul, Preadditive.comp_zsmul]

/-- Reversing the normal class reverses the coordinate change. -/
@[simp]
theorem localHomologyCoordinateChange_neg {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ) :
    𝒜.localHomologyCoordinateChange hIJ x hx (-o) k =
      -𝒜.localHomologyCoordinateChange hIJ x hx o k := by
  simpa using 𝒜.localHomologyCoordinateChange_zsmul hIJ x hx (-1) o k

/-- **The coordinate change along an orientation of the normal directions is an isomorphism.** For
a local orientation `o` of `E_(J ∖ I)` at the origin, of degree `r = dim E_(J ∖ I)`, the coordinate
change `c ↦ o × c` is an isomorphism in every degree. -/
theorem isIso_localHomologyCoordinateChange {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r} (ho : IsLocalOrientation 0 r o) (k : ℕ) :
    IsIso (𝒜.localHomologyCoordinateChange hIJ x hx o k) := by
  have := (𝒜.sliceChart hIJ x hx).isIso_localHomologySliceCross
    (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero (𝒜.sliceChart_fst hIJ x hx))
    (𝒜.mem_sliceChart_source hIJ x hx) hr ho k
  rw [𝒜.localHomologyCoordinateChange_eq hIJ x hx _ (𝒜.mem_sliceChart_source hIJ x hx)
    (𝒜.sliceChart_fst hIJ x hx)]
  infer_instance

/-- The isomorphism `c ↦ o × c` of local homology along a coordinate change, for an orientation `o`
of the normal directions `E_(J ∖ I)`. -/
def localHomologyCoordinateChangeIso {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r} (ho : IsLocalOrientation 0 r o) (k : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        {𝒜.footprintMap hIJ x} k ≅
      localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {x.val} (r + k) :=
  @asIso _ _ _ _ (𝒜.localHomologyCoordinateChange hIJ x hx o k)
    (𝒜.isIso_localHomologyCoordinateChange hIJ x hx hr ho k)

@[simp]
theorem localHomologyCoordinateChangeIso_hom {I J : Finset A} (hIJ : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r} (ho : IsLocalOrientation 0 r o) (k : ℕ) :
    (𝒜.localHomologyCoordinateChangeIso hIJ x hx hr ho k).hom =
      𝒜.localHomologyCoordinateChange hIJ x hx o k :=
  (rfl)

/-! ### Equivariance -/

/-- **The coordinate change is equivariant.** For `g ∈ Γ_J` sending `x ∈ Z_IJ` to `y`, the
coordinate change at `x` followed by the action of `g` on the local homology of `X_J` is
`sign (det ρ_(J ∖ I)(g))` times the action of the restriction `g|_I` on the local homology of `X_I`
followed by the coordinate change at `y`: `g_*(o × c) = ρ_(J ∖ I)(g)_* o × (g|_I)_* c`, and
`ρ_(J ∖ I)(g)` acts on the classes of `E_(J ∖ I)` by the sign of its determinant. -/
theorem localHomologyCoordinateChange_comp_localHomologyMap_act {I J : Finset A} (hIJ : I ⊆ J)
    (g : (α : J) → Γ α) {x y : kuranishiZeroSet 𝒜.kuranishi I J} (hxy : 𝒜.zeroSetAct I g x = y)
    (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ)
    (hg : act J g x = y := (𝒜.coe_zeroSetAct_apply I g x).symm.trans (congrArg _ hxy)) :
    𝒜.localHomologyCoordinateChange hIJ x hx o k ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (act J g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) (r + k) =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : ↥(J \ I) ↦ ρ α)
          (Finset.restrict₂ (π := Γ) Finset.sdiff_subset g))) : ℤ) •
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
            (act I (Finset.restrict₂ (π := Γ) hIJ g)).toContinuousMap
            (𝒜.act_preimage_singleton_footprintMap_subset hIJ g hxy) k ≫
          𝒜.localHomologyCoordinateChange hIJ y
            (𝒜.footprintMap_zeroSetAct_mem_regLocus hIJ g hxy hx) o k) := by
  have hy := 𝒜.footprintMap_zeroSetAct_mem_regLocus hIJ g hxy hx
  obtain ⟨m, -, e, hxe, he⟩ := 𝒜.exists_openPartialHomeomorph_fst hIJ x hx
  obtain ⟨m', -, e', hye, he'⟩ := 𝒜.exists_openPartialHomeomorph_fst hIJ y hy
  -- `g` transforms the normal coordinate `s_(J ∖ I)` by the linear map `L = ρ_(J ∖ I)(g)`.
  set g' := Finset.restrict₂ (π := Γ) (Finset.sdiff_subset (s := J) (t := I)) g
  set ρ' := Representation.externalPi (fun α : ↥(J \ I) ↦ ρ α)
  let L : ((α : ↥(J \ I)) → E α) →L[ℝ] ((α : ↥(J \ I)) → E α) := ρ'.toContinuousLinearEquiv g'
  have hdet : L.det = LinearMap.det (ρ' g') :=
    congrArg LinearMap.det (ρ'.toContinuousLinearEquiv_toLinearMap g')
  have hν : ∀ z ∈ e.source, act J g z ∈ e'.source → (e' (act J g z)).1 = L (e z).1 :=
    fun z hz hgz ↦ by
      rw [he z hz, he' _ hgz, 𝒜.kuranishiSdiff_act, ContinuousLinearEquiv.coe_coe,
        Representation.toContinuousLinearEquiv_apply]
  have hslice := e.localHomologySliceCross_comp_localHomologyMap_eq_sign_det_smul e'
    (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he) (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he') hxe
    hye (h := (act J g).toContinuousMap) hg (Homeomorph.preimage_singleton_subset_of_apply_eq hg)
    (ρ'.toContinuousLinearEquiv g').injective hν (k := (𝒜.zeroSetAct I g).toContinuousMap)
    (𝒜.coe_zeroSetAct_apply I g) o k (Homeomorph.preimage_singleton_subset_of_apply_eq hxy)
  have hfoot := 𝒜.localHomologyMap_zeroSetAct_comp_localHomologyFootprintMapIso_hom
    (ModuleCat.of ℤ (ULift.{0} ℤ)) hIJ g hxy hx k
  rw [𝒜.localHomologyCoordinateChange_eq hIJ x hx e hxe he,
    𝒜.localHomologyCoordinateChange_eq hIJ y hy e' hye he', Category.assoc, hslice, hdet,
    Preadditive.comp_zsmul]
  congr 1
  rw [Iso.inv_comp_eq, ← reassoc_of% hfoot, Iso.hom_inv_id_assoc]

/-- **The coordinate change intertwines the orientation transports.** For `g ∈ Γ_J` sending
`x ∈ Z_IJ` to `y`, transporting along the restriction `g|_I` in `X_I` and changing coordinates at
`y` is changing coordinates at `x` and transporting along `g` in `X_J`. The orientation transports
are the actions on the lines `o_(ψ_IJ x)(X_I) ⊗ o(E_I)^∨` and `o_x(X_J) ⊗ o(E_J)^∨`, and the signs
agree because `det ρ_J(g) = det ρ_(J ∖ I)(g) * det ρ_I(g|_I)`. -/
@[reassoc]
theorem localHomologyCoordinateChange_comp_orientationTransport {I J : Finset A} (hIJ : I ⊆ J)
    (g : (α : J) → Γ α) {x y : kuranishiZeroSet 𝒜.kuranishi I J} (hg : act J g x = y)
    (hx : 𝒜.footprintMap hIJ x ∈ 𝒜.regLocus I) {r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) (k : ℕ)
    (hy : 𝒜.footprintMap hIJ y ∈ 𝒜.regLocus I :=
      𝒜.act_footprintMap_eq hIJ hg ▸ 𝒜.act_mem_regLocus I _ _ hx) :
    𝒜.localHomologyCoordinateChange hIJ x hx o k ≫ orientationTransport ρ g hg (r + k) =
      orientationTransport ρ (Finset.restrict₂ (π := Γ) hIJ g) (𝒜.act_footprintMap_eq hIJ hg) k ≫
        𝒜.localHomologyCoordinateChange hIJ y hy o k := by
  have hxy : 𝒜.zeroSetAct I g x = y := Subtype.ext ((𝒜.coe_zeroSetAct_apply I g x).trans hg)
  have hs := Representation.sign_det_mul_self (Representation.externalPi (fun α : ↥(J \ I) ↦ ρ α))
    (Finset.restrict₂ (π := Γ) Finset.sdiff_subset g)
  rw [orientationTransport_def, orientationTransport_def, Preadditive.comp_zsmul,
    𝒜.localHomologyCoordinateChange_comp_localHomologyMap_act hIJ g hxy hx o k,
    Preadditive.zsmul_comp, smul_smul, ← Representation.det_externalPi_sdiff_mul ρ hIJ g, sign_mul,
    SignType.coe_mul, mul_right_comm, hs, one_mul]

/-! ### Descent to the footprints -/

namespace IsLocallyOrientable

variable {𝒜}

/-- **The coordinate change commutes with the lift transports.** Let `x` and `x'` be lifts to `X_J`
of one point of `X`, with `ψ_IJ x` regular; then `ψ_IJ x` and `ψ_IJ x'` are regular lifts of that
point to `X_I`. In a locally orientable atlas, and in the degrees `k = d + dim E_I` and
`r + k = d + dim E_J` of the orientation lines, changing coordinates at `x` and transporting to `x'`
in `X_J` is transporting from `ψ_IJ x` to `ψ_IJ x'` in `X_I` and changing coordinates at `x'`. -/
@[reassoc]
theorem localHomologyCoordinateChange_comp_liftTransport (h𝒜 : 𝒜.IsLocallyOrientable)
    {I J : Finset A} (hIJ : I ⊆ J) {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ J}
    (h : 𝒜.footprintMap (Finset.empty_subset J) x = 𝒜.footprintMap (Finset.empty_subset J) x')
    (hx : 𝒜.footprintMap hIJ (𝒜.liftToZeroSet I x) ∈ 𝒜.regLocus I) {r k : ℕ}
    (hk : (k : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (hrk : ((r + k : ℕ) : ℤ) = d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ))
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r)
    (hx' : 𝒜.footprintMap hIJ (𝒜.liftToZeroSet I x') ∈ 𝒜.regLocus I :=
      𝒜.mem_regLocus_of_footprintMap_eq _ (𝒜.footprintMap_footprintLift_eq hIJ h) hx) :
    𝒜.localHomologyCoordinateChange hIJ (𝒜.liftToZeroSet I x) hx o k ≫
        𝒜.liftTransport h (r + k) =
      𝒜.liftTransport (𝒜.footprintMap_footprintLift_eq hIJ h) k ≫
        𝒜.localHomologyCoordinateChange hIJ (𝒜.liftToZeroSet I x') hx' o k := by
  obtain ⟨g, -, hg⟩ := (𝒜.footprintMap_eq_footprintMap_iff _ _ _).1 h
  have hg' : act J g (𝒜.liftToZeroSet I x).val = (𝒜.liftToZeroSet I x').val := hg
  rw [h𝒜.liftTransport_eq_orientationTransport
      (𝒜.mem_regLocus_of_footprintMap_mem hIJ (𝒜.liftToZeroSet I x) hx) h hg hrk,
    h𝒜.liftTransport_eq_orientationTransport hx (𝒜.footprintMap_footprintLift_eq hIJ h)
      (𝒜.act_footprintMap_eq hIJ hg') hk]
  exact 𝒜.localHomologyCoordinateChange_comp_orientationTransport hIJ g hg' hx o k

end IsLocallyOrientable

end TauCeti.ImplicitAtlas
