/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.StandardResolution
public import TauCeti.RepresentationTheory.Quiver.Representation.HomDifferential
public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
public import TauCeti.Algebra.Homology.Ext.Presentation
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Shrink

/-!
# The cokernel of the Hom differential is Ext¹

For representations `M` and `N` of a quiver `Q`, the Hom differential
`(fᵥ)ᵥ ↦ (N(b) fᵢ - fⱼ M(b))_{b : i ⟶ j}` sends families of vertex maps to families of arrow maps
(`TauCeti.QuiverRep.homDifferential`). Its kernel is `Hom(M, N)`. This file identifies its
cokernel with `Ext¹(M, N)`, computed in the category of modules over the path algebra `kQ`, for a
quiver with finitely many vertices over a field. Every comparison here computes `Ext` in
`ModuleCat.{t} kQ`, where `t` is the universe of the vertex spaces, and so assumes that the path
algebra is `t`-small. The quiver may have oriented cycles and infinitely many arrows, and the
vertex spaces may be infinite-dimensional. For finite-dimensional
representations of a finite quiver this turns
`TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_coker` into the identity
`⟨dim M, dim N⟩ = dim Hom(M, N) - dim Ext¹(M, N)` for the Euler form, with no acyclicity
hypothesis.

The comparison applies `Hom(-, N)` to the standard resolution
`0 → ⨁_{b : i ⟶ j} kQ eⱼ ⊗_k eᵢ X → ⨁ᵥ kQ eᵥ ⊗_k eᵥ X → X → 0` of a `kQ`-module `X`
(`TauCeti.PathAlgebra.standardDifferential`). A `kQ`-linear map out of the vertex term is
determined by its values `g (eᵥ ⊗ m)` for `m ∈ eᵥ X`, and these form an arbitrary family of
`k`-linear maps `eᵥ X → eᵥ N`; likewise for the arrow term. Under these identifications,
precomposition with the differential `x ⊗ m ↦ x b ⊗ m - x ⊗ b m` is the Hom differential. The
middle term is projective, so the cokernel of that precomposition is `Ext¹(X, N)`
(`TauCeti.homCokernelEquivExt`). The terms of the resolution may live in a larger universe than
`X`; a small model of the vertex term, which exists because the path algebra is `t`-small, gives
the standard presentation `0 → K → P → X → 0` in `ModuleCat.{t} kQ`, whose kernel term `K` is the
arrow term through the differential.

## Main definitions

* `TauCeti.PathAlgebra.standardVertexTermHomEquiv`, `TauCeti.PathAlgebra.standardArrowTermHomEquiv`:
  maps out of the two terms of the standard resolution are families of maps between vertex
  components and of maps between the components at the source and target of each arrow, over any
  commutative ring.
* `TauCeti.PathAlgebra.standardPresentation`: the standard presentation of a `kQ`-module in its
  own universe, short exact with projective middle term;
  `TauCeti.PathAlgebra.standardPresentationHomEquiv` identifies maps out of its kernel term with
  arrow-map families. `TauCeti.PathAlgebra.standardPresentationX₁Equiv` and
  `TauCeti.PathAlgebra.smallStandardVertexTermEquiv` identify its kernel and middle terms with the
  arrow and vertex terms of the standard resolution, intertwining its maps with the differential
  and the augmentation.
* `TauCeti.PathAlgebra.homDifferentialCokerEquivExt`: for `kQ`-modules `X` and `N`, the cokernel of
  the Hom differential between the representations they carry is `k`-linearly `Ext¹(X, N)`.
* `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt`: for representations `M` and `N`, the
  cokernel of the Hom differential is `k`-linearly `Ext¹` of the corresponding modules over the
  path algebra.

## Main results

* `TauCeti.PathAlgebra.standardPresentationHomEquiv_apply`: the arrow maps of a map out of the
  kernel term of the standard presentation are those of the corresponding map out of the arrow
  term of the standard resolution.
* `TauCeti.PathAlgebra.standardArrowTermHomEquiv_comp_standardDifferential_apply`: over any
  commutative ring, precomposition with the differential of the standard resolution sends a family
  of vertex maps `(fᵥ)` to the arrowwise defects `N(b) fᵢ - fⱼ X(b)`;
  `TauCeti.PathAlgebra.standardArrowTermHomEquiv_comp_standardDifferential` is its reading over a
  field as the Hom differential.
* `TauCeti.PathAlgebra.homDifferentialCokerEquivExt_mk`,
  `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`: the comparisons on representatives,
  sending an arrow-map family to the extension class of the standard presentation pushed forward
  along the corresponding map out of its kernel term.
* `TauCeti.PathAlgebra.homDifferentialCokerEquivExt_homDifferentialCokerMap`,
  `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_homDifferentialCokerMap`: the comparisons
  are natural in the second variable, postcomposition of arrow maps corresponding to pushing
  extension classes forward.
* `TauCeti.QuiverRep.nonempty_homDifferential_coker_linearEquiv_ext`: the existence form of
  `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt`.
* `TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext`: for pointwise finite-dimensional
  representations of a finite quiver, the Euler form is `dim Hom(M, N) - dim Ext¹(M, N)`.

## References

* W. Crawley-Boevey, *Lectures on representations of quivers*, Section 1: the standard resolution
  and, for a quiver with finitely many arrows, the exact sequence
  `0 → Hom(M, N) → ⊕ᵥ Hom(Mᵥ, Nᵥ) → ⊕_{b : i ⟶ j} Hom(Mᵢ, Nⱼ) → Ext¹(M, N) → 0`
  in the proof of its consequence (3). With infinitely many arrows the comparison here uses the
  product `∏_{b : i ⟶ j} Hom(Mᵢ, Nⱼ)` of the arrow Hom spaces (`TauCeti.QuiverRep.HomArrow`), which
  is what `Hom(-, N)` makes of the direct sum in the arrow term of the resolution.
-/

public section

namespace TauCeti

open CategoryTheory PathAlgebra TensorProduct

universe u v w t

namespace PathAlgebra

variable {k : Type u} {Q : Type v} [Quiver.{w} Q] [Fintype Q]

/-- The path algebra, in this file. -/
local notation "𝒜" => pathAlgebra k Q

/-- The vertex idempotent `eᵥ`, in this file. -/
local notation "ε" => vertexIdempotent k

section Generators

variable [CommRing k] {X : Type*} [AddCommGroup X] [Module k X] [Module (pathAlgebra k Q) X]
  [IsScalarTower k (pathAlgebra k Q) X]

/-- For `m ∈ eᵥ X`, the tensor `eᵥ ⊗ m` lies in the vertex term of the standard resolution. -/
theorem vertexIdempotent_tmul_mem_standardVertexTerm {v : Q} {m : X}
    (hm : m ∈ vertexComponent k X v) :
    (ε v : 𝒜) ⊗ₜ[k] m ∈ standardVertexTerm k Q X := by
  rw [mem_standardVertexTerm_iff, standardVertexProjection_tmul, Finset.sum_eq_single v]
  · rw [vertexIdempotent_mul_self, vertexIdempotent_smul_eq_self_of_mem_vertexComponent hm]
  · intro u _ hu
    rw [vertexIdempotent_mul_vertexIdempotent_of_ne hu.symm, zero_tmul]
  · simp

/-- For an arrow `b : i ⟶ j` and `m ∈ eᵢ X`, the tensor `eⱼ ⊗ m` in the component of `b` lies
in the arrow term of the standard resolution. -/
theorem single_vertexIdempotent_tmul_mem_standardArrowTerm {i j : Q} (b : i ⟶ j) {m : X}
    (hm : m ∈ vertexComponent k X i) :
    Finsupp.single (⟨i, j, b⟩ : Σ i j : Q, i ⟶ j) ((ε j : 𝒜) ⊗ₜ[k] m) ∈
      standardArrowTerm k Q X := by
  rw [mem_standardArrowTerm_iff, standardArrowProjection_single_tmul, vertexIdempotent_mul_self,
    vertexIdempotent_smul_eq_self_of_mem_vertexComponent hm]

end Generators

section HomEquiv

variable [CommRing k] {X : Type*} {N : Type*} [AddCommGroup X] [Module k X]
  [Module (pathAlgebra k Q) X] [IsScalarTower k (pathAlgebra k Q) X] [AddCommGroup N] [Module k N]
  [Module (pathAlgebra k Q) N] [IsScalarTower k (pathAlgebra k Q) N]

section VertexTerm

/-- The generator `m ↦ eᵥ ⊗ m` of the vertex term at `v`. -/
private noncomputable def vertexGen (v : Q) :
    vertexComponent k X v →ₗ[k] standardVertexTerm k Q X :=
  ((TensorProduct.mk k 𝒜 X (ε v)).comp (vertexComponent k X v).subtype).codRestrict
    ((standardVertexTerm k Q X).restrictScalars k) fun m ↦
      vertexIdempotent_tmul_mem_standardVertexTerm m.property

private theorem coe_vertexGen (v : Q) (m : vertexComponent k X v) :
    (vertexGen v m : 𝒜 ⊗[k] X) = (ε v : 𝒜) ⊗ₜ[k] (m : X) := (rfl)

private theorem vertexIdempotent_smul_vertexGen (v : Q) (m : vertexComponent k X v) :
    (ε v : 𝒜) • vertexGen v m = vertexGen v m :=
  Subtype.ext (by rw [Submodule.coe_smul, coe_vertexGen, smul_tmul', smul_eq_mul,
    vertexIdempotent_mul_self])

/-- The value of a map out of the vertex term on a generator lies in the vertex component. -/
private theorem apply_vertexGen_mem (g : standardVertexTerm k Q X →ₗ[𝒜] N) (v : Q)
    (m : vertexComponent k X v) : g (vertexGen v m) ∈ vertexComponent k N v := by
  rw [mem_vertexComponent_iff_smul_eq_self, ← map_smul, vertexIdempotent_smul_vertexGen]

/-- The component at `v` of a map out of the vertex term: `m ↦ g (eᵥ ⊗ m)`. -/
private noncomputable def vertexTermComponent (g : standardVertexTerm k Q X →ₗ[𝒜] N) (v : Q) :
    vertexComponent k X v →ₗ[k] vertexComponent k N v :=
  ((g.restrictScalars k).comp (vertexGen v)).codRestrict _ (apply_vertexGen_mem g v)

private theorem coe_vertexTermComponent (g : standardVertexTerm k Q X →ₗ[𝒜] N) (v : Q)
    (m : vertexComponent k X v) : (vertexTermComponent g v m : N) = g (vertexGen v m) := (rfl)

/-- The `kQ`-linear map out of `kQ ⊗_k X` extending a glued family, `x ⊗ m ↦ x • f m`. -/
private noncomputable def liftVertex
    (f : ∀ v : Q, vertexComponent k X v →ₗ[k] vertexComponent k N v) : 𝒜 ⊗[k] X →ₗ[𝒜] N :=
  tensorSMul k 𝒜 N ∘ₗ (glueVertex f).baseChange 𝒜

private theorem liftVertex_tmul
    (f : ∀ v : Q, vertexComponent k X v →ₗ[k] vertexComponent k N v) (x : 𝒜) (m : X) :
    liftVertex f (x ⊗ₜ m) = x • glueVertex f m := by
  simp [liftVertex]

/-- Extending the components of `g` recovers `g` after the vertex projection. -/
private theorem liftVertex_vertexTermComponent (g : standardVertexTerm k Q X →ₗ[𝒜] N) :
    liftVertex (vertexTermComponent g) =
      g ∘ₗ (standardVertexProjection k Q X).codRestrict _
        standardVertexProjection_mem_standardVertexTerm := by
  refine AlgebraTensorModule.ext fun x m ↦ ?_
  have h : (standardVertexProjection k Q X).codRestrict _
      standardVertexProjection_mem_standardVertexTerm (x ⊗ₜ m) =
      x • ∑ v : Q, vertexGen v (vertexProjection k X v m) :=
    Subtype.ext (by simp [coe_vertexGen, Finset.smul_sum, smul_tmul'])
  simp only [liftVertex_tmul, glueVertex_apply, coe_vertexTermComponent, LinearMap.comp_apply, h,
    map_smul, map_sum]

/-- The components of the restriction of an extended family are the family. -/
private theorem vertexTermComponent_liftVertex
    (f : ∀ v : Q, vertexComponent k X v →ₗ[k] vertexComponent k N v) (v : Q) :
    vertexTermComponent ((liftVertex f).domRestrict (standardVertexTerm k Q X)) v = f v := by
  refine LinearMap.ext fun m ↦ Subtype.ext ?_
  rw [coe_vertexTermComponent, LinearMap.domRestrict_apply, coe_vertexGen, liftVertex_tmul,
    glueVertex_apply_of_mem,
    vertexIdempotent_smul_eq_self_of_mem_vertexComponent (f v m).property]

variable (k Q X N) in
/-- **Maps out of the vertex term of the standard resolution** `⨁ᵥ kQ eᵥ ⊗_k eᵥ X` are the
families of `k`-linear maps between the vertex components: a map `g` corresponds to the family
`m ↦ g (eᵥ ⊗ m)`. Over a field these families are the vertex-map families
`TauCeti.QuiverRep.HomVertex` between the representations carried by `X` and `N`. -/
noncomputable def standardVertexTermHomEquiv :
    (standardVertexTerm k Q X →ₗ[𝒜] N) ≃ₗ[k]
      ∀ v : Q, vertexComponent k X v →ₗ[k] vertexComponent k N v where
  toFun g := vertexTermComponent g
  invFun f := (liftVertex f).domRestrict _
  map_add' g g' := funext fun v ↦ LinearMap.ext fun m ↦ Subtype.ext (by
    simp only [coe_vertexTermComponent, LinearMap.add_apply, Pi.add_apply, Submodule.coe_add])
  map_smul' c g := funext fun v ↦ LinearMap.ext fun m ↦ Subtype.ext (by
    simp only [coe_vertexTermComponent, LinearMap.smul_apply, Pi.smul_apply, Submodule.coe_smul,
      RingHom.id_apply])
  left_inv g := by
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.domRestrict_apply, liftVertex_vertexTermComponent, LinearMap.comp_apply]
    exact congrArg g (Subtype.ext (mem_standardVertexTerm_iff.1 z.property))
  right_inv f := funext fun v ↦ vertexTermComponent_liftVertex f v

/-- The family of vertex maps of `g` sends `m ∈ eᵥ X` to `g (eᵥ ⊗ m)`. -/
@[simp]
theorem coe_standardVertexTermHomEquiv_apply (g : standardVertexTerm k Q X →ₗ[𝒜] N) (v : Q)
    (m : vertexComponent k X v) :
    Subtype.val (standardVertexTermHomEquiv k Q X N g v m) =
      g ⟨(ε v : 𝒜) ⊗ₜ[k] (m : X), vertexIdempotent_tmul_mem_standardVertexTerm m.property⟩ :=
  (rfl)

/-- The map out of the vertex term with a given family of vertex maps sends `x ⊗ m` to
`x • ∑ᵥ fᵥ (eᵥ m)`. -/
@[simp]
theorem standardVertexTermHomEquiv_symm_apply_tmul
    (f : ∀ v : Q, vertexComponent k X v →ₗ[k] vertexComponent k N v) (x : 𝒜) (m : X)
    (h : x ⊗ₜ[k] m ∈ standardVertexTerm k Q X) :
    (standardVertexTermHomEquiv k Q X N).symm f ⟨x ⊗ₜ[k] m, h⟩ =
      x • ∑ v : Q, Subtype.val (f v (vertexProjection k X v m)) :=
  (liftVertex_tmul f x m).trans (congrArg (x • ·) (glueVertex_apply f m))

end VertexTerm

section ArrowTerm

/-- The generator `m ↦ eⱼ ⊗ m` of the arrow term in the component of `b : i ⟶ j`. -/
private noncomputable def arrowGen {i j : Q} (b : i ⟶ j) :
    vertexComponent k X i →ₗ[k] standardArrowTerm k Q X :=
  (((Finsupp.lsingle (R := k) (⟨i, j, b⟩ : Σ i j : Q, i ⟶ j)).comp
    (TensorProduct.mk k 𝒜 X (ε j))).comp (vertexComponent k X i).subtype).codRestrict
    ((standardArrowTerm k Q X).restrictScalars k) fun m ↦
      single_vertexIdempotent_tmul_mem_standardArrowTerm b m.property

private theorem coe_arrowGen {i j : Q} (b : i ⟶ j) (m : vertexComponent k X i) :
    (arrowGen b m : (Σ i j : Q, i ⟶ j) →₀ 𝒜 ⊗[k] X) =
      Finsupp.single ⟨i, j, b⟩ ((ε j : 𝒜) ⊗ₜ[k] (m : X)) := (rfl)

private theorem vertexIdempotent_smul_arrowGen {i j : Q} (b : i ⟶ j)
    (m : vertexComponent k X i) : (ε j : 𝒜) • arrowGen b m = arrowGen b m :=
  Subtype.ext (by rw [Submodule.coe_smul, coe_arrowGen, Finsupp.smul_single, smul_tmul',
    smul_eq_mul, vertexIdempotent_mul_self])

/-- The value of a map out of the arrow term on a generator in the component of `b : i ⟶ j` lies
in the vertex component at `j`. -/
private theorem apply_arrowGen_mem (g : standardArrowTerm k Q X →ₗ[𝒜] N) {i j : Q} (b : i ⟶ j)
    (m : vertexComponent k X i) : g (arrowGen b m) ∈ vertexComponent k N j := by
  rw [mem_vertexComponent_iff_smul_eq_self, ← map_smul, vertexIdempotent_smul_arrowGen]

/-- The component at `b : i ⟶ j` of a map out of the arrow term: `m ↦ g (eⱼ ⊗ m)`. -/
private noncomputable def arrowTermComponent (g : standardArrowTerm k Q X →ₗ[𝒜] N) (i j : Q)
    (b : i ⟶ j) : vertexComponent k X i →ₗ[k] vertexComponent k N j :=
  ((g.restrictScalars k).comp (arrowGen b)).codRestrict _ (apply_arrowGen_mem g b)

private theorem coe_arrowTermComponent (g : standardArrowTerm k Q X →ₗ[𝒜] N) {i j : Q}
    (b : i ⟶ j) (m : vertexComponent k X i) :
    (arrowTermComponent g i j b m : N) = g (arrowGen b m) := (rfl)

/-- The `k`-linear map `X → N` at an arrow `b : i ⟶ j`, `m ↦ f (eᵢ m)`. -/
private noncomputable def glueArrow
    (f : ∀ i j : Q, (i ⟶ j) → (vertexComponent k X i →ₗ[k] vertexComponent k N j))
    (b : Σ i j : Q, i ⟶ j) : X →ₗ[k] N :=
  (vertexComponent k N b.2.1).subtype ∘ₗ f b.1 b.2.1 b.2.2 ∘ₗ vertexProjection k X b.1

/-- The `kQ`-linear map out of `(Σ i j, i ⟶ j) →₀ kQ ⊗_k X` extending a family of arrow maps,
`x ⊗ m ↦ x • f (eᵢ m)` in the component of `b : i ⟶ j`. -/
private noncomputable def liftArrow
    (f : ∀ i j : Q, (i ⟶ j) → (vertexComponent k X i →ₗ[k] vertexComponent k N j)) :
    ((Σ i j : Q, i ⟶ j) →₀ 𝒜 ⊗[k] X) →ₗ[𝒜] N :=
  Finsupp.lsum ℕ fun b ↦ tensorSMul k 𝒜 N ∘ₗ (glueArrow f b).baseChange 𝒜

private theorem liftArrow_single_tmul
    (f : ∀ i j : Q, (i ⟶ j) → (vertexComponent k X i →ₗ[k] vertexComponent k N j))
    {i j : Q} (b : i ⟶ j) (x : 𝒜) (m : X) :
    liftArrow f (Finsupp.single ⟨i, j, b⟩ (x ⊗ₜ m)) =
      x • (f i j b (vertexProjection k X i m) : N) := by
  simp [liftArrow, glueArrow]

/-- Extending the components of `g` recovers `g` after the arrow projection. -/
private theorem liftArrow_arrowTermComponent (g : standardArrowTerm k Q X →ₗ[𝒜] N) :
    liftArrow (arrowTermComponent g) =
      g ∘ₗ (standardArrowProjection k Q X).codRestrict _
        standardArrowProjection_mem_standardArrowTerm := by
  refine Finsupp.lhom_ext' fun ⟨i, j, b⟩ ↦ AlgebraTensorModule.ext fun x m ↦ ?_
  have h : (standardArrowProjection k Q X).codRestrict _
      standardArrowProjection_mem_standardArrowTerm (Finsupp.single ⟨i, j, b⟩ (x ⊗ₜ m)) =
      x • arrowGen b (vertexProjection k X i m) :=
    Subtype.ext (by simp [coe_arrowGen, Finsupp.smul_single, smul_tmul'])
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [liftArrow_single_tmul, coe_arrowTermComponent, h, map_smul]

/-- The components of the restriction of an extended family are the family. -/
private theorem arrowTermComponent_liftArrow
    (f : ∀ i j : Q, (i ⟶ j) → (vertexComponent k X i →ₗ[k] vertexComponent k N j))
    {i j : Q} (b : i ⟶ j) :
    arrowTermComponent ((liftArrow f).domRestrict (standardArrowTerm k Q X)) i j b = f i j b := by
  refine LinearMap.ext fun m ↦ Subtype.ext ?_
  rw [coe_arrowTermComponent, LinearMap.domRestrict_apply, coe_arrowGen, liftArrow_single_tmul,
    vertexProjection_apply_of_mem,
    vertexIdempotent_smul_eq_self_of_mem_vertexComponent (f i j b m).property]

variable (k Q X N) in
/-- **Maps out of the arrow term of the standard resolution** `⨁_{b : i ⟶ j} kQ eⱼ ⊗_k eᵢ X` are
the families of `k`-linear maps from the source component to the target component of each arrow:
a map `g` corresponds to the family `m ↦ g (eⱼ ⊗ m)` in the component of `b : i ⟶ j`. Over a
field these families are the arrow-map families `TauCeti.QuiverRep.HomArrow` between the
representations carried by `X` and `N`. -/
noncomputable def standardArrowTermHomEquiv :
    (standardArrowTerm k Q X →ₗ[𝒜] N) ≃ₗ[k]
      ∀ i j : Q, (i ⟶ j) → (vertexComponent k X i →ₗ[k] vertexComponent k N j) where
  toFun g := arrowTermComponent g
  invFun f := (liftArrow f).domRestrict _
  map_add' g g' := funext fun i ↦ funext fun j ↦ funext fun b ↦ LinearMap.ext fun m ↦
    Subtype.ext (by
      simp only [coe_arrowTermComponent, LinearMap.add_apply, Pi.add_apply, Submodule.coe_add])
  map_smul' c g := funext fun i ↦ funext fun j ↦ funext fun b ↦ LinearMap.ext fun m ↦
    Subtype.ext (by
      simp only [coe_arrowTermComponent, LinearMap.smul_apply, Pi.smul_apply, Submodule.coe_smul,
        RingHom.id_apply])
  left_inv g := by
    refine LinearMap.ext fun y ↦ ?_
    rw [LinearMap.domRestrict_apply, liftArrow_arrowTermComponent, LinearMap.comp_apply]
    exact congrArg g (Subtype.ext (mem_standardArrowTerm_iff.1 y.property))
  right_inv f := funext fun i ↦ funext fun j ↦ funext fun b ↦ arrowTermComponent_liftArrow f b

/-- The family of arrow maps of `g` sends `m ∈ eᵢ X` at `b : i ⟶ j` to `g (eⱼ ⊗ m)` in the
component of `b`. -/
@[simp]
theorem coe_standardArrowTermHomEquiv_apply (g : standardArrowTerm k Q X →ₗ[𝒜] N) {i j : Q}
    (b : i ⟶ j) (m : vertexComponent k X i) :
    Subtype.val (standardArrowTermHomEquiv k Q X N g i j b m) =
      g ⟨Finsupp.single ⟨i, j, b⟩ ((ε j : 𝒜) ⊗ₜ[k] (m : X)),
        single_vertexIdempotent_tmul_mem_standardArrowTerm b m.property⟩ :=
  (rfl)

/-- The map out of the arrow term with a given family of arrow maps sends `x ⊗ m` in the
component of `b : i ⟶ j` to `x • f_b (eᵢ m)`. -/
@[simp]
theorem standardArrowTermHomEquiv_symm_apply_single_tmul
    (f : ∀ i j : Q, (i ⟶ j) → (vertexComponent k X i →ₗ[k] vertexComponent k N j)) {i j : Q}
    (b : i ⟶ j) (x : 𝒜) (m : X)
    (h : Finsupp.single (⟨i, j, b⟩ : Σ i j : Q, i ⟶ j) (x ⊗ₜ[k] m) ∈ standardArrowTerm k Q X) :
    (standardArrowTermHomEquiv k Q X N).symm f ⟨Finsupp.single ⟨i, j, b⟩ (x ⊗ₜ[k] m), h⟩ =
      x • Subtype.val (f i j b (vertexProjection k X i m)) :=
  liftArrow_single_tmul f b x m

/-- **Postcomposition acts on the arrow maps**: the family of arrow maps of `h ∘ g` is that of `g`
followed by the restrictions of `h` to the vertex components. -/
theorem standardArrowTermHomEquiv_comp {N' : Type*} [AddCommGroup N'] [Module k N']
    [Module (pathAlgebra k Q) N'] [IsScalarTower k (pathAlgebra k Q) N']
    (h : N →ₗ[𝒜] N') (g : standardArrowTerm k Q X →ₗ[𝒜] N) {i j : Q} (b : i ⟶ j) :
    standardArrowTermHomEquiv k Q X N' (h ∘ₗ g) i j b =
      vertexComponentMap k h j ∘ₗ standardArrowTermHomEquiv k Q X N g i j b :=
  LinearMap.ext fun m ↦ Subtype.ext <| by
    simp only [coe_standardArrowTermHomEquiv_apply, LinearMap.comp_apply,
      coe_vertexComponentMap_apply]

end ArrowTerm

/-- **The standard resolution computes the arrowwise commutativity defects.** Under the
identifications of maps out of the two terms of the standard resolution with families of vertex
maps and of arrow maps, precomposition with the differential `x ⊗ m ↦ x b ⊗ m - x ⊗ b m` sends a
family `(fᵥ)` to `N(b) fᵢ - fⱼ X(b)` at the arrow `b : i ⟶ j`. -/
theorem standardArrowTermHomEquiv_comp_standardDifferential_apply
    (g : standardVertexTerm k Q X →ₗ[𝒜] N) {i j : Q} (b : i ⟶ j) :
    standardArrowTermHomEquiv k Q X N (g ∘ₗ standardDifferential k Q X) i j b =
      pathMap k N b.toPath ∘ₗ standardVertexTermHomEquiv k Q X N g i -
        standardVertexTermHomEquiv k Q X N g j ∘ₗ pathMap k X b.toPath := by
  refine LinearMap.ext fun m ↦ Subtype.ext ?_
  have h : standardDifferential k Q X (arrowGen b m) =
      (ofPath ⟨i, j, b.toPath⟩ : 𝒜) • vertexGen i m - vertexGen j (pathMap k X b.toPath m) :=
    Subtype.ext (by
      simp [coe_arrowGen, coe_vertexGen, smul_tmul'])
  have ha : (standardArrowTermHomEquiv k Q X N (g ∘ₗ standardDifferential k Q X) i j b m : N) =
      g (standardDifferential k Q X (arrowGen b m)) :=
    coe_standardArrowTermHomEquiv_apply _ b m
  have hv : ∀ (v : Q) (m' : vertexComponent k X v),
      (standardVertexTermHomEquiv k Q X N g v m' : N) = g (vertexGen v m') := fun v m' ↦
    coe_standardVertexTermHomEquiv_apply g v m'
  simp only [ha, hv, coe_pathMap_apply, h, LinearMap.sub_apply, LinearMap.comp_apply,
    Submodule.coe_sub, map_sub g, map_smul]

end HomEquiv

variable [Field k] {X N : Type t} [AddCommGroup X] [Module k X] [Module (pathAlgebra k Q) X]
  [IsScalarTower k (pathAlgebra k Q) X] [AddCommGroup N] [Module k N]
  [Module (pathAlgebra k Q) N] [IsScalarTower k (pathAlgebra k Q) N]

/-- **The standard resolution computes the Hom differential.** Under the identifications of maps
out of the two terms of the standard resolution with families of vertex maps and of arrow maps,
precomposition with the differential `x ⊗ m ↦ x b ⊗ m - x ⊗ b m` is the Hom differential
`(fᵥ) ↦ (N(b) fᵢ - fⱼ X(b))`. -/
@[simp]
theorem standardArrowTermHomEquiv_comp_standardDifferential
    (g : standardVertexTerm k Q X →ₗ[𝒜] N) :
    (standardArrowTermHomEquiv k Q X N (g ∘ₗ standardDifferential k Q X) :
      QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)) =
      QuiverRep.homDifferential (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)
        (standardVertexTermHomEquiv k Q X N g) := by
  funext i j b
  -- the Hom differential between the representations carried by modules, with path maps
  exact (standardArrowTermHomEquiv_comp_standardDifferential_apply g b).trans
    (QuiverRep.homDifferential_apply (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)
      (standardVertexTermHomEquiv k Q X N g) b).symm

section Ext

open Abelian
open scoped ModuleCat

variable [Small.{t} (pathAlgebra k Q)]

variable (k Q)

/-- The vertex term of the standard resolution of `X`, in the universe of `X`. -/
private noncomputable def vertexTermShrink (X : ModuleCat.{t} 𝒜) : ModuleCat.{t} 𝒜 :=
  ModuleCat.of 𝒜 (Shrink.{t} (standardVertexTerm k Q X))

/-- The small model of the vertex term is the vertex term. -/
private noncomputable def vertexTermShrinkEquiv (X : ModuleCat.{t} 𝒜) :
    (vertexTermShrink k Q X : Type t) ≃ₗ[𝒜] standardVertexTerm k Q X :=
  Shrink.linearEquiv 𝒜 (standardVertexTerm k Q X)

/-- The augmentation of the standard resolution on the small model of its vertex term. -/
private noncomputable def shrinkAugmentation (X : ModuleCat.{t} 𝒜) :
    (vertexTermShrink k Q X : Type t) →ₗ[𝒜] X :=
  standardAugmentation k Q X ∘ₗ (vertexTermShrinkEquiv k Q X).toLinearMap

variable {k Q}

private theorem shrinkAugmentation_apply (X : ModuleCat.{t} 𝒜)
    (x : (vertexTermShrink k Q X : Type t)) :
    shrinkAugmentation k Q X x = standardAugmentation k Q X (vertexTermShrinkEquiv k Q X x) := by
  rw [shrinkAugmentation, LinearMap.comp_apply, LinearEquiv.coe_coe]

private theorem shrinkAugmentation_surjective (X : ModuleCat.{t} 𝒜) :
    Function.Surjective (shrinkAugmentation k Q X) :=
  standardAugmentation_surjective.comp (vertexTermShrinkEquiv k Q X).surjective

/-- The differential of the standard resolution, into the small model of its vertex term. -/
private noncomputable def shrinkDifferential (X : ModuleCat.{t} 𝒜) :
    standardArrowTerm k Q X →ₗ[𝒜] (vertexTermShrink k Q X : Type t) :=
  (vertexTermShrinkEquiv k Q X).symm.toLinearMap ∘ₗ standardDifferential k Q X

/-- The arrow term of the standard resolution is the kernel of the augmentation on the small model
of the vertex term, through the differential: `TauCeti.PathAlgebra.standardArrowTermEquivKer`
transported along the small model. -/
private noncomputable def arrowTermEquivKer (X : ModuleCat.{t} 𝒜) :
    standardArrowTerm k Q X ≃ₗ[𝒜] LinearMap.ker (shrinkAugmentation k Q X) :=
  (standardArrowTermEquivKer k Q X).trans
    (((vertexTermShrinkEquiv k Q X).ofSubmodule' _).symm.trans
      (LinearEquiv.ofEq _ _ (LinearMap.ker_comp _ _).symm))

private theorem coe_arrowTermEquivKer_apply (X : ModuleCat.{t} 𝒜) (y : standardArrowTerm k Q X) :
    (arrowTermEquivKer X y : (vertexTermShrink k Q X : Type t)) = shrinkDifferential X y := by
  rw [arrowTermEquivKer, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  refine (LinearEquiv.coe_ofEq_apply _ _).trans ?_
  rw [LinearEquiv.ofSubmodule'_symm_apply, coe_standardArrowTermEquivKer_apply, shrinkDifferential,
    LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- The inclusion of the kernel of the shrunk augmentation is the differential, through the
identification of the kernel with the arrow term. -/
private theorem vertexTermShrinkEquiv_shortComplexKer_f (X : ModuleCat.{t} 𝒜)
    (x : (shrinkAugmentation k Q X).shortComplexKer.X₁) :
    vertexTermShrinkEquiv k Q X ((shrinkAugmentation k Q X).shortComplexKer.f.hom x) =
      standardDifferential k Q X ((arrowTermEquivKer X).symm x) := by
  obtain ⟨y, rfl⟩ := (arrowTermEquivKer X).surjective x
  simp only [ModuleCat.hom_ofHom, Submodule.coe_subtype, coe_arrowTermEquivKer_apply,
    LinearEquiv.symm_apply_apply, shrinkDifferential, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]

/-- The small model of the vertex term is projective. -/
private instance (X : ModuleCat.{t} 𝒜) :
    Projective (shrinkAugmentation k Q X).shortComplexKer.X₂ :=
  haveI : Module.Projective 𝒜 (vertexTermShrink k Q X : Type t) :=
    Module.Projective.of_equiv (vertexTermShrinkEquiv k Q X).symm
  ModuleCat.projective_of_categoryTheory_projective _

/-- Maps out of the kernel of the shrunk augmentation are families of arrow maps. -/
private noncomputable def kerHomEquiv (X N : ModuleCat.{t} 𝒜) :
    ((shrinkAugmentation k Q X).shortComplexKer.X₁ ⟶ N) ≃ₗ[k]
      QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N) :=
  ModuleCat.homLinearEquiv.trans ((LinearEquiv.congrLeft N k (arrowTermEquivKer X).symm).trans
    (standardArrowTermHomEquiv k Q X N))

/-- Maps out of the shrunk vertex term are families of vertex maps. -/
private noncomputable def vertexTermShrinkHomEquiv (X N : ModuleCat.{t} 𝒜) :
    ((shrinkAugmentation k Q X).shortComplexKer.X₂ ⟶ N) ≃ₗ[k]
      QuiverRep.HomVertex (quiverRepOfModule k Q X) (quiverRepOfModule k Q N) :=
  ModuleCat.homLinearEquiv.trans ((LinearEquiv.congrLeft N k (vertexTermShrinkEquiv k Q X)).trans
    (standardVertexTermHomEquiv k Q X N))

/-- Transporting a morphism of modules to a linear map out of an equivalent module precomposes it
with the inverse equivalence. -/
private theorem congrLeft_homLinearEquiv {R S : Type*} [Ring R] [CommRing S]
    {A B : ModuleCat.{t} R} [Module S B] [SMulCommClass R S B] {C : Type*} [AddCommMonoid C]
    [Module R C] (e : A ≃ₗ[R] C) (g : A ⟶ B) :
    LinearEquiv.congrLeft B S e (ModuleCat.homLinearEquiv (S := S) g) =
      g.hom ∘ₗ e.symm.toLinearMap :=
  LinearMap.ext fun y ↦ by
    rw [LinearEquiv.congrLeft_apply, ModuleCat.homLinearEquiv_apply]
    simp only [AddEquiv.toFun_eq_coe, LinearEquiv.arrowCongrAddEquiv_apply,
      LinearEquiv.refl_toLinearMap, LinearMap.id_comp, ModuleCat.homAddEquiv_apply]

private theorem kerHomEquiv_apply (X N : ModuleCat.{t} 𝒜)
    (g : (shrinkAugmentation k Q X).shortComplexKer.X₁ ⟶ N) :
    kerHomEquiv X N g = (standardArrowTermHomEquiv k Q X N
      (g.hom ∘ₗ (arrowTermEquivKer X).toLinearMap) :
        QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)) := by
  refine (LinearEquiv.trans_apply _).trans ((LinearEquiv.trans_apply _).trans ?_)
  exact congrArg (standardArrowTermHomEquiv k Q X N)
    ((congrLeft_homLinearEquiv (S := k) (A := (shrinkAugmentation k Q X).shortComplexKer.X₁)
      (arrowTermEquivKer X).symm g).trans (by rw [LinearEquiv.symm_symm]))

private theorem vertexTermShrinkHomEquiv_apply (X N : ModuleCat.{t} 𝒜)
    (g : (shrinkAugmentation k Q X).shortComplexKer.X₂ ⟶ N) :
    vertexTermShrinkHomEquiv X N g = (standardVertexTermHomEquiv k Q X N
      (g.hom ∘ₗ (vertexTermShrinkEquiv k Q X).symm.toLinearMap) :
        QuiverRep.HomVertex (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)) := by
  refine (LinearEquiv.trans_apply _).trans ((LinearEquiv.trans_apply _).trans ?_)
  exact congrArg (standardVertexTermHomEquiv k Q X N)
    (congrLeft_homLinearEquiv (S := k) (A := (shrinkAugmentation k Q X).shortComplexKer.X₂)
      (vertexTermShrinkEquiv k Q X) g)

private theorem kerHomEquiv_comp (X N : ModuleCat.{t} 𝒜)
    (g : (shrinkAugmentation k Q X).shortComplexKer.X₂ ⟶ N) :
    kerHomEquiv X N ((shrinkAugmentation k Q X).shortComplexKer.f ≫ g) =
      QuiverRep.homDifferential _ _ (vertexTermShrinkHomEquiv X N g) := by
  have h : ((shrinkAugmentation k Q X).shortComplexKer.f ≫ g).hom ∘ₗ
      (arrowTermEquivKer X).toLinearMap =
      (g.hom ∘ₗ (vertexTermShrinkEquiv k Q X).symm.toLinearMap) ∘ₗ standardDifferential k Q X :=
    LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, ModuleCat.hom_comp, LinearEquiv.coe_coe,
        ModuleCat.hom_ofHom, Submodule.coe_subtype, coe_arrowTermEquivKer_apply, shrinkDifferential]
  rw [kerHomEquiv_apply, vertexTermShrinkHomEquiv_apply,
    ← standardArrowTermHomEquiv_comp_standardDifferential, h]

private theorem map_range_leftComp (X N : ModuleCat.{t} 𝒜) :
    (Linear.leftComp k N (shrinkAugmentation k Q X).shortComplexKer.f).range.map
        (kerHomEquiv X N : _ →ₗ[k] _) =
      (QuiverRep.homDifferential (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)).range := by
  have h : (kerHomEquiv X N).toLinearMap ∘ₗ
      Linear.leftComp k N (shrinkAugmentation k Q X).shortComplexKer.f =
      QuiverRep.homDifferential (quiverRepOfModule k Q X) (quiverRepOfModule k Q N) ∘ₗ
        (vertexTermShrinkHomEquiv X N).toLinearMap :=
    LinearMap.ext (kerHomEquiv_comp X N)
  rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- Postcomposition acts on the arrow maps of a map out of the kernel of the shrunk augmentation
through the morphism of representations it carries. -/
private theorem kerHomEquiv_comp_right (X : ModuleCat.{t} 𝒜) {N N' : ModuleCat.{t} 𝒜} (h : N ⟶ N')
    (g : (shrinkAugmentation k Q X).shortComplexKer.X₁ ⟶ N) :
    kerHomEquiv X N' (g ≫ h) =
      QuiverRep.homArrowMap (𝟙 _) (quiverRepHomOfModule k Q h.hom) (kerHomEquiv X N g) := by
  funext i j b
  rw [QuiverRep.homArrowMap_apply, QuiverRep.homVertex_id, LinearMap.comp_id, kerHomEquiv_apply,
    kerHomEquiv_apply, ModuleCat.hom_comp, LinearMap.comp_assoc, standardArrowTermHomEquiv_comp]
  -- the vertex component of the morphism carried by `h` is the restriction of `h`
  refine congrArg (· ∘ₗ _) (LinearMap.ext fun m ↦ ?_)
  exact ((QuiverRep.homVertex_apply (quiverRepOfModule k Q N) (quiverRepOfModule k Q N')
    (quiverRepHomOfModule k Q h.hom) j m).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (quiverRepHomOfModule_app k Q h.hom j))
      m)).symm

end Ext

end PathAlgebra

namespace PathAlgebra

open Abelian
open scoped ModuleCat

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Finite Q] [Small.{t} (pathAlgebra k Q)]

/-- The path algebra, in this file. -/
local notation "𝒜" => pathAlgebra k Q

variable (k Q) in
/-- The vertex term `⨁ᵥ kQ eᵥ ⊗_k eᵥ X` of the standard resolution of a module `X` over the path
algebra `kQ`, as a module in the universe of `X`: a small model, which exists because the path
algebra is `t`-small. Its construction is not part of the interface. -/
noncomputable def smallStandardVertexTerm (X : ModuleCat.{t} 𝒜) : ModuleCat.{t} 𝒜 :=
  let := Fintype.ofFinite Q
  vertexTermShrink k Q X

variable (k Q) in
/-- The augmentation `x ⊗ m ↦ x m` of the standard resolution, on the small model of its vertex
term. -/
noncomputable def smallStandardAugmentation (X : ModuleCat.{t} 𝒜) :
    smallStandardVertexTerm k Q X ⟶ X :=
  let := Fintype.ofFinite Q
  ModuleCat.ofHom (shrinkAugmentation k Q X)

variable (k Q) in
/-- **The standard presentation** of a module `X` over the path algebra `kQ`, in
`ModuleCat.{t} kQ`: the short exact sequence `0 → K → P → X → 0` of the augmentation of the small
vertex term `P` of the standard resolution and its kernel `K`, which is the arrow term through the
differential. Its middle term is projective, so it computes `Ext¹(X, -)`; maps out of `K` are
arrow-map families (`TauCeti.PathAlgebra.standardPresentationHomEquiv`). -/
noncomputable abbrev standardPresentation (X : ModuleCat.{t} 𝒜) : ShortComplex (ModuleCat.{t} 𝒜) :=
  (smallStandardAugmentation k Q X).hom.shortComplexKer

variable (k Q) in
/-- The standard presentation is short exact. -/
theorem shortExact_standardPresentation (X : ModuleCat.{t} 𝒜) :
    (standardPresentation k Q X).ShortExact :=
  let := Fintype.ofFinite Q
  LinearMap.shortExact_shortComplexKer (shrinkAugmentation_surjective X)

/-- The middle term of the standard presentation is projective. -/
instance (X : ModuleCat.{t} 𝒜) : Projective (standardPresentation k Q X).X₂ :=
  let := Fintype.ofFinite Q
  inferInstanceAs (Projective (shrinkAugmentation k Q X).shortComplexKer.X₂)

variable (k Q) in
/-- **Maps out of the kernel term of the standard presentation are arrow-map families**: through
the identification of the kernel with the arrow term of the standard resolution, a map corresponds
to the family `m ↦ g (eⱼ ⊗ m)` at each arrow `b : i ⟶ j`
(`TauCeti.PathAlgebra.standardArrowTermHomEquiv`). -/
noncomputable def standardPresentationHomEquiv (X N : ModuleCat.{t} 𝒜) :
    ((standardPresentation k Q X).X₁ ⟶ N) ≃ₗ[k]
      QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N) :=
  let := Fintype.ofFinite Q
  kerHomEquiv X N

/-- **Postcomposition acts on the arrow maps** of a map out of the kernel term of the standard
presentation through the morphism of representations it carries. -/
theorem standardPresentationHomEquiv_comp (X : ModuleCat.{t} 𝒜) {N N' : ModuleCat.{t} 𝒜}
    (h : N ⟶ N') (g : (standardPresentation k Q X).X₁ ⟶ N) :
    standardPresentationHomEquiv k Q X N' (g ≫ h) =
      QuiverRep.homArrowMap (𝟙 _) (quiverRepHomOfModule k Q h.hom)
        (standardPresentationHomEquiv k Q X N g) :=
  let := Fintype.ofFinite Q
  kerHomEquiv_comp_right X h g

/-- The arrow-map families of the maps out of the kernel term of the standard presentation that
extend to its middle term are the image of the Hom differential. -/
private theorem map_range_standardPresentationHomEquiv (X N : ModuleCat.{t} 𝒜) :
    (Linear.leftComp k N (standardPresentation k Q X).f).range.map
        (standardPresentationHomEquiv k Q X N : _ →ₗ[k] _) =
      (QuiverRep.homDifferential (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)).range :=
  let := Fintype.ofFinite Q
  map_range_leftComp X N

variable (k Q) in
/-- **The cokernel of the Hom differential is `Ext¹`.** For modules `X` and `N` over the path
algebra `kQ` of a quiver with finitely many vertices over a field, the cokernel of the Hom
differential `(fᵥ) ↦ (N(b) fᵢ - fⱼ X(b))` between the representations they carry is `k`-linearly
`Ext¹(X, N)`. There is no finiteness or acyclicity hypothesis on the quiver beyond the finite
vertex set, and the modules may be infinite-dimensional; the path algebra is assumed `t`-small,
so that `Ext` is defined in `ModuleCat.{t} kQ`. It is the Hom-cokernel computation of `Ext¹`
(`TauCeti.homCokernelEquivExt`) on the standard presentation, whose Hom differential is the Hom
differential of the representations. -/
noncomputable def homDifferentialCokerEquivExt (X N : ModuleCat.{t} 𝒜) :
    (QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N) ⧸
      (QuiverRep.homDifferential (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)).range) ≃ₗ[k]
      Ext X N 1 :=
  (Submodule.Quotient.equiv _ _ (standardPresentationHomEquiv k Q X N)
    (map_range_standardPresentationHomEquiv X N)).symm.trans
    (homCokernelEquivExt k (shortExact_standardPresentation k Q X) N)

/-- The comparison on the class of the arrow maps of a map out of the kernel term of the standard
presentation is the class of that map in the Hom cokernel of the presentation. -/
private theorem homDifferentialCokerEquivExt_mk_standardPresentationHomEquiv
    (X N : ModuleCat.{t} 𝒜) (g : (standardPresentation k Q X).X₁ ⟶ N) :
    homDifferentialCokerEquivExt k Q X N
        (Submodule.Quotient.mk (standardPresentationHomEquiv k Q X N g)) =
      homCokernelEquivExt k (shortExact_standardPresentation k Q X) N
        (Submodule.Quotient.mk g) := by
  rw [homDifferentialCokerEquivExt, LinearEquiv.trans_apply, Submodule.Quotient.equiv_symm,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- **The comparison with `Ext¹` on representatives**: the class of an arrow-map family is the
extension class of the standard presentation pushed forward along the map out of its kernel term
with that family of arrow maps. -/
@[simp]
theorem homDifferentialCokerEquivExt_mk (X N : ModuleCat.{t} 𝒜)
    (φ : QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)) :
    homDifferentialCokerEquivExt k Q X N (Submodule.Quotient.mk φ) =
      (shortExact_standardPresentation k Q X).extClass.comp
        (Ext.mk₀ ((standardPresentationHomEquiv k Q X N).symm φ)) (add_zero 1) := by
  obtain ⟨g, rfl⟩ := (standardPresentationHomEquiv k Q X N).surjective φ
  rw [homDifferentialCokerEquivExt_mk_standardPresentationHomEquiv, homCokernelEquivExt_mk,
    LinearEquiv.symm_apply_apply]

/-- **The comparison with `Ext¹` is natural in the target module**: postcomposing arrow maps with
the morphism of representations carried by `h : N ⟶ N'` corresponds to pushing extension classes
forward along `h`. -/
@[simp]
theorem homDifferentialCokerEquivExt_homDifferentialCokerMap (X : ModuleCat.{t} 𝒜)
    {N N' : ModuleCat.{t} 𝒜} (h : N ⟶ N')
    (x : QuiverRep.HomArrow (quiverRepOfModule k Q X) (quiverRepOfModule k Q N) ⧸
      (QuiverRep.homDifferential (quiverRepOfModule k Q X) (quiverRepOfModule k Q N)).range) :
    homDifferentialCokerEquivExt k Q X N'
        (QuiverRep.homDifferentialCokerMap (𝟙 _) (quiverRepHomOfModule k Q h.hom) x) =
      (homDifferentialCokerEquivExt k Q X N x).comp (Ext.mk₀ h) (add_zero 1) := by
  induction x using Submodule.Quotient.induction_on with
  | _ φ =>
    obtain ⟨g, rfl⟩ := (standardPresentationHomEquiv k Q X N).surjective φ
    rw [QuiverRep.homDifferentialCokerMap_mk, ← standardPresentationHomEquiv_comp,
      homDifferentialCokerEquivExt_mk_standardPresentationHomEquiv,
      homDifferentialCokerEquivExt_mk_standardPresentationHomEquiv,
      ← homCokernelEquivExt_naturality, HomCokernel.map_mk]

end PathAlgebra

namespace PathAlgebra

/-! ### The standard presentation in terms of the standard resolution

These identifications hold for any enumeration of the vertices. -/

open scoped ModuleCat

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Fintype Q]
  [Small.{t} (pathAlgebra k Q)]

/-- The path algebra, in this file. -/
local notation "𝒜" => pathAlgebra k Q

variable (k Q) in
/-- The small model of the vertex term of the standard resolution is the vertex term. Any
enumeration of the vertices may be used to form the vertex term, which does not depend on it. -/
noncomputable def smallStandardVertexTermEquiv (X : ModuleCat.{t} 𝒜) :
    smallStandardVertexTerm k Q X ≃ₗ[𝒜] standardVertexTerm k Q X :=
  (@vertexTermShrinkEquiv k Q _ (Fintype.ofFinite Q) _ _ X).trans
    (LinearEquiv.ofEq _ _ (by rw [Subsingleton.elim (Fintype.ofFinite Q) ‹_›]))

variable (k Q) in
/-- The kernel term of the standard presentation is the arrow term of the standard resolution;
the inclusion of the kernel term is the differential
(`TauCeti.PathAlgebra.smallStandardVertexTermEquiv_standardPresentation_f`). -/
noncomputable def standardPresentationX₁Equiv (X : ModuleCat.{t} 𝒜) :
    (standardPresentation k Q X).X₁ ≃ₗ[𝒜] standardArrowTerm k Q X :=
  (@arrowTermEquivKer k Q _ (Fintype.ofFinite Q) _ _ X).symm.trans
    (LinearEquiv.ofEq _ _ (by rw [Subsingleton.elim (Fintype.ofFinite Q) ‹_›]))

omit [Quiver Q] in
/-- The standard presentation is built from the enumeration `Fintype.ofFinite Q` of the vertices,
and the statements below use the ambient one; since `Fintype Q` is a subsingleton, the ambient
enumeration may be substituted by `obtain ⟨_, rfl⟩ := exists_finite_eq_fintypeOfFinite (Q := Q)`.
The witness of `Finite Q` is kept separate from the ambient enumeration, so that substituting the
latter is possible. After the substitution no local `Fintype Q` instance remains, so the proofs
reinstate `Fintype.ofFinite Q` with `let` to elaborate the private constructions of the small
model, as the definitions of the standard presentation do. -/
private theorem exists_finite_eq_fintypeOfFinite :
    ∃ _ : Finite Q, ‹Fintype Q› = Fintype.ofFinite Q :=
  ⟨Finite.of_fintype Q, Subsingleton.elim _ _⟩

/-- The augmentation on the small model of the vertex term is the augmentation of the standard
resolution. -/
theorem standardAugmentation_smallStandardVertexTermEquiv (X : ModuleCat.{t} 𝒜)
    (x : smallStandardVertexTerm k Q X) :
    standardAugmentation k Q X (smallStandardVertexTermEquiv k Q X x) =
      smallStandardAugmentation k Q X x := by
  obtain ⟨_, rfl⟩ := exists_finite_eq_fintypeOfFinite (Q := Q)
  let := Fintype.ofFinite Q
  simp only [smallStandardVertexTermEquiv, LinearEquiv.ofEq_rfl, LinearEquiv.trans_refl]
  -- the small augmentation is by definition the shrunk augmentation, as a morphism of modules
  exact (shrinkAugmentation_apply X x).symm

/-- The inclusion of the kernel term of the standard presentation is the differential of the
standard resolution. -/
theorem smallStandardVertexTermEquiv_standardPresentation_f (X : ModuleCat.{t} 𝒜)
    (x : (standardPresentation k Q X).X₁) :
    smallStandardVertexTermEquiv k Q X ((standardPresentation k Q X).f.hom x) =
      standardDifferential k Q X (standardPresentationX₁Equiv k Q X x) := by
  obtain ⟨_, rfl⟩ := exists_finite_eq_fintypeOfFinite (Q := Q)
  let := Fintype.ofFinite Q
  simp only [smallStandardVertexTermEquiv, standardPresentationX₁Equiv, LinearEquiv.ofEq_rfl,
    LinearEquiv.trans_refl]
  -- the standard presentation is by definition the kernel complex of the shrunk augmentation
  exact vertexTermShrinkEquiv_shortComplexKer_f X x

/-- **The arrow maps of a map out of the kernel term of the standard presentation** are those of
the corresponding map out of the arrow term of the standard resolution
(`TauCeti.PathAlgebra.coe_standardArrowTermHomEquiv_apply`): `m ↦ g (eⱼ ⊗ m)` at each arrow
`b : i ⟶ j`. -/
theorem standardPresentationHomEquiv_apply (X N : ModuleCat.{t} 𝒜)
    (g : (standardPresentation k Q X).X₁ ⟶ N) :
    standardPresentationHomEquiv k Q X N g = standardArrowTermHomEquiv k Q X N
      (g.hom ∘ₗ (standardPresentationX₁Equiv k Q X).symm.toLinearMap) := by
  obtain ⟨_, rfl⟩ := exists_finite_eq_fintypeOfFinite (Q := Q)
  let := Fintype.ofFinite Q
  simp only [standardPresentationX₁Equiv, LinearEquiv.ofEq_rfl, LinearEquiv.trans_refl]
  -- the equivalence of the standard presentation is by definition that of the shrunk kernel
  exact kerHomEquiv_apply X N g

end PathAlgebra

namespace QuiverRep

open Abelian
open scoped ModuleCat

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q] [Finite Q]
  [Small.{t} (pathAlgebra k Q)]

omit [Small.{t} (pathAlgebra k Q)] in
/-- A representation is isomorphic to the representation carried by the module it corresponds to:
the unit of the equivalence of representations with modules, whose inverse is
`TauCeti.quiverRepFunctor`. -/
noncomputable def isoQuiverRepOfModule (P : QuiverRep.{u, v, w, t} k Q) :
    P ≅ quiverRepOfModule k Q ((quiverRepEquivalence k Q).functor.obj P) :=
  ((quiverRepEquivalence k Q).changeInverse
    (eqToIso (quiverRepEquivalence_inverse k Q))).unitIso.app P

omit [Small.{t} (pathAlgebra k Q)] in
/-- The isomorphisms of representations with the representations carried by the corresponding
modules are natural. -/
private theorem isoQuiverRepOfModule_hom_naturality {N N' : QuiverRep.{u, v, w, t} k Q}
    (h : N ⟶ N') :
    h ≫ (isoQuiverRepOfModule N').hom =
      (isoQuiverRepOfModule N).hom ≫
        quiverRepHomOfModule k Q ((quiverRepEquivalence k Q).functor.map h).hom :=
  ((quiverRepEquivalence k Q).changeInverse
    (eqToIso (quiverRepEquivalence_inverse k Q))).unitIso.hom.naturality h

/-- **The cokernel of the Hom differential of two representations is `Ext¹`** of the
corresponding modules over the path algebra. For representations `M` and `N` of a quiver with
finitely many vertices over a field, whose path algebra is small in the universe `t` of the vertex
spaces, `HomArrow M N` modulo the image of the Hom differential `(fᵥ) ↦ (N(b) fᵢ - fⱼ M(b))` is
`k`-linearly isomorphic to `Ext¹(M, N)`, computed in `ModuleCat.{t}` of the path algebra. There is
no acyclicity hypothesis, and the vertex spaces may be infinite-dimensional. It is
`TauCeti.PathAlgebra.homDifferentialCokerEquivExt` transported along the isomorphisms of `M` and
`N` with the representations carried by the corresponding modules. -/
noncomputable def homDifferentialCokerEquivModuleExt (M N : QuiverRep.{u, v, w, t} k Q) :
    (HomArrow M N ⧸ (homDifferential M N).range) ≃ₗ[k]
      Ext ((quiverRepEquivalence k Q).functor.obj M)
        ((quiverRepEquivalence k Q).functor.obj N) 1 :=
  (homDifferentialCokerCongr (isoQuiverRepOfModule M) (isoQuiverRepOfModule N)).trans
    (PathAlgebra.homDifferentialCokerEquivExt k Q _ _)

/-- **The comparison with `Ext¹` on representatives**: the class of an arrow-map family is the
extension class of the standard presentation of the module corresponding to `M`, pushed forward
along the map out of its kernel term whose arrow maps are the family transported to the
representations carried by the modules. -/
@[simp]
theorem homDifferentialCokerEquivModuleExt_mk (M N : QuiverRep.{u, v, w, t} k Q)
    (φ : HomArrow M N) :
    homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk φ) =
      (PathAlgebra.shortExact_standardPresentation k Q _).extClass.comp
        (Ext.mk₀ ((PathAlgebra.standardPresentationHomEquiv k Q _ _).symm
          (homArrowCongr (isoQuiverRepOfModule M) (isoQuiverRepOfModule N) φ))) (add_zero 1) := by
  rw [homDifferentialCokerEquivModuleExt, LinearEquiv.trans_apply, homDifferentialCokerCongr_mk,
    PathAlgebra.homDifferentialCokerEquivExt_mk]

/-- **The comparison with `Ext¹` is natural in the target representation**: postcomposing arrow
maps with `h : N ⟶ N'` corresponds to pushing extension classes forward along the morphism of
modules corresponding to `h`. -/
@[simp]
theorem homDifferentialCokerEquivModuleExt_homDifferentialCokerMap
    (M : QuiverRep.{u, v, w, t} k Q) {N N' : QuiverRep.{u, v, w, t} k Q} (h : N ⟶ N')
    (x : HomArrow M N ⧸ (homDifferential M N).range) :
    homDifferentialCokerEquivModuleExt M N' (homDifferentialCokerMap (𝟙 M) h x) =
      (homDifferentialCokerEquivModuleExt M N x).comp
        (Ext.mk₀ ((quiverRepEquivalence k Q).functor.map h)) (add_zero 1) := by
  have key : (homDifferentialCokerCongr (isoQuiverRepOfModule M)
      (isoQuiverRepOfModule N')).toLinearMap ∘ₗ homDifferentialCokerMap (𝟙 M) h =
      homDifferentialCokerMap (𝟙 _)
        (quiverRepHomOfModule k Q ((quiverRepEquivalence k Q).functor.map h).hom) ∘ₗ
        (homDifferentialCokerCongr (isoQuiverRepOfModule M)
          (isoQuiverRepOfModule N)).toLinearMap := by
    rw [homDifferentialCokerCongr_toLinearMap, homDifferentialCokerCongr_toLinearMap,
      homDifferentialCokerMap_comp, homDifferentialCokerMap_comp, Category.id_comp,
      Category.comp_id, isoQuiverRepOfModule_hom_naturality]
  have hx := LinearMap.congr_fun key x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx
  simp only [homDifferentialCokerEquivModuleExt, LinearEquiv.trans_apply]
  rw [hx, PathAlgebra.homDifferentialCokerEquivExt_homDifferentialCokerMap]

/-- **The cokernel of the Hom differential of two representations is isomorphic to `Ext¹`** of
the corresponding modules over the path algebra, when the path algebra is small in the universe
of the vertex spaces; the existence form of
`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt`. -/
theorem nonempty_homDifferential_coker_linearEquiv_ext (M N : QuiverRep.{u, v, w, t} k Q) :
    Nonempty ((HomArrow M N ⧸ (homDifferential M N).range) ≃ₗ[k]
      Ext ((quiverRepEquivalence k Q).functor.obj M)
        ((quiverRepEquivalence k Q).functor.obj N) 1) :=
  ⟨homDifferentialCokerEquivModuleExt M N⟩

/-- **The Euler form is `dim Hom - dim Ext¹`.** For pointwise finite-dimensional representations
`M` and `N` of a finite quiver over a field, `⟨dim M, dim N⟩ = dim Hom(M, N) - dim Ext¹(M, N)`,
both dimensions cast to `ℤ`, with `Ext¹` computed in `ModuleCat.{t}` of the path algebra, which is
assumed small in the universe `t` of the vertex spaces. The quiver may have oriented cycles, where
the path algebra is infinite-dimensional. -/
theorem eulerForm_eq_finrank_hom_sub_finrank_ext [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    (M N : QuiverRep.{u, v, w, t} k Q) (hM : ∀ i : Q, FiniteDimensional k (M.obj i))
    (hN : ∀ i : Q, FiniteDimensional k (N.obj i)) :
    eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector N i : ℤ)) =
      (Module.finrank k (M ⟶ N) : ℤ) -
        Module.finrank k (Ext ((quiverRepEquivalence k Q).functor.obj M)
          ((quiverRepEquivalence k Q).functor.obj N) 1) := by
  rw [eulerForm_eq_finrank_hom_sub_finrank_coker M N hM hN,
    (homDifferentialCokerEquivModuleExt M N).finrank_eq]

end QuiverRep

end TauCeti
