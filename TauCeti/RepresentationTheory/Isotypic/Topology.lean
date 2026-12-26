/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import TauCeti.RepresentationTheory.Isotypic.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Continuous.AsAlgebraHom

/-!
# The isotypic decomposition is topological

Let `ρ` be a representation of a monoid `G` on a topological vector space `V` over a field `k`,
acting by continuous operators, and let `σ i` be finitely many pairwise inequivalent absolutely
irreducible representations on spaces `W i`. If `ρ` is semisimple and each of its irreducible
subrepresentations is equivalent to some `σ i`, evaluation identifies `⨁ i, Hom_G(σ i, ρ) ⊗ W i`
with `V` (`Representation.evalDirectSumEquiv`). This file shows that this identification is a
homeomorphism when each multiplicity space `Hom_G(σ i, ρ)` carries the subspace topology of
`Hom_k(W i, V)`. This is the form in which the spaces of functions, differentials and cohomology
of a tower of coverings with a finite group of deck transformations, which are Fréchet spaces, are
decomposed by the irreducible representations of that group.

The multiplicity space is realised as the subspace `Representation.multiplicitySpace ρ σ` of the
functions `W → V` underlying the intertwining maps, with the topology of pointwise convergence;
for finite-dimensional `W` this is the topology of `Hom_k(W, V)`, convergence on a basis. After the
choice of a basis `b` of `W`, the tensor product `Hom_G(σ, ρ) ⊗ W` is the product of `dim W`
copies of `Hom_G(σ, ρ)`, and evaluation becomes `F ↦ ∑ j, F j (b j)`.

No completeness, local convexity or Hausdorff property of `V` is used, nor any topology on `k`:
the inverse of evaluation is given by elements of the monoid algebra `k[G]`, which act on `V` by
finite combinations of the continuous operators `ρ g`
(`Representation.continuous_asAlgebraHom`).

* **The isotypic components.** For pairwise inequivalent finite-dimensional irreducible `σ i`,
  there are `e i ∈ k[G]` acting as the identity on `σ i` and as zero on `σ j` for `j ≠ i`
  (`IsSemisimpleModule.exists_forall_smul_eq_ite`, applied to the semisimple `k[G]`-module
  `∏ j, σ j`). They act in the same way on the isotypic components of `ρ`
  (`Representation.asAlgebraHom_apply_of_mem_isotypicComponent`), so the projection of `V` onto
  its `σ i`-isotypic component is the continuous operator `ρ(e i)`. Hence `V` is the topological
  direct sum of its isotypic components (`Representation.piIsotypicComponentEquivL`), whose
  underlying linear equivalence is `iSupIndep.linearEquiv`.
* **The multiplicity spaces.** For an absolutely irreducible `σ`, the linear equivalence is
  `Representation.evalTensorEquiv` written in the basis `b`. Choose `a ∈ k[G]` acting on `W` as
  the rank-one map `u ↦ (b.coord j u) • w`. On a vector `x = ∑ l, F l (b l)` of the
  `σ`-isotypic component it gives `ρ(a) x = F j w`. So the coordinates of `x` depend continuously
  on `x`, and the isotypic component is homeomorphic to `dim W` copies of the multiplicity space
  (`Representation.piMultiplicitySpaceEquivIsotypicComponentL`).

Combining the two gives the topological isotypic decomposition
`Representation.piMultiplicitySpaceEquivL`. A continuous intertwining map acts continuously on the
multiplicity spaces (`Representation.IntertwiningMap.mapMultiplicitySpace`), compatibly with
identities and composition, and the decomposition is natural for it
(`Representation.IntertwiningMap.apply_piMultiplicitySpaceEquivL`); in particular a second
continuous action on `V` commuting with `ρ` acts continuously on each multiplicity space.

## Main definitions

* `Representation.multiplicitySpace ρ σ`: the multiplicity space `Hom_G(σ, ρ)` as a subspace of
  the functions `W → V`.
* `Representation.IntertwiningMap.mapMultiplicitySpace`: the continuous map of multiplicity spaces
  induced by a continuous intertwining map.
* `Representation.piIsotypicComponentEquivL`: `V` is the topological direct sum of its isotypic
  components.
* `Representation.piMultiplicitySpaceEquivIsotypicComponentL`: an isotypic component is
  homeomorphic to `dim W` copies of its multiplicity space.
* `Representation.piMultiplicitySpaceEquivL`: **the topological isotypic decomposition**
  `∏ i, Hom_G(σ i, ρ) ^ dim (W i) ≃L V`.

## Main statements

* `Representation.piIsotypicComponentEquivL_symm_apply_of_mem`: the inverse of the sum map sends a
  vector of one isotypic component to the family supported at that component.
* `Representation.piMultiplicitySpaceEquivIsotypicComponentL_symm_apply` and
  `Representation.piMultiplicitySpaceEquivL_symm_apply`: the coordinates of a generator `φ w`.
* `Representation.IntertwiningMap.apply_coe_piMultiplicitySpaceEquivIsotypicComponentL` and
  `Representation.IntertwiningMap.apply_piMultiplicitySpaceEquivL`: naturality in `ρ`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), §2.6.
* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), the convention before Théorème 1.2.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section MultiplicitySpace

variable {k G V V' V'' W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid V'] [Module k V'] [AddCommMonoid V''] [Module k V''] [AddCommMonoid W]
  [Module k W] (ρ : Representation k G V) (σ : Representation k G W)

/-- **The multiplicity space as a space of functions.** The multiplicity space `Hom_G(σ, ρ)`,
realised as the subspace of `W → V` formed by the functions underlying the intertwining maps from
`σ` to `ρ`. When `V` is a topological space it carries the topology of pointwise convergence,
which for finite-dimensional `W` is the subspace topology of `Hom_k(W, V)`. -/
def multiplicitySpace : Submodule k (W → V) :=
  LinearMap.range (LinearMap.ltoFun k W V k ∘ₗ IntertwiningMap.toLinearMapl σ ρ)

variable {ρ σ}

theorem mem_multiplicitySpace_iff {f : W → V} :
    f ∈ ρ.multiplicitySpace σ ↔ ∃ φ : IntertwiningMap σ ρ, ⇑φ = f := by
  simp [multiplicitySpace]

@[simp]
theorem coe_mem_multiplicitySpace (φ : IntertwiningMap σ ρ) : ⇑φ ∈ ρ.multiplicitySpace σ :=
  mem_multiplicitySpace_iff.2 ⟨φ, rfl⟩

variable (ρ σ) in
/-- The intertwining maps `σ → ρ` are the multiplicity space, through their underlying
functions. -/
noncomputable def intertwiningMapEquivMultiplicitySpace :
    IntertwiningMap σ ρ ≃ₗ[k] ρ.multiplicitySpace σ :=
  LinearEquiv.ofInjective (LinearMap.ltoFun k W V k ∘ₗ IntertwiningMap.toLinearMapl σ ρ)
    fun _ _ h ↦ IntertwiningMap.ext (LinearMap.ext (congrFun h))

@[simp]
theorem coe_intertwiningMapEquivMultiplicitySpace_apply (φ : IntertwiningMap σ ρ) :
    (intertwiningMapEquivMultiplicitySpace ρ σ φ : W → V) = φ :=
  (rfl)

@[simp]
theorem coe_intertwiningMapEquivMultiplicitySpace_symm_apply (f : ρ.multiplicitySpace σ) :
    ⇑((intertwiningMapEquivMultiplicitySpace ρ σ).symm f) = f :=
  congrArg Subtype.val ((intertwiningMapEquivMultiplicitySpace ρ σ).apply_symm_apply f)

variable [TopologicalSpace V] [TopologicalSpace V'] [TopologicalSpace V'']
  {ρ' : Representation k G V'} {ρ'' : Representation k G V''}

variable (σ) in
/-- **A continuous intertwining map acts continuously on multiplicity spaces**: composition with
`φ : ρ → ρ'` maps the multiplicity space of `σ` in `ρ` to that in `ρ'`. -/
noncomputable def IntertwiningMap.mapMultiplicitySpace (φ : IntertwiningMap ρ ρ')
    (hφ : Continuous φ) : ρ.multiplicitySpace σ →L[k] ρ'.multiplicitySpace σ :=
  (ContinuousLinearMap.piMap fun _ : W ↦ (⟨φ.toLinearMap, hφ⟩ : V →L[k] V')).restrict
    fun f hf ↦ by
      obtain ⟨ψ, rfl⟩ := mem_multiplicitySpace_iff.1 hf
      exact coe_mem_multiplicitySpace (φ.comp ψ)

@[simp]
theorem IntertwiningMap.coe_mapMultiplicitySpace_apply (φ : IntertwiningMap ρ ρ')
    (hφ : Continuous φ) (f : ρ.multiplicitySpace σ) :
    (φ.mapMultiplicitySpace σ hφ f : W → V') = φ ∘ f :=
  (rfl)

@[simp]
theorem IntertwiningMap.mapMultiplicitySpace_id :
    (IntertwiningMap.id ρ).mapMultiplicitySpace σ continuous_id = ContinuousLinearMap.id k _ :=
  (rfl)

theorem IntertwiningMap.mapMultiplicitySpace_comp (φ' : IntertwiningMap ρ' ρ'')
    (φ : IntertwiningMap ρ ρ') (hφ' : Continuous φ') (hφ : Continuous φ) :
    (φ'.comp φ).mapMultiplicitySpace σ (hφ'.comp hφ) =
      (φ'.mapMultiplicitySpace σ hφ').comp (φ.mapMultiplicitySpace σ hφ) :=
  (rfl)

end MultiplicitySpace

section Coordinates

variable {k G V W κ : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
  [Fintype κ]

/-- An element of `k[G]` acting on `W` by the rank-one map `u ↦ (b.coord j u) • w` reads off the
value at `w` of the `j`-th coordinate of a vector `∑ l, F l (b l)` of the isotypic component. -/
private theorem asAlgebraHom_apply_sum (b : Module.Basis κ k W) {a : k[G]} {j : κ} {w : W}
    (ha : σ.asAlgebraHom a = (b.coord j).smulRight w) (F : κ → ρ.multiplicitySpace σ) :
    ρ.asAlgebraHom a (∑ l, (F l : W → V) (b l)) = (F j : W → V) w := by
  classical
  rw [map_sum, Finset.sum_eq_single j]
  · obtain ⟨φ, hφ⟩ := mem_multiplicitySpace_iff.1 (F j).property
    rw [← hφ, ← IntertwiningMap.apply_asAlgebraHom, ha]
    simp
  · intro l _ hl
    obtain ⟨φ, hφ⟩ := mem_multiplicitySpace_iff.1 (F l).property
    rw [← hφ, ← IntertwiningMap.apply_asAlgebraHom, ha]
    simp [Module.Basis.coord_apply, hl]
  · simp

end Coordinates

section Topology

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

section Single

variable {W κ : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W} [Fintype κ]

variable (ρ) in
/-- The linear equivalence underlying
`Representation.piMultiplicitySpaceEquivIsotypicComponentL`: `Representation.evalTensorEquiv`
with `Hom_G(σ, ρ) ⊗ W` written in the basis `b`. -/
private noncomputable def piMultiplicitySpaceEquivIsotypicComponent
    (hσ : σ.IsAbsolutelyIrreducible) (b : Module.Basis κ k W) :
    (κ → ρ.multiplicitySpace σ) ≃ₗ[k] ρ.isotypicComponent σ :=
  haveI := Classical.decEq κ
  LinearEquiv.piCongrRight (fun _ ↦ (intertwiningMapEquivMultiplicitySpace ρ σ).symm) ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite k _ κ).symm ≪≫ₗ
    (TensorProduct.equivFinsuppOfBasisRight b).symm ≪≫ₗ (ρ.evalTensorEquiv hσ).toLinearEquiv ≪≫ₗ
    LinearEquiv.ofEq _ _ (Submodule.ext fun _ ↦ mem_isotypicComponentSubrep ρ σ)

private theorem piMultiplicitySpaceEquivIsotypicComponent_apply (hσ : σ.IsAbsolutelyIrreducible)
    (b : Module.Basis κ k W) (F : κ → ρ.multiplicitySpace σ) :
    (ρ.piMultiplicitySpaceEquivIsotypicComponent hσ b F : V) = ∑ j, (F j : W → V) (b j) := by
  simp [piMultiplicitySpaceEquivIsotypicComponent, evalTensorEquiv_apply_coe,
    Finsupp.sum_fintype]

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V]

variable (ρ) in
/-- **An isotypic component is topologically `dim W` copies of its multiplicity space.** For an
absolutely irreducible `σ` and a basis `b` of `W`, evaluation `F ↦ ∑ j, F j (b j)` is a
homeomorphism from `dim W` copies of the multiplicity space `Hom_G(σ, ρ)`, with the topology of
`Hom_k(W, V)`, onto the `σ`-isotypic component of `ρ`, with the subspace topology. This is the
topological form of `Representation.evalTensorEquiv`, with `Hom_G(σ, ρ) ⊗ W` written in the basis
`b`. -/
noncomputable def piMultiplicitySpaceEquivIsotypicComponentL (hρc : ∀ g, Continuous (ρ g))
    (hσ : σ.IsAbsolutelyIrreducible) (b : Module.Basis κ k W) :
    (κ → ρ.multiplicitySpace σ) ≃L[k] ρ.isotypicComponent σ :=
  let e := ρ.piMultiplicitySpaceEquivIsotypicComponent hσ b
  have he (F : κ → ρ.multiplicitySpace σ) : (e F : V) = ∑ l, (F l : W → V) (b l) :=
    piMultiplicitySpaceEquivIsotypicComponent_apply hσ b F
  have hsurj : Function.Surjective σ.asAlgebraHom :=
    (σ.asAlgebraHom_surjective_iff_span_range_eq_top).2 hσ.span_range_eq_top
  { e with
    continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      (continuous_finsetSum _ fun l _ ↦ ((continuous_apply (b l)).comp continuous_subtypeVal).comp
        (continuous_apply l)).congr fun F ↦ (he F).symm
    continuous_invFun := continuous_pi fun j ↦
      Topology.IsInducing.subtypeVal.continuous_iff.2 <| continuous_pi fun w ↦ by
        -- The coordinate `F j w` of `x = ∑ l, F l (b l)` is `ρ(a) x`.
        obtain ⟨a, ha⟩ := hsurj ((b.coord j).smulRight w)
        have h (x : ρ.isotypicComponent σ) :
            ((e.symm x j : ρ.multiplicitySpace σ) : W → V) w = ρ.asAlgebraHom a x := by
          rw [← asAlgebraHom_apply_sum b ha, ← he, e.apply_symm_apply]
        exact ((continuous_asAlgebraHom hρc a).comp continuous_subtypeVal).congr
          fun x ↦ (h x).symm }

@[simp]
theorem coe_piMultiplicitySpaceEquivIsotypicComponentL_apply (hρc : ∀ g, Continuous (ρ g))
    (hσ : σ.IsAbsolutelyIrreducible) (b : Module.Basis κ k W) (F : κ → ρ.multiplicitySpace σ) :
    (ρ.piMultiplicitySpaceEquivIsotypicComponentL hρc hσ b F : V) =
      ∑ j, (F j : W → V) (b j) :=
  piMultiplicitySpaceEquivIsotypicComponent_apply hσ b F

/-- The inverse of `Representation.piMultiplicitySpaceEquivIsotypicComponentL` on a generator
`φ w` of the isotypic component: its coordinates are the coordinates of `w` in the basis `b`,
times `φ`. -/
theorem piMultiplicitySpaceEquivIsotypicComponentL_symm_apply (hρc : ∀ g, Continuous (ρ g))
    (hσ : σ.IsAbsolutelyIrreducible) (b : Module.Basis κ k W) (φ : IntertwiningMap σ ρ) (w : W) :
    (ρ.piMultiplicitySpaceEquivIsotypicComponentL hρc hσ b).symm
        ⟨φ w, apply_mem_isotypicComponent φ w⟩ =
      fun j ↦ b.repr w j • ⟨φ, coe_mem_multiplicitySpace φ⟩ := by
  rw [ContinuousLinearEquiv.symm_apply_eq, Subtype.ext_iff, Subtype.coe_mk,
    coe_piMultiplicitySpaceEquivIsotypicComponentL_apply]
  conv_lhs => rw [← b.sum_repr w, map_sum]
  simp

/-- **The isotypic component is natural in `ρ`**: a continuous intertwining map `φ : ρ → ρ'`
carries the vector with coordinates `F` to the vector with coordinates
`φ.mapMultiplicitySpace σ hφ ∘ F`. -/
theorem IntertwiningMap.apply_coe_piMultiplicitySpaceEquivIsotypicComponentL {V' : Type*}
    [AddCommGroup V'] [Module k V'] [TopologicalSpace V'] [ContinuousAdd V']
    [ContinuousConstSMul k V'] {ρ' : Representation k G V'} (φ : IntertwiningMap ρ ρ')
    (hφ : Continuous φ) (hρc : ∀ g, Continuous (ρ g)) (hρc' : ∀ g, Continuous (ρ' g))
    (hσ : σ.IsAbsolutelyIrreducible) (b : Module.Basis κ k W) (F : κ → ρ.multiplicitySpace σ) :
    φ (ρ.piMultiplicitySpaceEquivIsotypicComponentL hρc hσ b F : V) =
      ρ'.piMultiplicitySpaceEquivIsotypicComponentL hρc' hσ b
        (fun j ↦ φ.mapMultiplicitySpace σ hφ (F j)) := by
  simp

end Single

section Family

variable {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)}

/-- Some element of `k[G]` acts as the identity on `σ i` and as zero on the other `σ j`
(`IsSemisimpleModule.exists_forall_smul_eq_ite` for the semisimple `k[G]`-module `∏ j, σ j`), hence
as the projection of `∑ j, x j` onto its `σ i`-isotypic summand. -/
private theorem exists_asAlgebraHom_apply_sum_eq [∀ i, (σ i).IsIrreducible]
    [∀ i, FiniteDimensional k (W i)] (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) (i : ι) :
    ∃ e : k[G], ∀ x : ∀ j, ρ.isotypicComponent (σ j),
      ρ.asAlgebraHom e (∑ j, (x j : V)) = x i := by
  classical
  have (j : ι) : IsSimpleModule k[G] (σ j).asModule :=
    (irreducible_iff_isSimpleModule_asModule (σ j)).1 inferInstance
  have : Module.Finite (Module.End k[G] (∀ j, (σ j).asModule)) (∀ j, (σ j).asModule) :=
    Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨e, he⟩ := IsSemisimpleModule.exists_forall_smul_eq_ite (R := k[G])
    (M := ∀ j, (σ j).asModule) (σ i).asModule
  -- `e` acts on `σ j` as the identity if `j = i` and as zero otherwise.
  have he' (j : ι) : (σ j).asAlgebraHom e = if j = i then 1 else 0 := by
    have h := IsSemisimpleModule.smul_eq_ite_of_injective he (LinearMap.single k[G] _ j)
      (Pi.single_injective j)
    have hiff : Nonempty ((σ i).asModule ≃ₗ[k[G]] (σ j).asModule) ↔ j = i :=
      ⟨fun h ↦ (hσσ i j (TauCeti.Representation.nonempty_equiv_iff.2 h)).symm,
        fun h ↦ h ▸ ⟨.refl _ _⟩⟩
    ext w
    have h' := h ((σ j).asModuleEquiv.symm w)
    rw [hiff] at h'
    rw [asAlgebraHom_eq_conj_lsmul, LinearEquiv.conj_apply_apply, Algebra.lsmul_coe]
    dsimp only
    rw [h']
    split_ifs <;>
      simp only [LinearEquiv.apply_symm_apply, map_zero, one_apply_eq_self, LinearMap.zero_apply]
  refine ⟨e, fun x ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 1) _ (x i).property, one_smul]
    rw [he', ite_eq_left rfl, one_smul]
  · intro j _ hji
    rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 0) _ (x j).property, zero_smul]
    rw [he', ite_eq_right hji, zero_smul]
  · simp

variable (ρ) in
/-- The linear equivalence underlying `Representation.piIsotypicComponentEquivL`:
`iSupIndep.linearEquiv` for the isotypic components. -/
private noncomputable def piIsotypicComponentEquiv [∀ i, (σ i).IsIrreducible]
    [ρ.IsSemisimpleRepresentation] (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    (∀ i, ρ.isotypicComponent (σ i)) ≃ₗ[k] V :=
  haveI := Classical.decEq ι
  DFinsupp.linearEquivFunOnFintype.symm ≪≫ₗ
    (iSupIndep_isotypicComponent hσσ).linearEquiv (iSup_isotypicComponent_eq_top hρ)

private theorem piIsotypicComponentEquiv_apply [∀ i, (σ i).IsIrreducible]
    [ρ.IsSemisimpleRepresentation] (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (x : ∀ i, ρ.isotypicComponent (σ i)) :
    ρ.piIsotypicComponentEquiv hσσ hρ x = ∑ i, (x i : V) := by
  classical
  simp [piIsotypicComponentEquiv, DFinsupp.sumAddHom_apply, DFinsupp.sum_eq_sum_fintype]
  rfl

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V]

variable (ρ) in
/-- **The topological direct sum of the isotypic components.** Let `σ i` be finitely many
pairwise inequivalent finite-dimensional irreducible representations, and let `ρ` act by
continuous operators, be semisimple, and have each irreducible subrepresentation equivalent to some
`σ i`. Then the sum map `x ↦ ∑ i, x i` is a homeomorphism from the product of the `σ i`-isotypic
components of `ρ`, each with the subspace topology, onto `V`. -/
noncomputable def piIsotypicComponentEquivL (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] [∀ i, (σ i).IsIrreducible] [∀ i, FiniteDimensional k (W i)]
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    (∀ i, ρ.isotypicComponent (σ i)) ≃L[k] V :=
  let e := ρ.piIsotypicComponentEquiv hσσ hρ
  have hs (x : ∀ i, ρ.isotypicComponent (σ i)) : e x = ∑ i, (x i : V) :=
    piIsotypicComponentEquiv_apply hσσ hρ x
  { e with
    continuous_toFun := (continuous_finsetSum _ fun i _ ↦
      continuous_subtypeVal.comp (continuous_apply i)).congr fun x ↦ (hs x).symm
    continuous_invFun := continuous_pi fun i ↦ by
      obtain ⟨p, hp⟩ := exists_asAlgebraHom_apply_sum_eq (ρ := ρ) hσσ i
      have h (v : V) : (e.symm v i : V) = ρ.asAlgebraHom p v := by
        rw [← hp, ← hs, e.apply_symm_apply]
      exact Topology.IsInducing.subtypeVal.continuous_iff.2 <|
        (continuous_asAlgebraHom hρc p).congr fun v ↦ (h v).symm }

@[simp]
theorem piIsotypicComponentEquivL_apply (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] [∀ i, (σ i).IsIrreducible] [∀ i, FiniteDimensional k (W i)]
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (x : ∀ i, ρ.isotypicComponent (σ i)) :
    ρ.piIsotypicComponentEquivL hρc hσσ hρ x = ∑ i, (x i : V) :=
  piIsotypicComponentEquiv_apply hσσ hρ x

/-- The inverse of the sum map sends a vector of the `σ i`-isotypic component to the family that
is that vector at `i` and zero elsewhere. -/
theorem piIsotypicComponentEquivL_symm_apply_of_mem [DecidableEq ι]
    (hρc : ∀ g, Continuous (ρ g)) [ρ.IsSemisimpleRepresentation] [∀ i, (σ i).IsIrreducible]
    [∀ i, FiniteDimensional k (W i)] (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {i : ι} {v : V} (hv : v ∈ ρ.isotypicComponent (σ i)) :
    (ρ.piIsotypicComponentEquivL hρc hσσ hρ).symm v = Pi.single i ⟨v, hv⟩ := by
  rw [ContinuousLinearEquiv.symm_apply_eq, piIsotypicComponentEquivL_apply,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
  simp

variable (ρ) in
/-- **The topological isotypic decomposition.** Let `σ i` be finitely many pairwise inequivalent
absolutely irreducible representations, with bases `b i` of `W i`, and let `ρ` act by continuous
operators, be semisimple, and have each irreducible subrepresentation equivalent to some `σ i`.
Then evaluation `F ↦ ∑ i, ∑ j, F i j (b i j)` is a homeomorphism onto `V` from the product of
`dim (W i)` copies of the multiplicity spaces `Hom_G(σ i, ρ)`, each with the topology of
`Hom_k(W i, V)`. This is the topological form of `Representation.evalDirectSumEquiv`, with each
`Hom_G(σ i, ρ) ⊗ W i` written in the basis `b i`. -/
noncomputable def piMultiplicitySpaceEquivL (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) k (W i)) :
    (∀ i, κ i → ρ.multiplicitySpace (σ i)) ≃L[k] V :=
  have := fun i ↦ (hσ i).isIrreducible
  have := fun i ↦ (hσ i).finiteDimensional
  (ContinuousLinearEquiv.piCongrRight fun i ↦
    ρ.piMultiplicitySpaceEquivIsotypicComponentL hρc (hσ i) (b i)).trans
      (ρ.piIsotypicComponentEquivL hρc hσσ hρ)

@[simp]
theorem piMultiplicitySpaceEquivL_apply (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) k (W i))
    (F : ∀ i, κ i → ρ.multiplicitySpace (σ i)) :
    ρ.piMultiplicitySpaceEquivL hρc hσ hσσ hρ b F = ∑ i, ∑ j, (F i j : W i → V) (b i j) := by
  simp [piMultiplicitySpaceEquivL]

/-- The inverse of `Representation.piMultiplicitySpaceEquivL` on a generator `φ w` of the
`σ i`-isotypic component: it is supported at `i`, with the coordinates of `w` in the basis `b i`,
times `φ`. -/
theorem piMultiplicitySpaceEquivL_symm_apply [DecidableEq ι] (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) k (W i)) {i : ι}
    (φ : IntertwiningMap (σ i) ρ) (w : W i) :
    (ρ.piMultiplicitySpaceEquivL hρc hσ hσσ hρ b).symm (φ w) =
      Pi.single i fun j ↦ (b i).repr w j • ⟨φ, coe_mem_multiplicitySpace φ⟩ := by
  rw [ContinuousLinearEquiv.symm_apply_eq, piMultiplicitySpaceEquivL_apply,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji]) (by simp)]
  conv_lhs => rw [← (b i).sum_repr w, map_sum]
  simp

/-- **The topological isotypic decomposition is natural in `ρ`**: a continuous intertwining map
`φ : ρ → ρ'` carries the vector with coordinates `F` to the vector with coordinates
`φ.mapMultiplicitySpace (σ i) hφ ∘ F i`. -/
theorem IntertwiningMap.apply_piMultiplicitySpaceEquivL {V' : Type*} [AddCommGroup V']
    [Module k V'] [TopologicalSpace V'] [ContinuousAdd V'] [ContinuousConstSMul k V']
    {ρ' : Representation k G V'} (φ : IntertwiningMap ρ ρ') (hφ : Continuous φ)
    (hρc : ∀ g, Continuous (ρ g)) (hρc' : ∀ g, Continuous (ρ' g)) [ρ.IsSemisimpleRepresentation]
    [ρ'.IsSemisimpleRepresentation] (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (hρ' : ∀ U : Subrepresentation ρ', U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) k (W i))
    (F : ∀ i, κ i → ρ.multiplicitySpace (σ i)) :
    φ (ρ.piMultiplicitySpaceEquivL hρc hσ hσσ hρ b F) =
      ρ'.piMultiplicitySpaceEquivL hρc' hσ hσσ hρ' b
        (fun i j ↦ φ.mapMultiplicitySpace (σ i) hφ (F i j)) := by
  simp

end Family

end Topology

end Representation
