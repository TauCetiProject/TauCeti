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
for finite-dimensional `W` this is the topology of `Hom_k(W, V)`, convergence on a basis
(`Representation.isEmbedding_multiplicitySpace_apply_basis`). After the choice of a basis `b` of
`W`, the tensor product `Hom_G(σ, ρ) ⊗ W` is the product of `dim W` copies of `Hom_G(σ, ρ)`, and
evaluation becomes `F ↦ ∑ j, F j (b j)`.

No completeness, local convexity or Hausdorff property of `V` is used, nor any topology on `k`:
the inverse of evaluation is given by elements of the monoid algebra `k[G]`, which act on `V` by
finite combinations of the continuous operators `ρ g`
(`Representation.continuous_asAlgebraHom`).

* **The isotypic components.** For pairwise inequivalent irreducible `σ i` which are
  finite-dimensional, or of any dimension when `k[G]` is semisimple, there are `e i ∈ k[G]` acting
  as the identity on `σ i` and as zero on `σ j` for `j ≠ i`
  (`Representation.exists_asAlgebraHom_eq_ite`,
  `Representation.exists_asAlgebraHom_eq_one_and_eq_zero`). They act in the same way on the isotypic
  components of `ρ` (`Representation.asAlgebraHom_apply_of_mem_isotypicComponent`), so the
  projection of `V` onto its `σ i`-isotypic component is the continuous operator `ρ(e i)`. Hence
  `V` is the topological direct sum of its isotypic components
  (`Representation.piIsotypicComponentEquivL`), whose underlying linear equivalence is
  `iSupIndep.linearEquiv`.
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

* `Representation.isEmbedding_multiplicitySpace_apply_basis`: the topology of a multiplicity space
  is convergence on a basis of `W`.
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
    ⇑((intertwiningMapEquivMultiplicitySpace ρ σ).symm f) = f := by
  rw [← coe_intertwiningMapEquivMultiplicitySpace_apply, LinearEquiv.apply_symm_apply]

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
    (IntertwiningMap.id ρ).mapMultiplicitySpace σ continuous_id = ContinuousLinearMap.id k _ := by
  ext f w
  rw [ContinuousLinearMap.id_apply]
  exact (congrFun (coe_mapMultiplicitySpace_apply _ _ f) w).trans (id_apply ρ _)

theorem IntertwiningMap.mapMultiplicitySpace_comp (φ' : IntertwiningMap ρ' ρ'')
    (φ : IntertwiningMap ρ ρ') (hφ' : Continuous φ') (hφ : Continuous φ) :
    (φ'.comp φ).mapMultiplicitySpace σ (hφ'.comp hφ) =
      (φ'.mapMultiplicitySpace σ hφ').comp (φ.mapMultiplicitySpace σ hφ) := by
  ext f w
  rw [ContinuousLinearMap.comp_apply, coe_mapMultiplicitySpace_apply,
    coe_mapMultiplicitySpace_apply]
  exact (congrFun (coe_mapMultiplicitySpace_apply _ _ f) w).trans (comp_apply _ _ _ φ' φ _)

variable (ρ σ) in
/-- **The topology of a multiplicity space is convergence on a basis.** For a basis `b` of `W`,
evaluation at the vectors of `b` is a topological embedding of the multiplicity space
`Hom_G(σ, ρ)` into `κ → V`: the value at `w` of an intertwining map is the finite combination
`∑ j, b.repr w j • f (b j)` of its values on `b`. -/
theorem isEmbedding_multiplicitySpace_apply_basis {κ : Type*} [ContinuousAdd V]
    [ContinuousConstSMul k V] (b : Module.Basis κ k W) :
    Topology.IsEmbedding fun (f : ρ.multiplicitySpace σ) (j : κ) ↦ (f : W → V) (b j) := by
  refine Topology.IsEmbedding.of_comp
    (g := fun (c : κ → V) (w : W) ↦ ∑ j ∈ (b.repr w).support, b.repr w j • c j)
    (continuous_pi fun j ↦ (continuous_apply (b j)).comp continuous_subtypeVal)
    (continuous_pi fun w ↦ continuous_finsetSum _ fun j _ ↦ (continuous_apply j).const_smul _) ?_
  convert Topology.IsEmbedding.subtypeVal using 1
  funext f w
  obtain ⟨φ, hφ⟩ := mem_multiplicitySpace_iff.1 f.property
  have h := congrArg φ (b.linearCombination_repr w)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul] at h
  simpa [← hφ] using h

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
  { e with
    continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      (continuous_finsetSum _ fun l _ ↦ ((continuous_apply (b l)).comp continuous_subtypeVal).comp
        (continuous_apply l)).congr fun F ↦ (he F).symm
    continuous_invFun := continuous_pi fun j ↦
      Topology.IsInducing.subtypeVal.continuous_iff.2 <| continuous_pi fun w ↦ by
        -- The coordinate `F j w` of `x = ∑ l, F l (b l)` is `ρ(a) x`.
        obtain ⟨a, ha⟩ := hσ.asAlgebraHom_surjective ((b.coord j).smulRight w)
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
@[simp]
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

/-- If an element of `k[G]` acts as the identity on `σ i` and as zero on the other `σ j`, it acts on
`∑ j, x j` as the projection onto its `σ i`-isotypic summand. -/
private theorem asAlgebraHom_apply_sum_eq {i : ι} {e : k[G]} (he : (σ i).asAlgebraHom e = 1)
    (he' : ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0) (x : ∀ j, ρ.isotypicComponent (σ j)) :
    ρ.asAlgebraHom e (∑ j, (x j : V)) = x i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 1) (by rw [he, one_smul]) (x i).property,
      one_smul]
  · intro j _ hji
    rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 0) (by rw [he' j hji, zero_smul])
      (x j).property, zero_smul]
  · simp

omit [Fintype ι] in
/-- Irreducible representations separated by elements of `k[G]` are pairwise inequivalent. -/
private theorem eq_of_nonempty_equiv [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i, ∃ e : k[G], (σ i).asAlgebraHom e = 1 ∧ ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0)
    (i j : ι) (h : Nonempty ((σ i).Equiv (σ j))) : i = j := by
  by_contra hij
  obtain ⟨f⟩ := h
  obtain ⟨e, he, he'⟩ := hσ i
  have := IsIrreducible.nontrivial (ρ := σ i) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : W i)
  have h := IntertwiningMap.apply_asAlgebraHom f.toIntertwiningMap e w
  rw [he, he' j (Ne.symm hij), one_apply_eq_self, LinearMap.zero_apply] at h
  exact hw (f.injective (h.trans (map_zero f).symm))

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
  have hx (i : ι) : DFinsupp.equivFunOnFintype.symm x i = x i := by
    simpa only [DFinsupp.equivFunOnFintype_apply] using
      congr_fun (DFinsupp.equivFunOnFintype.apply_symm_apply x) i
  simp [piIsotypicComponentEquiv, DFinsupp.sumAddHom_apply, DFinsupp.sum_eq_sum_fintype, hx]

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V]

variable (ρ) in
/-- **The topological direct sum of the isotypic components.** Let `σ i` be finitely many
irreducible representations such that for every `i` some element of `k[G]` acts as the identity on
`σ i` and as zero on the other `σ j`; they are then pairwise inequivalent. Such elements exist for
pairwise inequivalent `σ i` which are finite-dimensional
(`Representation.exists_asAlgebraHom_eq_ite`), and for all pairwise inequivalent `σ i` when `k[G]`
is semisimple (`Representation.exists_asAlgebraHom_eq_one_and_eq_zero`). Let `ρ` act by continuous
operators, be semisimple, and have each irreducible subrepresentation equivalent to some `σ i`.
Then the sum map `x ↦ ∑ i, x i` is a homeomorphism from the product of the `σ i`-isotypic
components of `ρ`, each with the subspace topology, onto `V`. -/
noncomputable def piIsotypicComponentEquivL (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i, ∃ e : k[G], (σ i).asAlgebraHom e = 1 ∧ ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    (∀ i, ρ.isotypicComponent (σ i)) ≃L[k] V :=
  let e := ρ.piIsotypicComponentEquiv (eq_of_nonempty_equiv hσ) hρ
  have hs (x : ∀ i, ρ.isotypicComponent (σ i)) : e x = ∑ i, (x i : V) :=
    piIsotypicComponentEquiv_apply (eq_of_nonempty_equiv hσ) hρ x
  { e with
    continuous_toFun := (continuous_finsetSum _ fun i _ ↦
      continuous_subtypeVal.comp (continuous_apply i)).congr fun x ↦ (hs x).symm
    continuous_invFun := continuous_pi fun i ↦ by
      obtain ⟨p, hp, hp'⟩ := hσ i
      have h (v : V) : (e.symm v i : V) = ρ.asAlgebraHom p v := by
        rw [← asAlgebraHom_apply_sum_eq hp hp', ← hs, e.apply_symm_apply]
      exact Topology.IsInducing.subtypeVal.continuous_iff.2 <|
        (continuous_asAlgebraHom hρc p).congr fun v ↦ (h v).symm }

@[simp]
theorem piIsotypicComponentEquivL_apply (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i, ∃ e : k[G], (σ i).asAlgebraHom e = 1 ∧ ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (x : ∀ i, ρ.isotypicComponent (σ i)) :
    ρ.piIsotypicComponentEquivL hρc hσ hρ x = ∑ i, (x i : V) :=
  piIsotypicComponentEquiv_apply (eq_of_nonempty_equiv hσ) hρ x

/-- The inverse of the sum map sends a vector of the `σ i`-isotypic component to the family that
is that vector at `i` and zero elsewhere. -/
theorem piIsotypicComponentEquivL_symm_apply_of_mem [DecidableEq ι]
    (hρc : ∀ g, Continuous (ρ g)) [ρ.IsSemisimpleRepresentation] [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i, ∃ e : k[G], (σ i).asAlgebraHom e = 1 ∧ ∀ j, j ≠ i → (σ j).asAlgebraHom e = 0)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {i : ι} {v : V} (hv : v ∈ ρ.isotypicComponent (σ i)) :
    (ρ.piIsotypicComponentEquivL hρc hσ hρ).symm v = Pi.single i ⟨v, hv⟩ := by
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
      (ρ.piIsotypicComponentEquivL hρc (fun i ↦ by
        classical
        obtain ⟨e, he⟩ := exists_asAlgebraHom_eq_ite hσσ i
        exact ⟨e, by rw [he, ite_eq_left rfl], fun j hji ↦ by rw [he, ite_eq_right hji.symm]⟩) hρ)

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
@[simp]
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
