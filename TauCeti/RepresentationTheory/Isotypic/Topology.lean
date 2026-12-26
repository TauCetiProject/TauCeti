/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import TauCeti.RepresentationTheory.Isotypic.Decomposition
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence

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

* **The isotypic components.** By Jacobson density for absolutely irreducible representations
  (`Representation.exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible`) there are
  `e i ∈ k[G]` acting as the identity on `σ i` and as zero on `σ j` for `j ≠ i`. They act in the
  same way on the isotypic components of `ρ`
  (`Representation.asAlgebraHom_apply_of_mem_isotypicComponent`), so the projection of `V` onto
  its `σ i`-isotypic component is the continuous operator `ρ(e i)`. Hence `V` is the topological
  direct sum of its isotypic components (`Representation.piIsotypicComponentEquivL`).
* **The multiplicity spaces.** For an absolutely irreducible `σ`, choose `a ∈ k[G]` acting on `W`
  as the rank-one map `u ↦ (b.coord j u) • w`. On a vector `x = ∑ l, F l (b l)` of the
  `σ`-isotypic component it gives `ρ(a) x = F j w`. So the coordinates of `x` depend continuously
  on `x`, and the isotypic component is homeomorphic to `dim W` copies of the multiplicity space
  (`Representation.piMultiplicitySpaceEquivIsotypicComponentL`).

Combining the two gives the topological isotypic decomposition
`Representation.piMultiplicitySpaceEquivL`. A continuous intertwining map acts continuously on the
multiplicity spaces (`Representation.IntertwiningMap.mapMultiplicitySpace`), compatibly with
identities and composition; in particular a second continuous action on `V` commuting with `ρ` acts
continuously on each multiplicity space.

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

* `Representation.continuous_asAlgebraHom`: the monoid algebra acts by continuous operators.
* `Representation.asAlgebraHom_apply_of_mem_isotypicComponent`: an element of `k[G]` acting on
  `σ` by a scalar acts by the same scalar on the `σ`-isotypic component.
* `Representation.piIsotypicComponentEquivL_symm_apply_of_mem`: the inverse of the sum map sends a
  vector of one isotypic component to the family supported at that component.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), §2.6.
* G. Dospinescu, A.-C. Le Bras, *Revêtements du demi-plan de Drinfeld et correspondance de
  Langlands p-adique*, Ann. of Math. 186 (2017), the convention before Théorème 1.2.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section Continuity

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V] {ρ : Representation k G V}

/-- **The monoid algebra acts by continuous operators** when every `ρ g` is continuous: an element
`a` of `k[G]` acts by the finite combination `∑ g, a g • ρ g`. -/
theorem continuous_asAlgebraHom (hρ : ∀ g, Continuous (ρ g)) (a : k[G]) :
    Continuous (ρ.asAlgebraHom a) := by
  have h : ⇑(ρ.asAlgebraHom a) = fun x ↦ ∑ g ∈ a.coeff.support, a.coeff g • ρ g x :=
    funext fun x ↦ ρ.asAlgebraHom_apply a x
  rw [h]
  exact continuous_finsetSum _ fun g _ ↦ (hρ g).const_smul _

end Continuity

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
    (hφ : Continuous φ) : ρ.multiplicitySpace σ →L[k] ρ'.multiplicitySpace σ where
  toLinearMap := (LinearMap.compLeft φ.toLinearMap W).restrict fun f hf ↦ by
    obtain ⟨ψ, rfl⟩ := mem_multiplicitySpace_iff.1 hf
    exact coe_mem_multiplicitySpace (φ.comp ψ)
  cont := Continuous.subtype_mk (continuous_pi fun w ↦
    hφ.comp ((continuous_apply w).comp continuous_subtypeVal)) _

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

section Isotypic

variable {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- **An element of the monoid algebra acting on `σ` by a scalar acts by the same scalar on the
`σ`-isotypic component** of every representation `ρ`. -/
theorem asAlgebraHom_apply_of_mem_isotypicComponent {a : k[G]} {c : k}
    (ha : σ.asAlgebraHom a = c • 1) {v : V} (hv : v ∈ ρ.isotypicComponent σ) :
    ρ.asAlgebraHom a v = c • v := by
  rw [isotypicComponent_def] at hv
  refine Submodule.iSup_induction _ (motive := fun v ↦ ρ.asAlgebraHom a v = c • v) hv ?_ ?_ ?_
  · rintro f _ ⟨w, rfl⟩
    rw [IntertwiningMap.toLinearMap_apply, ← IntertwiningMap.apply_asAlgebraHom, ha]
    simp
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy, smul_add]

end Isotypic

section Topology

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

section Single

variable {W κ : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W} [Fintype κ]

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

/-- Evaluation `F ↦ ∑ l, F l (b l)` on `dim W` copies of the multiplicity space. -/
private noncomputable def multiplicitySpaceEval (b : Module.Basis κ k W) :
    (κ → ρ.multiplicitySpace σ) →ₗ[k] V :=
  ∑ l, LinearMap.proj (b l) ∘ₗ (ρ.multiplicitySpace σ).subtype ∘ₗ LinearMap.proj l

private theorem multiplicitySpaceEval_apply (b : Module.Basis κ k W)
    (F : κ → ρ.multiplicitySpace σ) :
    multiplicitySpaceEval b F = ∑ l, (F l : W → V) (b l) := by
  simp [multiplicitySpaceEval]

private theorem multiplicitySpaceEval_mem (b : Module.Basis κ k W)
    (F : κ → ρ.multiplicitySpace σ) : multiplicitySpaceEval b F ∈ ρ.isotypicComponent σ := by
  rw [multiplicitySpaceEval_apply]
  refine Submodule.sum_mem _ fun l _ ↦ ?_
  obtain ⟨φ, hφ⟩ := mem_multiplicitySpace_iff.1 (F l).property
  rw [← hφ]
  exact apply_mem_isotypicComponent φ (b l)

private theorem isotypicComponent_le_range_multiplicitySpaceEval (b : Module.Basis κ k W) :
    ρ.isotypicComponent σ ≤ LinearMap.range (multiplicitySpaceEval (ρ := ρ) (σ := σ) b) := by
  refine (ρ.isotypicComponent_le_iff σ).2 fun φ ↦ ?_
  rintro _ ⟨w, rfl⟩
  refine ⟨fun l ↦ b.repr w l • ⟨φ, coe_mem_multiplicitySpace φ⟩, ?_⟩
  conv_rhs => rw [IntertwiningMap.toLinearMap_apply, ← b.sum_repr w, map_sum]
  simp [multiplicitySpaceEval_apply]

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
  have hsurj : Function.Surjective σ.asAlgebraHom :=
    (σ.asAlgebraHom_surjective_iff_span_range_eq_top).2 hσ.span_range_eq_top
  -- The coordinates of `x = ∑ l, F l (b l)` are recovered as `F j w = ρ(a) x`.
  have hcoord (j : κ) (w : W) : ∃ a : k[G], ∀ F : κ → ρ.multiplicitySpace σ,
      ρ.asAlgebraHom a (multiplicitySpaceEval b F) = (F j : W → V) w := by
    obtain ⟨a, ha⟩ := hsurj ((b.coord j).smulRight w)
    exact ⟨a, fun F ↦ by rw [multiplicitySpaceEval_apply, asAlgebraHom_apply_sum b ha]⟩
  let e : (κ → ρ.multiplicitySpace σ) ≃ₗ[k] ρ.isotypicComponent σ :=
    LinearEquiv.ofBijective ((multiplicitySpaceEval b).codRestrict _ (multiplicitySpaceEval_mem b))
      ⟨fun F F' h ↦ funext fun j ↦ Subtype.ext <| funext fun w ↦ by
        obtain ⟨a, ha⟩ := hcoord j w
        rw [← ha F, ← ha F']
        exact congrArg (fun x : ρ.isotypicComponent σ ↦ ρ.asAlgebraHom a x) h,
      fun x ↦ by
        obtain ⟨F, hF⟩ := isotypicComponent_le_range_multiplicitySpaceEval b x.property
        exact ⟨F, Subtype.ext hF⟩⟩
  have he (F : κ → ρ.multiplicitySpace σ) : (e F : V) = ∑ l, (F l : W → V) (b l) :=
    multiplicitySpaceEval_apply b F
  { e with
    continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
      (continuous_finsetSum _ fun l _ ↦ ((continuous_apply (b l)).comp continuous_subtypeVal).comp
        (continuous_apply l)).congr fun F ↦ (he F).symm
    continuous_invFun := continuous_pi fun j ↦
      Topology.IsInducing.subtypeVal.continuous_iff.2 <| continuous_pi fun w ↦ by
        obtain ⟨a, ha⟩ := hcoord j w
        have h (x : ρ.isotypicComponent σ) :
            ((e.symm x j : ρ.multiplicitySpace σ) : W → V) w = ρ.asAlgebraHom a x := by
          rw [← ha]
          exact congrArg (fun y : ρ.isotypicComponent σ ↦ ρ.asAlgebraHom a y)
            (e.apply_symm_apply x)
        exact ((continuous_asAlgebraHom hρc a).comp continuous_subtypeVal).congr
          fun x ↦ (h x).symm }

@[simp]
theorem coe_piMultiplicitySpaceEquivIsotypicComponentL_apply (hρc : ∀ g, Continuous (ρ g))
    (hσ : σ.IsAbsolutelyIrreducible) (b : Module.Basis κ k W) (F : κ → ρ.multiplicitySpace σ) :
    (ρ.piMultiplicitySpaceEquivIsotypicComponentL hρc hσ b F : V) =
      ∑ j, (F j : W → V) (b j) :=
  multiplicitySpaceEval_apply b F

end Single

section Family

variable [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V]
  {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module k (W i)] {σ : ∀ i, Representation k G (W i)}

omit [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V] in
/-- By Jacobson density, some element of `k[G]` acts as the identity on `σ i` and as zero on the
other `σ j`, hence as the projection of `∑ j, x j` onto its `σ i`-isotypic summand. -/
private theorem exists_asAlgebraHom_apply_sum_eq (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) (i : ι) :
    ∃ e : k[G], ∀ x : ∀ j, ρ.isotypicComponent (σ j),
      ρ.asAlgebraHom e (∑ j, (x j : V)) = x i := by
  classical
  obtain ⟨e, he⟩ := exists_forall_asAlgebraHom_eq_of_isAbsolutelyIrreducible σ hσ
    (fun j j' hjj' ↦ ⟨fun f ↦ hjj' (hσσ j j' ⟨f⟩)⟩) (Pi.single i 1)
  refine ⟨e, fun x ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 1) _ (x i).property, one_smul]
    rw [he, Pi.single_eq_same, one_smul]
  · intro j _ hji
    rw [asAlgebraHom_apply_of_mem_isotypicComponent (c := 0) _ (x j).property, zero_smul]
    rw [he, Pi.single_eq_of_ne hji, zero_smul]
  · simp

omit [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V] in
variable (ρ σ) in
/-- The sum map `x ↦ ∑ i, x i` on the product of the isotypic components. -/
private noncomputable def isotypicSum : (∀ i, ρ.isotypicComponent (σ i)) →ₗ[k] V :=
  ∑ i, (ρ.isotypicComponent (σ i)).subtype ∘ₗ LinearMap.proj i

omit [TopologicalSpace V] [ContinuousAdd V] [ContinuousConstSMul k V] in
private theorem isotypicSum_apply (x : ∀ i, ρ.isotypicComponent (σ i)) :
    isotypicSum ρ σ x = ∑ i, (x i : V) := by
  simp [isotypicSum]

variable (ρ) in
/-- **The topological direct sum of the isotypic components.** Let `σ i` be finitely many
pairwise inequivalent absolutely irreducible representations, and let `ρ` act by continuous
operators, be semisimple, and have each irreducible subrepresentation equivalent to some `σ i`.
Then the sum map `x ↦ ∑ i, x i` is a homeomorphism from the product of the `σ i`-isotypic
components of `ρ`, each with the subspace topology, onto `V`. -/
noncomputable def piIsotypicComponentEquivL (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    (∀ i, ρ.isotypicComponent (σ i)) ≃L[k] V :=
  let s := isotypicSum ρ σ
  have hs (x : ∀ i, ρ.isotypicComponent (σ i)) : s x = ∑ i, (x i : V) := isotypicSum_apply x
  let e : (∀ i, ρ.isotypicComponent (σ i)) ≃ₗ[k] V :=
    LinearEquiv.ofBijective s
      ⟨fun x y h ↦ funext fun i ↦ Subtype.ext <| by
        obtain ⟨p, hp⟩ := exists_asAlgebraHom_apply_sum_eq (ρ := ρ) hσ hσσ i
        rw [← hp x, ← hp y, ← hs, ← hs, h],
      fun v ↦ by
        classical
        have hv : v ∈ ⨆ i, ρ.isotypicComponent (σ i) := by
          rw [iSup_isotypicComponent_eq_top hρ]
          exact Submodule.mem_top
        refine (iSup_le fun i ↦ ?_ : ⨆ i, ρ.isotypicComponent (σ i) ≤ LinearMap.range s) hv
        intro x hx
        refine ⟨Pi.single i ⟨x, hx⟩, ?_⟩
        rw [hs, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
          (by simp)]
        simp⟩
  { e with
    continuous_toFun := (continuous_finsetSum _ fun i _ ↦
      continuous_subtypeVal.comp (continuous_apply i)).congr fun x ↦ (hs x).symm
    continuous_invFun := continuous_pi fun i ↦ by
      obtain ⟨p, hp⟩ := exists_asAlgebraHom_apply_sum_eq (ρ := ρ) hσ hσσ i
      have h (v : V) : (e.symm v i : V) = ρ.asAlgebraHom p v := by
        conv_rhs => rw [← e.apply_symm_apply v]
        have h := hp (e.symm v)
        rw [← hs] at h
        exact h.symm
      exact Topology.IsInducing.subtypeVal.continuous_iff.2 <|
        (continuous_asAlgebraHom hρc p).congr fun v ↦ (h v).symm }

@[simp]
theorem piIsotypicComponentEquivL_apply (hρc : ∀ g, Continuous (ρ g))
    [ρ.IsSemisimpleRepresentation] (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (x : ∀ i, ρ.isotypicComponent (σ i)) :
    ρ.piIsotypicComponentEquivL hρc hσ hσσ hρ x = ∑ i, (x i : V) :=
  isotypicSum_apply x

/-- The inverse of the sum map sends a vector of the `σ i`-isotypic component to the family that
is that vector at `i` and zero elsewhere. -/
theorem piIsotypicComponentEquivL_symm_apply_of_mem [DecidableEq ι]
    (hρc : ∀ g, Continuous (ρ g)) [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible) (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    {i : ι} {v : V} (hv : v ∈ ρ.isotypicComponent (σ i)) :
    (ρ.piIsotypicComponentEquivL hρc hσ hσσ hρ).symm v = Pi.single i ⟨v, hv⟩ := by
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
  (ContinuousLinearEquiv.piCongrRight fun i ↦
    ρ.piMultiplicitySpaceEquivIsotypicComponentL hρc (hσ i) (b i)).trans
      (ρ.piIsotypicComponentEquivL hρc hσ hσσ hρ)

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

end Family

end Topology

end Representation
