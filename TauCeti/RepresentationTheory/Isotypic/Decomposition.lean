/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Intertwining.DirectSum
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Multiplicity spaces and the isotypic decomposition by evaluation

For representations `ρ` on `V` and `σ` on `W` of a monoid `G`, the **multiplicity space** of `σ`
in `ρ` is `Hom_G(σ, ρ)`, the space `Representation.IntertwiningMap σ ρ`. Evaluation
`f ⊗ w ↦ f w` is a `G`-equivariant map `Hom_G(σ, ρ) ⊗ W → V`, where `G` acts trivially on the
multiplicity space (`Representation.evalTensor`). Its image is the `σ`-isotypic component of `ρ`
for every `σ`. When `σ` is absolutely irreducible, so that its endomorphisms are scalars, it is
moreover injective, and identifies `Hom_G(σ, ρ) ⊗ W` with the isotypic component
(`Representation.evalTensorEquiv`). It is this multiplicity space, not the isotypic component,
that records the multiplicity: for `ρ = Y ⊗ σ` with `G` acting trivially on `Y`, the isotypic
component is all of `Y ⊗ W` (`Representation.isotypicComponent_tprod_trivial`), while the
multiplicity space is `Y` (`Representation.intertwiningMapTprodTrivialEquiv`).

For a family of pairwise inequivalent absolutely irreducible representations `σ i`, the sum of
the evaluation maps `⨁ i, Hom_G(σ i, ρ) ⊗ W i → V` is injective, because the isotypic components
of pairwise inequivalent irreducible representations are independent. If `ρ` is semisimple and
each of its irreducible subrepresentations is equivalent to some `σ i`, it is also surjective,
which gives the **isotypic decomposition**
`⨁ i, Hom_G(σ i, ρ) ⊗ W i ≅ V` (`Representation.evalDirectSumEquiv`). This applies to every
representation of a finite group whose order is invertible in `k`, Maschke's theorem supplying
the semisimplicity, once the `σ i` run through representatives of the irreducible
representations of `G` over a field `k` that splits them. No finiteness is asked of `V`: this is
the form needed for the infinite-dimensional spaces of functions and cohomology on a tower of
coverings with a finite group of deck transformations, decomposed by the irreducible
representations of that group.

For a finite-dimensional isotypic representation and an arbitrary simple `σ`, whose
endomorphisms need not be scalars, `FDRep.isotypicBalancedEvaluationEquiv` instead tensors over
the full commutant `End(σ)`; here the coefficients stay `k` and `V` is arbitrary.

Evaluation is natural in `ρ`: an intertwining map `φ : ρ → ρ'` acts on multiplicity spaces by
composition and commutes with evaluation (`Representation.apply_evalTensor`). In particular a
second action on `V` commuting with `ρ` acts on each multiplicity space, compatibly with the
decomposition.

## Main definitions

* `Representation.evalTensor ρ σ`: evaluation `Hom_G(σ, ρ) ⊗ W → V`, as an intertwining map.
* `Representation.evalTensorEquiv`: for absolutely irreducible `σ`, evaluation identifies
  `Hom_G(σ, ρ) ⊗ W` with the isotypic component of `σ` in `ρ`.
* `Representation.tmulIntertwiningMap σ Y`: the maps `w ↦ y ⊗ w` from `σ` to `Y ⊗ σ`.
* `Representation.intertwiningMapTprodTrivialEquiv`: for absolutely irreducible `σ`, these are
  all the intertwining maps, so the multiplicity space of `σ` in `Y ⊗ σ` is `Y`.
* `Representation.evalDirectSumEquiv`: the isotypic decomposition
  `⨁ i, Hom_G(σ i, ρ) ⊗ W i ≅ V` of a semisimple representation.

## Main statements

* `Representation.range_evalTensor`: the image of evaluation is the isotypic component.
* `Representation.evalTensor_injective`: evaluation is injective for absolutely irreducible `σ`.
* `Representation.iSupIndep_isotypicComponent`: the isotypic components of pairwise inequivalent
  irreducible representations are independent.
* `Representation.iSup_isotypicComponent_eq_top`: a semisimple representation is the sum of the
  isotypic components of a family containing every irreducible subrepresentation up to
  equivalence.
* `Representation.injective_directSumToModule_evalTensor` and
  `Representation.surjective_directSumToModule_evalTensor`: the two halves of the decomposition.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), §2.6.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Interscience (1962), §§27 and 29.
-/

public section

open TensorProduct

namespace Representation

section CommSemiring

variable {k G V V' W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid V'] [Module k V'] [AddCommMonoid W] [Module k W]
  (ρ : Representation k G V) (ρ' : Representation k G V') (σ : Representation k G W)

/-- **Evaluation of the multiplicity space**: the map `Hom_G(σ, ρ) ⊗ W → V`, `f ⊗ w ↦ f w`. It is
`G`-equivariant for the trivial action on `Hom_G(σ, ρ)` and the action `σ` on `W`. -/
noncomputable def evalTensor :
    IntertwiningMap ((trivial k G (IntertwiningMap σ ρ)).tprod σ) ρ where
  toLinearMap := TensorProduct.lift (IntertwiningMap.toLinearMapl (ρ := σ) (σ := ρ))
  isIntertwining' g := TensorProduct.ext' fun f w ↦ by
    simp [lift.tmul, f.isIntertwining]

@[simp]
theorem evalTensor_tmul (f : IntertwiningMap σ ρ) (w : W) : ρ.evalTensor σ (f ⊗ₜ w) = f w :=
  lift.tmul _ _

/-- The image of evaluation is the `σ`-isotypic component of `ρ`. -/
theorem range_evalTensor :
    LinearMap.range (ρ.evalTensor σ).toLinearMap = ρ.isotypicComponent σ := by
  refine le_antisymm ?_ ((ρ.isotypicComponent_le_iff σ).2 fun f ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul f w => simpa using apply_mem_isotypicComponent f w
    | add x y hx hy => simpa using add_mem hx hy
  · rintro _ ⟨w, rfl⟩
    exact ⟨f ⊗ₜ w, by simp⟩

/-- **Evaluation is natural**: an intertwining map `φ : ρ → ρ'`, acting on multiplicity spaces by
composition, commutes with evaluation. -/
theorem apply_evalTensor (φ : IntertwiningMap ρ ρ')
    (x : IntertwiningMap σ ρ ⊗[k] W) :
    φ (ρ.evalTensor σ x) =
      ρ'.evalTensor σ (TensorProduct.map (IntertwiningMap.llcomp σ ρ ρ' φ) LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul f w => simp [IntertwiningMap.llcomp]
  | add x y hx hy => simp [hx, hy]

/-- The intertwining maps `σ → Y ⊗ σ`, `w ↦ y ⊗ w`, for `y` in a space `Y` on which `G` acts
trivially. -/
noncomputable def tmulIntertwiningMap (Y : Type*) [AddCommMonoid Y] [Module k Y] :
    Y →ₗ[k] IntertwiningMap σ ((trivial k G Y).tprod σ) where
  toFun y := ⟨TensorProduct.mk k Y W y, fun g ↦ LinearMap.ext fun w ↦ by simp⟩
  map_add' y y' := IntertwiningMap.ext (LinearMap.ext fun w ↦ by simp)
  map_smul' a y := IntertwiningMap.ext (LinearMap.ext fun w ↦ by simp [TensorProduct.smul_tmul'])

@[simp]
theorem tmulIntertwiningMap_apply_apply {Y : Type*} [AddCommMonoid Y] [Module k Y] (y : Y)
    (w : W) : tmulIntertwiningMap σ Y y w = y ⊗ₜ w :=
  (rfl)

/-- The `σ`-isotypic component of `Y ⊗ σ`, with `G` acting trivially on `Y`, is everything. -/
theorem isotypicComponent_tprod_trivial (Y : Type*) [AddCommMonoid Y] [Module k Y] :
    ((trivial k G Y).tprod σ).isotypicComponent σ = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul y w => simpa using apply_mem_isotypicComponent (tmulIntertwiningMap σ Y y) w
  | add z z' hz hz' => exact add_mem hz hz'

end CommSemiring

section Field

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- If evaluation kills `x`, it kills the image of `x` under every endomorphism of `W` acting on
the second factor, when the operators `σ g` span `Module.End k W`. -/
private theorem evalTensor_lTensor_eq_zero (hσ : Submodule.span k (Set.range σ) = ⊤)
    {x : IntertwiningMap σ ρ ⊗[k] W} (hx : ρ.evalTensor σ x = 0) (T : Module.End k W) :
    ρ.evalTensor σ (T.lTensor _ x) = 0 := by
  have hT : T ∈ Submodule.span k (Set.range σ) := hσ ▸ Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨g, rfl⟩ := hT
    have h := IntertwiningMap.isIntertwining _ _ (ρ.evalTensor σ) g x
    rwa [hx, map_zero] at h
  | zero => simp
  | add S T _ _ hS hT => simp [LinearMap.lTensor_add, hS, hT]
  | smul a T _ hT => simp [LinearMap.lTensor_smul, hT]

/-- The endomorphism `u ↦ φ u • w` of `W`, acting on the second factor of `Y ⊗ W`, contracts the
second factor against `φ` and puts `w` in its place. -/
private theorem lTensor_smulRight_apply {Y : Type*} [AddCommGroup Y] [Module k Y]
    (φ : Module.Dual k W) (w : W) (z : Y ⊗[k] W) :
    (φ.smulRight w).lTensor Y z = φ.tensorComponent z ⊗ₜ w := by
  induction z using TensorProduct.inductionOn with
  | tmul y u => simp [TensorProduct.smul_tmul]
  | add z z' hz hz' => simp [hz, hz', TensorProduct.add_tmul]

/-- **Evaluation is injective for an absolutely irreducible representation** `σ`: the map
`Hom_G(σ, ρ) ⊗ W → V` is injective. -/
theorem evalTensor_injective (hσ : σ.IsAbsolutelyIrreducible) :
    Function.Injective (ρ.evalTensor σ) := by
  have := hσ.finiteDimensional
  -- A tensor `x` killed by evaluation has zero contraction `c` against every `φ : W →ₗ k`: the
  -- endomorphism `u ↦ φ u • w` of `W` is a combination of the `σ g`, and it moves `x` to `c ⊗ w`,
  -- so `c w = 0` for every `w`.
  refine (injective_iff_map_eq_zero (ρ.evalTensor σ)).2 fun x hx ↦
    LinearMap.tensorComponentEquiv.injective ?_
  ext φ : 1
  refine IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)
  have h := evalTensor_lTensor_eq_zero hσ.span_range_eq_top hx (φ.smulRight w)
  rw [lTensor_smulRight_apply, evalTensor_tmul] at h
  simpa using h

variable (ρ) in
/-- **The multiplicity space of an absolutely irreducible representation**: evaluation identifies
`Hom_G(σ, ρ) ⊗ W`, with `G` acting trivially on `Hom_G(σ, ρ)`, with the `σ`-isotypic component
of `ρ`. -/
noncomputable def evalTensorEquiv (hσ : σ.IsAbsolutelyIrreducible) :
    ((trivial k G (IntertwiningMap σ ρ)).tprod σ).Equiv
      (ρ.isotypicComponentSubrep σ).toRepresentation :=
  .mk ((LinearEquiv.ofInjective _ (evalTensor_injective hσ)).trans
      (LinearEquiv.ofEq _ _ ((range_evalTensor ρ σ).trans (Submodule.ext fun _ ↦
        (mem_isotypicComponentSubrep ρ σ).symm))))
    fun g ↦ LinearMap.ext fun x ↦
      Subtype.ext (IntertwiningMap.isIntertwining _ _ (ρ.evalTensor σ) g x)

@[simp]
theorem evalTensorEquiv_apply_coe (hσ : σ.IsAbsolutelyIrreducible)
    (x : IntertwiningMap σ ρ ⊗[k] W) :
    (ρ.evalTensorEquiv hσ x : V) = ρ.evalTensor σ x :=
  (rfl)

/-- An intertwining map `σ → Y ⊗ σ`, with `G` acting trivially on `Y`, commutes with every
endomorphism of `W` acting on the second factor, when the operators `σ g` span `Module.End k W`. -/
private theorem intertwiningMap_tprod_trivial_apply {Y : Type*} [AddCommGroup Y] [Module k Y]
    (hσ : Submodule.span k (Set.range σ) = ⊤)
    (f : IntertwiningMap σ ((trivial k G Y).tprod σ)) (T : Module.End k W) (w : W) :
    f (T w) = T.lTensor Y (f w) := by
  have hT : T ∈ Submodule.span k (Set.range σ) := hσ ▸ Submodule.mem_top
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨g, rfl⟩ := hT
    exact IntertwiningMap.isIntertwining _ _ f g w
  | zero => simp
  | add S T _ _ hS hT => simp [LinearMap.lTensor_add, hS, hT]
  | smul a T _ hT => simp [LinearMap.lTensor_smul, hT]

variable (σ) in
/-- **The multiplicity space of an absolutely irreducible representation in `Y ⊗ σ`**, with `G`
acting trivially on `Y`, is `Y`: every intertwining map `σ → Y ⊗ σ` is `w ↦ y ⊗ w` for a unique
`y ∈ Y`. The isotypic component of `σ` in `Y ⊗ σ` is instead all of `Y ⊗ W`
(`Representation.isotypicComponent_tprod_trivial`). -/
noncomputable def intertwiningMapTprodTrivialEquiv (hσ : σ.IsAbsolutelyIrreducible)
    (Y : Type*) [AddCommGroup Y] [Module k Y] :
    Y ≃ₗ[k] IntertwiningMap σ ((trivial k G Y).tprod σ) := by
  refine LinearEquiv.ofBijective (tmulIntertwiningMap σ Y) ?_
  -- A nonzero `w₀ ∈ W` and a functional `φ` with `φ w₀ = 1` recover `y` from `y ⊗ w₀`.
  have := hσ.isIrreducible.nontrivial
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hw₀
  have hrec (y : Y) : φ.tensorComponent (y ⊗ₜ w₀) = y := by simp [hφ]
  refine ⟨fun y y' h ↦ ?_, fun f ↦ ⟨φ.tensorComponent (f w₀), ?_⟩⟩
  · rw [← hrec y, ← hrec y']
    exact congrArg (fun F : IntertwiningMap σ ((trivial k G Y).tprod σ) ↦
      φ.tensorComponent (F w₀)) h
  · refine IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)
    have h := intertwiningMap_tprod_trivial_apply hσ.span_range_eq_top f (φ.smulRight w) w₀
    rw [LinearMap.smulRight_apply, hφ, one_smul, lTensor_smulRight_apply] at h
    exact h.symm

@[simp]
theorem intertwiningMapTprodTrivialEquiv_apply (hσ : σ.IsAbsolutelyIrreducible)
    {Y : Type*} [AddCommGroup Y] [Module k Y] (y : Y) :
    intertwiningMapTprodTrivialEquiv σ hσ Y y = tmulIntertwiningMap σ Y y :=
  (rfl)

section Family

variable {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {σ : ∀ i, Representation k G (W i)}

open scoped MonoidAlgebra in
/-- **The isotypic components of pairwise inequivalent irreducible representations are
independent.** This is `TauCeti.iSupIndep_isotypicComponent` for the modules over the group
algebra. -/
theorem iSupIndep_isotypicComponent [∀ i, (σ i).IsIrreducible]
    (hσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) :
    iSupIndep fun i ↦ ρ.isotypicComponent (σ i) := by
  have h := TauCeti.iSupIndep_isotypicComponent k[G] ρ.asModule (fun i ↦ (σ i).asModule)
    fun i j hij ↦ hσ i j (TauCeti.Representation.nonempty_equiv_iff.2 hij)
  have hres : iSupIndep fun i ↦
      (_root_.isotypicComponent k[G] ρ.asModule (σ i).asModule).restrictScalars k := fun i ↦ by
    simpa only [← Submodule.restrictScalars_iSup, Submodule.disjoint_restrictScalars_iff]
      using h i
  convert hres.map_orderIso (Submodule.orderIsoMapComap ρ.asModuleEquiv) with i
  ext v
  rw [Function.comp_apply, Submodule.orderIsoMapComap_apply, mem_isotypicComponent_iff,
    Submodule.mem_map_equiv, Submodule.restrictScalars_mem]

/-- **A semisimple representation is the sum of the isotypic components** of a family of
representations to one of which each irreducible subrepresentation is equivalent. -/
theorem iSup_isotypicComponent_eq_top [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    ⨆ i, ρ.isotypicComponent (σ i) = ⊤ := by
  rw [eq_top_iff, ← (isSemisimpleRepresentation_iff_iSup_atoms_eq_top (ρ := ρ)).1 ‹_›]
  refine iSup_le fun U ↦ ?_
  obtain ⟨i, ⟨e⟩⟩ := hσ U (isIrreducible_toRepresentation_of_isAtom U.property)
  refine le_iSup_of_le i fun v hv ↦ ?_
  have hf := apply_mem_isotypicComponent ((U.val.subtype).comp e.symm.toIntertwiningMap)
    (e ⟨v, hv⟩)
  simpa using hf

variable [DecidableEq ι]

/-- **Evaluation on the multiplicity spaces of pairwise inequivalent absolutely irreducible
representations is jointly injective**: the map `⨁ i, Hom_G(σ i, ρ) ⊗ W i → V` is injective. -/
theorem injective_directSumToModule_evalTensor (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) :
    Function.Injective (IntertwiningMap.directSumToModule fun i ↦ ρ.evalTensor (σ i)) := by
  have := fun i ↦ (hσ i).isIrreducible
  have hind : iSupIndep fun i ↦ LinearMap.range (ρ.evalTensor (σ i)).toLinearMap := by
    simpa only [range_evalTensor] using iSupIndep_isotypicComponent hσσ
  -- Evaluation factors through the inclusion of the independent ranges.
  have hfac : (DirectSum.toModule k ι V fun i ↦ (ρ.evalTensor (σ i)).toLinearMap) =
      (DirectSum.toModule k ι V fun i ↦
        (LinearMap.range (ρ.evalTensor (σ i)).toLinearMap).subtype) ∘ₗ
        DirectSum.lmap fun i ↦ (ρ.evalTensor (σ i)).toLinearMap.rangeRestrict :=
    DirectSum.linearMap_ext k fun i ↦ LinearMap.ext fun x ↦ by simp [DirectSum.lmap_lof]
  rw [← IntertwiningMap.coe_toLinearMap, IntertwiningMap.directSumToModule_toLinearMap, hfac,
    LinearMap.coe_comp]
  exact hind.dfinsupp_lsum_injective.comp <| (DirectSum.lmap_injective _).2 fun i ↦
    (LinearMap.injective_rangeRestrict_iff _).2 (evalTensor_injective (hσ i))

/-- **Evaluation on the multiplicity spaces is jointly surjective** for a semisimple
representation each of whose irreducible subrepresentations is equivalent to some `σ i`. -/
theorem surjective_directSumToModule_evalTensor [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    Function.Surjective (IntertwiningMap.directSumToModule fun i ↦ ρ.evalTensor (σ i)) := by
  rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff,
    ← iSup_isotypicComponent_eq_top hσ]
  refine iSup_le fun i ↦ ?_
  rw [← range_evalTensor]
  rintro _ ⟨x, rfl⟩
  exact ⟨DirectSum.lof k ι _ i x, by simp⟩

variable (ρ) in
/-- **The isotypic decomposition by multiplicity spaces.** Let `σ i` be pairwise inequivalent
absolutely irreducible representations, and `ρ` a semisimple representation each of whose
irreducible subrepresentations is equivalent to some `σ i`. Then evaluation is an equivalence
`⨁ i, Hom_G(σ i, ρ) ⊗ W i ≅ V`, with `G` acting trivially on each multiplicity space
`Hom_G(σ i, ρ)`. -/
noncomputable def evalDirectSumEquiv [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i))) :
    (directSum fun i ↦ (trivial k G (IntertwiningMap (σ i) ρ)).tprod (σ i)).Equiv ρ :=
  (IntertwiningMap.directSumToModule fun i ↦ ρ.evalTensor (σ i)).ofBijective
    ⟨injective_directSumToModule_evalTensor hσ hσσ, surjective_directSumToModule_evalTensor hρ⟩

@[simp]
theorem evalDirectSumEquiv_lof [ρ.IsSemisimpleRepresentation]
    (hσ : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hσσ : ∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j)
    (hρ : ∀ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible →
      ∃ i, Nonempty (U.toRepresentation.Equiv (σ i)))
    (i : ι) (x : IntertwiningMap (σ i) ρ ⊗[k] W i) :
    ρ.evalDirectSumEquiv hσ hσσ hρ (DirectSum.lof k ι (fun i ↦ IntertwiningMap (σ i) ρ ⊗[k] W i)
      i x) = ρ.evalTensor (σ i) x :=
  IntertwiningMap.directSumToModule_lof (fun i ↦ ρ.evalTensor (σ i)) i x

end Family

end Field

end Representation
