/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Ext.EulerAdmissible
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Yoneda.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.VertexSimpleModule

/-!
# Graded and ungraded Ext between the vertex simples of a path algebra

Let `kQ` carry its path-length grading, extended by zero to `ℤ`, and let `Sᵢ` be the graded vertex
simples, concentrated in degree zero. With the shift convention `(M{d})ₚ = M_{p-d}`, the linear
first-arrow resolution

```text
0 ⟶ ⨁_{a : i ⟶ l} (kQ eₗ){1} ⟶ kQ eᵢ ⟶ Sᵢ ⟶ 0
```

determines every group `Extⁿ(Sᵢ, Sⱼ{d})`. It vanishes unless `n = d` and `n ≤ 1`. For `n = d = 0` it
is the space of graded maps `Sᵢ ⟶ Sⱼ`, of rank one if `i = j` and zero otherwise. For `n = d = 1`
it is free on the Yoneda classes of the arrows `i ⟶ j`. These statements hold over any commutative
coefficient ring.

So the sum over all internal degrees `d` has at most one nonzero term in each cohomological degree
`n`, namely `d = n`.
Over a field that sum is the ungraded `Extⁿ(Sᵢ, Sⱼ)`, whose dimension is therefore `δᵢⱼ` for
`n = 0`, the number of arrows `i ⟶ j` for `n = 1`, and zero for `n ≥ 2`. This holds for every finite
quiver: the general comparison `TauCeti.GradedModuleCat.isGradedExtComparison_toModuleCat` asks for
a left Noetherian algebra, but the vertex simples have a projective resolution of length one with
finitely generated terms, which replaces that hypothesis.

## Main definitions

* `TauCeti.PathAlgebra.gradedExtVertexSimpleBasis`: the basis of `Ext¹(Sᵢ, Sⱼ{1})` indexed by the
  arrows `i ⟶ j`, for the bigraded Ext groups `TauCeti.GradedExt`.

## Main results

* `TauCeti.PathAlgebra.subsingleton_gradedExt_gradedVertexSimple_of_ne` and
  `TauCeti.PathAlgebra.subsingleton_gradedExt_gradedVertexSimple_of_two_le`: the vanishing of
  `Extⁿ(Sᵢ, Sⱼ{d})` for `n ≠ d` and for `n ≥ 2`.
* `TauCeti.PathAlgebra.finrank_gradedExt_zero_gradedVertexSimple` and
  `TauCeti.PathAlgebra.finrank_gradedExt_one_gradedVertexSimple`: the ranks for `n = 0` and
  `n = 1` in every internal degree, with their sums over `d` in
  `TauCeti.PathAlgebra.finrank_directSum_gradedExt_zero_gradedVertexSimple` and
  `TauCeti.PathAlgebra.finrank_directSum_gradedExt_one_gradedVertexSimple`.
* `TauCeti.PathAlgebra.gradedExtForget_gradedVertexSimple_bijective`: for every graded module `M`,
  the natural map from `⨁_d Extⁿ(Sᵢ, M{d})` to the ungraded `Extⁿ(Sᵢ, M)` is bijective.
* `TauCeti.PathAlgebra.isGradedExtComparison_gradedVertexSimple`: so `(Sᵢ, M)` is a graded Ext
  comparison pair with its underlying modules.
* `TauCeti.PathAlgebra.finrank_ext_zero_toModuleCat_gradedVertexSimple`
  and `TauCeti.PathAlgebra.finrank_ext_one_toModuleCat_gradedVertexSimple`: the ungraded Ext groups
  of the underlying modules in degrees zero and one. Those in degree `n ≥ 2` vanish by
  `TauCeti.hasProjectiveDimensionLT_two_pathAlgebra`.
* `TauCeti.PathAlgebra.nonempty_iso_toModuleCat_gradedVertexSimple`: the module underlying the
  graded vertex simple is the vertex simple `TauCeti.vertexSimpleModule`.
* `TauCeti.PathAlgebra.finrank_ext_one_vertexSimpleModule`: the dimension of `Ext¹(Sᵢ, Sⱼ)` between
  vertex simples is the number of arrows `i ⟶ j`.

## References

* I. Assem, D. Simson and A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras I*, Chapter III, Sections 2--3, for the projective resolution of a vertex simple and
  the count of arrows by `Ext¹`.
* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Section 2.1, for the diagonal vanishing of graded Ext computed by a linear resolution.
* Z. Dancso and A. Licata, "Koszul algebras and flow lattices", Section 2.2, for the shift
  convention.
-/

public section

noncomputable section

namespace TauCeti.PathAlgebra

open CategoryTheory CategoryTheory.Abelian
open scoped _root_.DirectSum

universe t t' u v w

attribute [local instance] integerGradedAlgebra

section Graded

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]

/-- **`Extⁿ(Sᵢ, Sⱼ{d})` vanishes off the diagonal** `n = d`, by linearity of the first-arrow
resolution. -/
theorem subsingleton_gradedExt_gradedVertexSimple_of_ne (i j : Q) [Finite ((l : Q) × (i ⟶ l))]
    {n : ℕ} {d : ℤ} (hnd : (n : ℤ) ≠ d) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) n d) :=
  (isLinear_gradedVertexSimpleProjectiveResolution k Q i).subsingleton_gradedExt_of_ne
    (fun _ hp => gradedVertexSimple_piece_eq_bot k Q j hp) hnd

/-- `Extⁿ(Sᵢ, M{d})` vanishes for `n ≥ 2` and every graded module `M`, since `Sᵢ` has projective
dimension at most one. -/
theorem subsingleton_gradedExt_gradedVertexSimple_of_two_le (i : Q)
    [Finite ((l : Q) × (i ⟶ l))] (M : GradedModuleCat.{max u v w} (integerGrade k Q)) {n : ℕ}
    (hn : 2 ≤ n) (d : ℤ) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) M n d) :=
  have := hasProjectiveDimensionLT_two_gradedVertexSimple k Q i
  HasProjectiveDimensionLT.subsingleton _ 2 n hn _

/-- `Ext⁰(Sᵢ, Sⱼ{d})` vanishes in every internal degree `d` when `i ≠ j`. -/
theorem subsingleton_gradedExt_zero_gradedVertexSimple_of_ne {i j : Q} (hij : i ≠ j) (d : ℤ) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) := by
  -- The shift changes only the grading, so graded maps `Sᵢ ⟶ Sⱼ{d}` are linear maps `Sᵢ → Sⱼ`.
  have : Subsingleton (gradedVertexSimple k Q i →ₗ[pathAlgebra k Q]
      (gradedVertexSimple k Q j).shiftObj d) :=
    subsingleton_gradedVertexSimple_linearMap_of_ne k Q hij
  have : Subsingleton (gradedVertexSimple k Q i ⟶ (gradedVertexSimple k Q j).shiftObj d) :=
    ⟨fun _ _ => GradedModuleCat.hom_ext (Subsingleton.elim _ _)⟩
  exact (GradedModuleCat.gradedExtZeroEquivHom _ _ d).injective.subsingleton

/-- **The ranks of `Ext⁰(Sᵢ, Sⱼ{d})`**: one if `d = 0` and `i = j`, and zero otherwise. -/
theorem finrank_gradedExt_zero_gradedVertexSimple [Nontrivial k] [DecidableEq Q] (i j : Q)
    (d : ℤ) :
    Module.finrank k (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) =
        if d = 0 ∧ i = j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [(GradedModuleCat.gradedExtZeroEquivHom _ _ 0).finrank_eq,
      ← GradedModuleCat.shiftFunctor_obj,
      (Linear.homCongr k (Iso.refl _) ((GradedModuleCat.shiftFunctorZeroIso (integerGrade k Q)).app
        (gradedVertexSimple k Q i))).finrank_eq,
      Functor.id_obj, (gradedVertexSimpleEndEquiv k Q i).finrank_eq, Module.finrank_self]
  · have : Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
        (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) := by
      rcases eq_or_ne i j with rfl | hij
      · exact GradedModuleCat.subsingleton_gradedExt_zero_of_isGeneratedInDegree
          (isGeneratedInDegree_zero_gradedVertexSimple k Q i)
          (fun _ hp => gradedVertexSimple_piece_eq_bot k Q i hp) (by simpa using h)
      · exact subsingleton_gradedExt_zero_gradedVertexSimple_of_ne k hij d
    exact Module.finrank_zero_of_subsingleton

/-- **The arrows `i ⟶ j` index a basis of `Ext¹(Sᵢ, Sⱼ{1})`**: the classes
`TauCeti.PathAlgebra.gradedArrowExtClass`, for the bigraded Ext groups `TauCeti.GradedExt`. -/
def gradedExtVertexSimpleBasis (i j : Q) [Finite ((l : Q) × (i ⟶ l))] :
    Module.Basis (i ⟶ j) k (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 1 1) :=
  (gradedArrowExtClassBasis k i j).map
    (extLinearEquivOfIso k (Iso.refl _)
      ((GradedModuleCat.shiftPowIso (integerGrade k Q) 1).app (gradedVertexSimple k Q j)).symm 1)

/-- The basis vector of an arrow is its Yoneda class, transported along the identification of the
first power of the shift with the shift by one. -/
@[simp]
theorem gradedExtVertexSimpleBasis_apply {i j : Q} [Finite ((l : Q) × (i ⟶ l))] (a : i ⟶ j) :
    gradedExtVertexSimpleBasis k i j a = (gradedArrowExtClass k a).comp
      (Ext.mk₀ (((GradedModuleCat.shiftPowIso (integerGrade k Q) 1).app
        (gradedVertexSimple k Q j)).inv)) (add_zero 1) := by
  rw [gradedExtVertexSimpleBasis, Module.Basis.map_apply, gradedArrowExtClassBasis_apply]
  exact (extLinearEquivOfIso_apply ..).trans (Ext.mk₀_id_comp _)

/-- **The ranks of `Ext¹(Sᵢ, Sⱼ{d})`**: the number of arrows `i ⟶ j` if `d = 1`, and zero
otherwise. -/
theorem finrank_gradedExt_one_gradedVertexSimple [Nontrivial k] (i j : Q)
    [Finite ((l : Q) × (i ⟶ l))] (d : ℤ) :
    Module.finrank k (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 1 d) =
        if d = 1 then Nat.card (i ⟶ j) else 0 := by
  split_ifs with hd
  · subst hd
    exact Module.finrank_eq_nat_card_basis (gradedExtVertexSimpleBasis k i j)
  · have := subsingleton_gradedExt_gradedVertexSimple_of_ne.{t} k i j (n := 1) (d := d)
      (by simpa using Ne.symm hd)
    exact Module.finrank_zero_of_subsingleton

/-- The sum over all internal degrees of `Extⁿ(Sᵢ, Sⱼ{d})` is its single term `d = n`. -/
private def directSumGradedExtEquiv (i j : Q) [Finite ((l : Q) × (i ⟶ l))] (n : ℕ) :
    (⨁ d : ℤ, GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) n d) ≃ₗ[k]
        GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
          (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) n n :=
  DirectSum.componentLinearEquiv _ (n : ℤ) fun _ hd =>
    subsingleton_gradedExt_gradedVertexSimple_of_ne k i j hd.symm

/-- The groups `Ext⁰(Sᵢ, Sⱼ{d})` have total rank `δᵢⱼ`. -/
theorem finrank_directSum_gradedExt_zero_gradedVertexSimple [Nontrivial k] [DecidableEq Q]
    (i j : Q) :
    Module.finrank k (⨁ d : ℤ, GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) = if i = j then 1 else 0 := by
  rw [(DirectSum.componentLinearEquiv _ 0 fun _ hd =>
      GradedModuleCat.subsingleton_gradedExt_zero_of_isGeneratedInDegree
        (isGeneratedInDegree_zero_gradedVertexSimple k Q i)
        (fun _ hp => gradedVertexSimple_piece_eq_bot k Q j hp) hd).finrank_eq,
    finrank_gradedExt_zero_gradedVertexSimple]
  simp

/-- The groups `Ext¹(Sᵢ, Sⱼ{d})` have as total rank the number of arrows `i ⟶ j`. -/
theorem finrank_directSum_gradedExt_one_gradedVertexSimple [Nontrivial k] (i j : Q)
    [Finite ((l : Q) × (i ⟶ l))] :
    Module.finrank k (⨁ d : ℤ, GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 1 d) = Nat.card (i ⟶ j) := by
  rw [(directSumGradedExtEquiv k i j 1).finrank_eq, finrank_gradedExt_one_gradedVertexSimple]
  simp

end Graded

/-! ### The underlying ungraded modules -/

/-- `Ext⁰(Sᵢ, Sⱼ)` vanishes for `i ≠ j`, for the underlying modules of the graded vertex simples
over any commutative ring. -/
theorem subsingleton_ext_zero_toModuleCat_gradedVertexSimple_of_ne (k : Type w) [CommRing k]
    {Q : Type u} [Quiver.{v} Q] [Finite Q]
    [HasExt.{t'} (ModuleCat.{max u v w} (pathAlgebra k Q))] {i j : Q} (hij : i ≠ j) :
    Subsingleton (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 0) :=
  -- The object `toModuleCat.obj M` has the same underlying module as `M`.
  have : Subsingleton (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i)
      →ₗ[pathAlgebra k Q] GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) :=
    subsingleton_gradedVertexSimple_linearMap_of_ne k Q hij
  (Ext.homEquiv₀.trans ModuleCat.homEquiv).injective.subsingleton

section Ungraded

variable (k : Type w) [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- **Graded and ungraded `Ext` out of `Sᵢ` agree after summing over internal degrees**: for every
graded module `M` the natural map `⨁_d Extⁿ(Sᵢ, M{d}) → Extⁿ(Sᵢ, M)` forgetting the grading is
bijective. Unlike in `TauCeti.GradedModuleCat.gradedExtForget_bijective`, the path algebra need not
be left Noetherian, since the terms of the first-arrow resolution of `Sᵢ` are finitely generated. -/
theorem gradedExtForget_gradedVertexSimple_bijective
    [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]
    [HasExt.{t'} (ModuleCat.{max u v w} (pathAlgebra k Q))] (i : Q) [Finite ((l : Q) × (i ⟶ l))]
    (M : GradedModuleCat.{max u v w} (integerGrade k Q)) (n : ℕ) :
    Function.Bijective (GradedModuleCat.gradedExtForget.{t, t'} (integerGrade k Q)
      (gradedVertexSimple k Q i) M n) := by
  cases n with
  | zero =>
    have := gradedFiniteModules_iff.1 (gradedFiniteModules_gradedVertexSimple k Q i)
    rw [GradedModuleCat.gradedExtForget_zero]
    exact (GradedModuleCat.gradedExtZeroForgetEquiv (integerGrade k Q) _ M).bijective
  | succ n =>
    obtain ⟨_, _⟩ :=
      gradedFiniteProjectiveModules_iff.1 (gradedFiniteProjectiveModules_gradedArrowSum k Q i)
    obtain ⟨_, _⟩ := gradedFiniteProjectiveModules_iff.1
      (gradedFiniteProjectiveModules_gradedVertexProjective k Q i)
    exact GradedModuleCat.gradedExtForget_bijective_of_shortExact
      (shortExact_gradedArrowSumToVertexProjective k Q i) M n
      (GradedModuleCat.gradedExtForget_bijective_of_projective _ M n)
      (GradedModuleCat.gradedExtForget_bijective_of_projective _ M n).2

/-- **`Sᵢ` and any graded module form a graded Ext comparison pair with their underlying modules**:
`⨁_d Extⁿ(Sᵢ, M{d})` is `Extⁿ(Sᵢ, M)` for every `n`, whether or not the path algebra is left
Noetherian. For general finitely generated graded modules in place of `Sᵢ` the Noetherian hypothesis
of `TauCeti.GradedModuleCat.isGradedExtComparison_toModuleCat` cannot be dropped. -/
theorem isGradedExtComparison_gradedVertexSimple
    [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))]
    [HasExt.{t'} (ModuleCat.{max u v w} (pathAlgebra k Q))] (i : Q) [Finite ((l : Q) × (i ⟶ l))]
    (M : GradedModuleCat.{max u v w} (integerGrade k Q)) :
    IsGradedExtComparison.{t, t'} k (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) M
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj M) :=
  ⟨fun n => ⟨.ofBijective _ (gradedExtForget_gradedVertexSimple_bijective k i M n)⟩⟩

variable [HasExt.{t'} (ModuleCat.{max u v w} (pathAlgebra k Q))]

/-- `Ext⁰(Sᵢ, Sⱼ)`, the space of maps between the underlying modules of the vertex simples, has
dimension `δᵢⱼ`. -/
theorem finrank_ext_zero_toModuleCat_gradedVertexSimple [DecidableEq Q] (i j : Q) :
    Module.finrank k (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 0) = if i = j then 1 else 0 := by
  have := HasExt.standard (GradedModuleCat.{max u v w} (integerGrade k Q))
  have := gradedFiniteModules_iff.1 (gradedFiniteModules_gradedVertexSimple k Q i)
  rw [← (GradedModuleCat.gradedExtZeroForgetEquiv (integerGrade k Q) _ _).finrank_eq,
    finrank_directSum_gradedExt_zero_gradedVertexSimple]

/-- The arrows `i ⟶ j` index a basis of the ungraded `Ext¹(Sᵢ, Sⱼ)`: the graded comparison
identifies it with `Ext¹(Sᵢ, Sⱼ{1})`, on which the arrow classes are a basis. -/
private def extVertexSimpleBasis (i j : Q) [Finite ((l : Q) × (i ⟶ l))] :
    Module.Basis (i ⟶ j) k (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 1) :=
  have := HasExt.standard (GradedModuleCat.{max u v w} (integerGrade k Q))
  (gradedExtVertexSimpleBasis k i j).map <| (directSumGradedExtEquiv k i j 1).symm.trans <|
    .ofBijective _ (gradedExtForget_gradedVertexSimple_bijective k i (gradedVertexSimple k Q j) 1)

/-- **`Ext¹(Sᵢ, Sⱼ)` counts the arrows `i ⟶ j`**, for the underlying modules of the vertex
simples. The path algebra need not be finite-dimensional or Noetherian. -/
theorem finrank_ext_one_toModuleCat_gradedVertexSimple (i j : Q) [Finite ((l : Q) × (i ⟶ l))] :
    Module.finrank k (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 1) = Nat.card (i ⟶ j) :=
  Module.finrank_eq_nat_card_basis (extVertexSimpleBasis k i j)

/-- `Ext¹(Sᵢ, Sⱼ)` is finite-dimensional, for the underlying modules of the vertex simples. -/
theorem finiteDimensional_ext_one_toModuleCat_gradedVertexSimple (i j : Q)
    [Finite ((l : Q) × (i ⟶ l))] :
    FiniteDimensional k (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 1) :=
  have : Finite (i ⟶ j) :=
    .of_injective (fun a => (⟨j, a⟩ : (l : Q) × (i ⟶ l))) sigma_mk_injective
  .of_basis (extVertexSimpleBasis k i j)

end Ungraded

section VertexSimpleModule

variable (k : Type (max u v)) [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- **The module underlying the graded vertex simple is the vertex simple.** -/
theorem nonempty_iso_toModuleCat_gradedVertexSimple (i : Q) :
    Nonempty (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i) ≅
      vertexSimpleModule k Q i) := by
  refine nonempty_iso_vertexSimpleModule_of_generator
    (M := GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
    (gradedVertexSimpleGenerator k Q i) (gradedVertexSimpleGenerator_ne_zero k Q i)
    (vertexIdempotent_smul_gradedVertexSimpleGenerator_self k Q i)
    (fun y => ⟨gradedVertexSimpleEquiv k Q i y, ?_⟩) fun a => ?_
  · -- The scalars act on an object of `ModuleCat (pathAlgebra k Q)` through the algebra map.
    exact (algebraMap_smul (pathAlgebra k Q) _ (gradedVertexSimpleGenerator k Q i)).trans
      (gradedVertexSimpleEquiv_smul_gradedVertexSimpleGenerator k Q i y)
  · -- `toModuleCat.obj M` has the same underlying module as `M`.
    refine (smul_gradedVertexSimpleGenerator k Q i (ofArrow a)).trans ?_
    rw [trivialCoeff_ofArrow, Pi.zero_apply]
    exact zero_smul k (gradedVertexSimpleGenerator k Q i)

variable [HasExt.{t'} (ModuleCat.{max u v} (pathAlgebra k Q))]

/-- **The dimension of `Ext¹(Sᵢ, Sⱼ)` between vertex simples is the number of arrows
`i ⟶ j`**, for the vertex simples of an arbitrary finite quiver, cyclic or not. -/
theorem finrank_ext_one_vertexSimpleModule (i j : Q) [Finite ((l : Q) × (i ⟶ l))] :
    Module.finrank k (Ext.{t'} (vertexSimpleModule k Q i) (vertexSimpleModule k Q j) 1) =
      Nat.card (i ⟶ j) := by
  obtain ⟨ei⟩ := nonempty_iso_toModuleCat_gradedVertexSimple k i
  obtain ⟨ej⟩ := nonempty_iso_toModuleCat_gradedVertexSimple k j
  rw [← (extLinearEquivOfIso k ei ej 1).finrank_eq, finrank_ext_one_toModuleCat_gradedVertexSimple]

end VertexSimpleModule

end TauCeti.PathAlgebra
