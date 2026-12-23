/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Basic
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.ExtZero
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

So the sum over all internal degrees `d` has a single nonzero term in each cohomological degree.
Over a field that sum is the ungraded `Extⁿ(Sᵢ, Sⱼ)`, whose dimension is therefore `δᵢⱼ` for
`n = 0`, the number of arrows `i ⟶ j` for `n = 1`, and zero for `n ≥ 2`. This holds for every finite
quiver: the general comparison `TauCeti.GradedModuleCat.isGradedExtComparison_toModuleCat` asks for
a left Noetherian algebra, but the vertex simples have a finite projective resolution of length one,
which replaces that hypothesis.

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
* `TauCeti.PathAlgebra.isGradedExtComparison_gradedVertexSimple`: the pairs `(Sᵢ, Sⱼ)` are graded
  Ext comparison pairs with their underlying modules.
* `TauCeti.PathAlgebra.finrank_ext_zero_toModuleCat_gradedVertexSimple`,
  `TauCeti.PathAlgebra.finrank_ext_one_toModuleCat_gradedVertexSimple` and
  `TauCeti.PathAlgebra.subsingleton_ext_toModuleCat_gradedVertexSimple_of_two_le`: the ungraded Ext
  groups of the underlying modules.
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
  GradedModuleCat.subsingleton_gradedExt_iff_subsingleton_ext_shiftObj.2 <|
    (isLinear_gradedVertexSimpleProjectiveResolution k Q i).subsingleton_ext_shiftObj_of_ne
      (fun _ hp => gradedVertexSimple_piece_eq_bot k Q j hp) n d hnd

/-- `Extⁿ(Sᵢ, Sⱼ{d})` vanishes for `n ≥ 2`, since `Sᵢ` has projective dimension at most one. -/
theorem subsingleton_gradedExt_gradedVertexSimple_of_two_le (i j : Q)
    [Finite ((l : Q) × (i ⟶ l))] {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) n d) :=
  have := hasProjectiveDimensionLT_two_gradedVertexSimple k Q i
  HasProjectiveDimensionLT.subsingleton _ 2 n hn _

/-- If `X` is generated in degree `e`, then `Ext⁰(X, Sⱼ{d})` vanishes for `d ≠ e`. -/
private theorem subsingleton_gradedExt_zero_of_isGeneratedInDegree
    {X : GradedModuleCat.{max u v w} (integerGrade k Q)} {d e : ℤ}
    (hX : X.grading.IsGeneratedInDegree (pathAlgebra k Q) e) (j : Q) (hd : d ≠ e) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q)) X
      (gradedVertexSimple k Q j) 0 d) :=
  have := GradedModuleCat.subsingleton_hom_shiftObj_of_isGeneratedInDegree hX
    (fun _ hp => gradedVertexSimple_piece_eq_bot k Q j hp) hd
  (GradedModuleCat.gradedExtZeroEquivHom X _ d).injective.subsingleton

/-- In internal degree zero, `Ext⁰(Sᵢ, Sⱼ{0})` is the space of graded maps `Sᵢ ⟶ Sⱼ`. -/
private def gradedExtZeroZeroEquiv (i j : Q) :
    GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 0 ≃ₗ[k]
        (gradedVertexSimple k Q i ⟶ gradedVertexSimple k Q j) :=
  (GradedModuleCat.gradedExtZeroEquivHom _ _ 0).trans <| Linear.homCongr k (Iso.refl _)
    ((GradedModuleCat.shiftFunctorZeroIso (integerGrade k Q)).app (gradedVertexSimple k Q j))

/-- `Ext⁰(Sᵢ, Sⱼ{d})` vanishes in every internal degree `d` when `i ≠ j`. -/
theorem subsingleton_gradedExt_zero_gradedVertexSimple {i j : Q} (hij : i ≠ j) (d : ℤ) :
    Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have := subsingleton_gradedVertexSimple_hom_of_ne k Q hij
    exact (gradedExtZeroZeroEquiv k i j).injective.subsingleton
  · exact subsingleton_gradedExt_zero_of_isGeneratedInDegree k
      (isGeneratedInDegree_zero_gradedVertexSimple k Q i) j hd

/-- **The ranks of `Ext⁰(Sᵢ, Sⱼ{d})`**: one if `d = 0` and `i = j`, and zero otherwise. -/
theorem finrank_gradedExt_zero_gradedVertexSimple [Nontrivial k] [DecidableEq Q] (i j : Q)
    (d : ℤ) :
    Module.finrank k (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) =
        if d = 0 ∧ i = j then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [(gradedExtZeroZeroEquiv k i i).finrank_eq, ← (gradedVertexSimpleEndEquiv k Q i).finrank_eq,
      Module.finrank_self]
  · have : Subsingleton (GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
        (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) := by
      rcases eq_or_ne i j with rfl | hij
      · exact subsingleton_gradedExt_zero_of_isGeneratedInDegree k
          (isGeneratedInDegree_zero_gradedVertexSimple k Q i) i (by simpa using h)
      · exact subsingleton_gradedExt_zero_gradedVertexSimple k hij d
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
      subsingleton_gradedExt_zero_of_isGeneratedInDegree k
        (isGeneratedInDegree_zero_gradedVertexSimple k Q i) j hd).finrank_eq,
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

section Ungraded

variable (k : Type w) [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- The first-arrow sequence of `Sᵢ` stays short exact after forgetting the grading. -/
private theorem shortExact_map_toModuleCat (i : Q) [Finite ((l : Q) × (i ⟶ l))] :
    ((ShortComplex.mk _ _
      (gradedArrowSumToVertexProjective_comp_gradedVertexProjectiveToSimple k Q i)).map
        GradedModuleCat.toModuleCat).ShortExact :=
  (shortExact_gradedArrowSumToVertexProjective k Q i).map_of_exact _

private theorem projective_toModuleCat_gradedVertexProjective (i : Q) :
    Projective (GradedModuleCat.toModuleCat.obj (gradedVertexProjective k Q i)) :=
  have : Module.Projective (pathAlgebra k Q)
      (GradedModuleCat.toModuleCat.obj (gradedVertexProjective k Q i)) :=
    moduleProjective_gradedVertexProjective k Q i
  ModuleCat.projective_of_categoryTheory_projective _

private theorem projective_toModuleCat_gradedArrowSum (i : Q) [Finite ((l : Q) × (i ⟶ l))] :
    Projective (GradedModuleCat.toModuleCat.obj (gradedArrowSum k Q i)) :=
  have : Module.Projective (pathAlgebra k Q)
      (GradedModuleCat.toModuleCat.obj (gradedArrowSum k Q i)) :=
    (gradedFiniteProjectiveModules_iff.1 (gradedFiniteProjectiveModules_gradedArrowSum k Q i)).2
  ModuleCat.projective_of_categoryTheory_projective _

/-- Every module map `kQ eᵢ ⟶ Sⱼ` restricts to zero on the left ideal of the arrows out of `i`,
since the arrows kill `Sⱼ`. -/
private theorem map_gradedArrowSumToVertexProjective_comp_eq_zero (i j : Q)
    [Finite ((l : Q) × (i ⟶ l))]
    (g : GradedModuleCat.toModuleCat.obj (gradedVertexProjective k Q i) ⟶
      GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) :
    GradedModuleCat.toModuleCat.map (gradedArrowSumToVertexProjective k Q i) ≫ g = 0 := by
  have := Fintype.ofFinite ((l : Q) × (i ⟶ l))
  refine ModuleCat.hom_ext <| LinearMap.ext fun (x : gradedArrowSum k Q i) => ?_
  have hx : trivialCoeff k Q (gradedVertexProjectiveSubtype k Q i
      ((gradedArrowSumToVertexProjective k Q i).hom x)) j = 0 := by
    rw [gradedVertexProjectiveSubtype_gradedArrowSumToVertexProjective_hom_apply]
    simp only [map_sum, map_mul, trivialCoeff_ofArrow, mul_zero, Finset.sum_const_zero,
      Pi.zero_apply]
  -- `toModuleCat` keeps the underlying linear maps, so the composite evaluates `g` on the image.
  change g.hom ((gradedArrowSumToVertexProjective k Q i).hom x) = 0
  rw [← gradedVertexProjectiveSubtype_smul_gradedVertexProjectiveGenerator
    ((gradedArrowSumToVertexProjective k Q i).hom x)]
  refine (g.hom.map_smul _ _).trans ((smul_gradedVertexSimple k Q j _ _).trans ?_)
  rw [hx]
  exact zero_smul k (A := gradedVertexSimple k Q j) _

variable [HasExt.{t'} (ModuleCat.{max u v w} (pathAlgebra k Q))]

/-- The degree-zero comparison: `⨁_d Ext⁰(Sᵢ, Sⱼ{d})` is `Ext⁰(Sᵢ, Sⱼ)`. -/
private def gradedExtZeroForgetEquiv
    [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))] (i j : Q) :
    (⨁ d : ℤ, GradedExt.{t} (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j) 0 d) ≃ₗ[k]
        Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
          (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 0 :=
  have : Module.Finite (pathAlgebra k Q) (gradedVertexSimple k Q i) :=
    .of_restrictScalars_finite k (pathAlgebra k Q) _
  GradedModuleCat.gradedExtZeroForgetEquiv (integerGrade k Q) _ _

/-- `Ext⁰(Sᵢ, Sⱼ)` vanishes for `i ≠ j`, for the underlying modules of the vertex simples. -/
theorem subsingleton_ext_zero_toModuleCat_gradedVertexSimple {i j : Q} (hij : i ≠ j) :
    Subsingleton (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 0) :=
  have := HasExt.standard (GradedModuleCat.{max u v w} (integerGrade k Q))
  have (d : ℤ) := subsingleton_gradedExt_zero_gradedVertexSimple k hij d
  (gradedExtZeroForgetEquiv k i j).symm.injective.subsingleton

/-- `Ext⁰(Sᵢ, Sⱼ)`, the space of maps between the underlying modules of the vertex simples, has
dimension `δᵢⱼ`. -/
theorem finrank_ext_zero_toModuleCat_gradedVertexSimple [DecidableEq Q] (i j : Q) :
    Module.finrank k (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 0) = if i = j then 1 else 0 := by
  have := HasExt.standard (GradedModuleCat.{max u v w} (integerGrade k Q))
  rw [← (gradedExtZeroForgetEquiv k i j).finrank_eq,
    finrank_directSum_gradedExt_zero_gradedVertexSimple]

/-- The arrows `i ⟶ j` index a basis of the ungraded `Ext¹(Sᵢ, Sⱼ)`: the connecting map of the
first-arrow sequence identifies it with the module maps `⨁_{a : i ⟶ l} kQ eₗ ⟶ Sⱼ`, and those are
the sums of their homogeneous parts, all of which have internal degree one. -/
private def extVertexSimpleBasis (i j : Q) [Finite ((l : Q) × (i ⟶ l))] :
    Module.Basis (i ⟶ j) k (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) 1) :=
  have : Finite (i ⟶ j) :=
    .of_injective (fun a => (⟨j, a⟩ : (l : Q) × (i ⟶ l))) sigma_mk_injective
  have := HasExt.standard (GradedModuleCat.{max u v w} (integerGrade k Q))
  have : Module.Finite (pathAlgebra k Q) (gradedArrowSum k Q i) :=
    gradedFiniteModules_iff.1 (gradedFiniteModules_gradedArrowSum k Q i)
  have : Projective ((ShortComplex.mk _ _
      (gradedArrowSumToVertexProjective_comp_gradedVertexProjectiveToSimple k Q i)).map
        GradedModuleCat.toModuleCat).X₂ :=
    projective_toModuleCat_gradedVertexProjective k i
  (arrowSummandProjectionBasis k i j).map <|
    (GradedModuleCat.gradedExtZeroEquivHom _ _ 1).symm.trans <|
      (DirectSum.componentLinearEquiv _ 1 fun _ hd =>
        subsingleton_gradedExt_zero_of_isGeneratedInDegree k
          (isGeneratedInDegree_one_gradedArrowSum k Q i) j hd).symm.trans <|
        (GradedModuleCat.gradedExtZeroForgetEquiv (integerGrade k Q) _ _).trans <|
          (Ext.linearEquiv₀ (R := k)).trans <| LinearEquiv.ofBijective _ <|
            homBoundary_bijective k (shortExact_map_toModuleCat k i) _
              (map_gradedArrowSumToVertexProjective_comp_eq_zero k i j)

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

/-- `Extⁿ(Sᵢ, M)` vanishes for `n ≥ 2` and every module `M`, for the underlying module of the vertex
simple `Sᵢ`. -/
theorem subsingleton_ext_toModuleCat_gradedVertexSimple_of_two_le (i : Q)
    [Finite ((l : Q) × (i ⟶ l))] (M : ModuleCat.{max u v w} (pathAlgebra k Q)) {n : ℕ}
    (hn : 2 ≤ n) :
    Subsingleton (Ext.{t'} (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i)) M n) :=
  have := projective_toModuleCat_gradedVertexProjective k i
  have := projective_toModuleCat_gradedArrowSum k i
  have : HasProjectiveDimensionLT
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i)) 2 :=
    (shortExact_map_toModuleCat k i).hasProjectiveDimensionLT_X₃ 1
      (inferInstanceAs (HasProjectiveDimensionLT
        (GradedModuleCat.toModuleCat.obj (gradedArrowSum k Q i)) 1))
      (inferInstanceAs (HasProjectiveDimensionLT
        (GradedModuleCat.toModuleCat.obj (gradedVertexProjective k Q i)) 2))
  HasProjectiveDimensionLT.subsingleton _ 2 n hn _

/-- **The vertex simples form graded Ext comparison pairs with their underlying modules**:
`⨁_d Extⁿ(Sᵢ, Sⱼ{d})` is `Extⁿ(Sᵢ, Sⱼ)` for every `n`, whether or not the path algebra is left
Noetherian. For general finitely generated graded modules the Noetherian hypothesis of
`TauCeti.GradedModuleCat.isGradedExtComparison_toModuleCat` cannot be dropped. -/
theorem isGradedExtComparison_gradedVertexSimple
    [HasExt.{t} (GradedModuleCat.{max u v w} (integerGrade k Q))] (i j : Q)
    [Finite ((l : Q) × (i ⟶ l))] :
    IsGradedExtComparison.{t, t'} k (GradedModuleCat.shift (integerGrade k Q))
      (gradedVertexSimple k Q i) (gradedVertexSimple k Q j)
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
      (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) where
  nonempty_linearEquiv
    | 0 => ⟨gradedExtZeroForgetEquiv k i j⟩
    | 1 => ⟨(directSumGradedExtEquiv k i j 1).trans
        ((gradedExtVertexSimpleBasis k i j).equiv (extVertexSimpleBasis k i j) (.refl _))⟩
    | n + 2 =>
      have := subsingleton_gradedExt_gradedVertexSimple_of_two_le.{t} k i j
        (Nat.le_add_left 2 n) ((n + 2 : ℕ) : ℤ)
      have := (directSumGradedExtEquiv.{t} k i j (n + 2)).injective.subsingleton
      have := subsingleton_ext_toModuleCat_gradedVertexSimple_of_two_le.{t'} k i
        (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q j)) (Nat.le_add_left 2 n)
      ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

end Ungraded

section VertexSimpleModule

variable (k : Type (max u v)) [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- **The module underlying the graded vertex simple is the vertex simple.** -/
theorem nonempty_iso_toModuleCat_gradedVertexSimple (i : Q) :
    Nonempty (GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i) ≅
      vertexSimpleModule k Q i) := by
  have hne : gradedVertexSimpleGenerator k Q i ≠ 0 := fun h => by
    simpa [h] using gradedVertexSimpleEquiv_symm_gradedVertexSimpleGenerator k Q i
  refine nonempty_iso_vertexSimpleModule_of_generator
    (M := GradedModuleCat.toModuleCat.obj (gradedVertexSimple k Q i))
    (gradedVertexSimpleGenerator k Q i) hne
    (vertexIdempotent_smul_gradedVertexSimpleGenerator_self k Q i)
    (fun y => ⟨(gradedVertexSimpleEquiv k Q i).symm y, ?_⟩) fun a => ?_
  · -- The scalars act on an object of `ModuleCat (pathAlgebra k Q)` through the algebra map.
    exact (algebraMap_smul (pathAlgebra k Q) _ (gradedVertexSimpleGenerator k Q i)).trans
      (gradedVertexSimpleEquiv_symm_smul_gradedVertexSimpleGenerator k Q i y)
  · refine (smul_gradedVertexSimpleGenerator k Q i (ofArrow a)).trans ?_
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
