/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.DegreeOne
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Functoriality
import TauCeti.Algebra.Group.AddSubgroup.ToIntSubmodule
import TauCeti.GroupTheory.GroupAction.Orbit.Ker
import TauCeti.Topology.Algebra.PointTopology.Scheme.TopologicalGroup

/-!
# The first homology of a uniformised group scheme

Let `A` be a group scheme over `Spec ℂ` and `e : V → A(ℂ)` a uniformisation of its complex points
(`TauCeti.SchemePointTopology.IsUniformization`) by a finite-dimensional complex space `V`, with
kernel the lattice `Λ`. Then `e` identifies `A(ℂ)` with the quotient `V / Λ`, and the first
integral homology of `A(ℂ)` with `Λ`: the class of a loop `γ` in `A(ℂ)` corresponds to
`Γ 1 - Γ 0`, for any continuous lift `Γ` of `γ` to `V`. Dually, the first cohomology group
`H¹(A(ℂ); M)` is `Hom(Λ, M)` for every abelian group `M`.

Both identifications are natural: a homomorphism `g : A ⟶ B` of uniformised group schemes acts on
first homology as the map of lattices `TauCeti.SchemePointTopology.IsUniformization.latticeMap`,
and on first cohomology as precomposition with it. For `A = B` and `g` the identity, this compares
the identifications of two uniformisations of the same group.

The quotient `V / Λ` is written as the orbit space `AddAction.orbitRel.Quotient e.ker V` of
translation by `Λ`, the form in which the homology of lattice quotients is computed
(`AddSubgroup.firstHomologyEquivOfHomeomorph`). Singular chains with integer coefficients are
defined on spaces in the lowest universe, so `V` is a type in `Type`.

## Main definitions

* `TauCeti.SchemePointTopology.IsUniformization.orbitRelQuotientHomeomorph`: the homeomorphism
  `V / Λ ≃ₜ A(ℂ)`, `[v] ↦ e v`.
* `TauCeti.SchemePointTopology.IsUniformization.firstHomologyEquiv`: the isomorphism
  `H₁(A(ℂ); ℤ) ≃ Λ`.
* `TauCeti.SchemePointTopology.IsUniformization.firstCohomologyEquiv`: the isomorphism
  `H¹(A(ℂ); M) ≃ Hom(Λ, M)`.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.firstHomologyEquiv_loopClass`: the lattice vector
  of a loop.
* `TauCeti.SchemePointTopology.IsUniformization.firstHomologyEquiv_symm_apply`: the class of a
  lattice vector `x` is that of the loop `t ↦ e (t x)`.
* `TauCeti.SchemePointTopology.IsUniformization.firstHomologyEquiv_singularHomologyMap`,
  `TauCeti.SchemePointTopology.IsUniformization.firstCohomologyEquiv_singularCohomologyMap`:
  naturality.
* `TauCeti.SchemePointTopology.IsUniformization.singularKronecker_firstCohomologyEquiv_symm`: the
  two identifications are dual under the Kronecker pairing.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
* D. Mumford, *Abelian Varieties*, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at `0`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj MonoidalCategory AlgebraicTopology unitInterval
  TauCeti.HurewiczOne

open scoped TauCeti.PointTopology

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.SchemePointTopology.IsUniformization

variable {A : Over (Spec (.of ℂ))} [GrpObj A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)}

/-- **The complex points as a lattice quotient.** A uniformisation `e : V → A(ℂ)` identifies the
orbit space of translation by its kernel with `A(ℂ)`, sending the orbit of `v` to `e v`. This is
`TauCeti.SchemePointTopology.IsUniformization.quotientKerEquiv` on the model of `V / ker e` used
for homology. -/
def orbitRelQuotientHomeomorph (h : IsUniformization e) :
    AddAction.orbitRel.Quotient e.ker V ≃ₜ Points (R := ℂ) A.hom :=
  Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph (q := fun v ↦ (e v).toMul)
    ((isOpenMap_toMul.isQuotientMap continuous_toMul Additive.toMul.surjective).comp
      h.isOpenQuotientMap.isQuotientMap)
    fun _ _ ↦ Additive.toMul.injective.eq_iff.trans e.map_eq_map_iff_mem_orbit_ker

/-- The homeomorphism `V / ker e ≃ₜ A(ℂ)` sends the orbit of `v` to `e v`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_mk (h : IsUniformization e) (v : V) :
    h.orbitRelQuotientHomeomorph (_root_.Quotient.mk (AddAction.orbitRel e.ker V) v) =
      (e v).toMul :=
  Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph_mk _ _ v

/-- The inverse homeomorphism `A(ℂ) ≃ₜ V / ker e` sends `e v` to the orbit of `v`. -/
@[simp]
theorem orbitRelQuotientHomeomorph_symm_toMul (h : IsUniformization e) (v : V) :
    h.orbitRelQuotientHomeomorph.symm (e v).toMul =
      _root_.Quotient.mk (AddAction.orbitRel e.ker V) v :=
  Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph_symm_apply _ _ v

/-! ### First homology -/

/-- **The first homology of a uniformised group is the kernel of the uniformisation**: for a
uniformisation `e : V → A(ℂ)`, the isomorphism `H₁(A(ℂ); ℤ) ≃ ker e` that sends the class of a
loop to the displacement of a lift (`firstHomologyEquiv_loopClass`). -/
def firstHomologyEquiv (h : IsUniformization e) :
    ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.hom))).homology 1 ≃ₗ[ℤ]
      e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  (e.ker.firstHomologyEquivOfHomeomorph h.orbitRelQuotientHomeomorph).trans
    e.ker.toIntSubmoduleEquiv.symm

/-- The lattice vector of a homology class is the one attached to it through the homeomorphism
`V / ker e ≃ₜ A(ℂ)`. -/
theorem coe_firstHomologyEquiv (h : IsUniformization e)
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.hom))).homology 1) :
    haveI := h.discreteTopology_ker
    (h.firstHomologyEquiv c : V) =
      e.ker.firstHomologyEquivOfHomeomorph h.orbitRelQuotientHomeomorph c := by
  rw [firstHomologyEquiv, LinearEquiv.trans_apply, AddSubgroup.coe_toIntSubmoduleEquiv_symm_apply]

/-- **Period displacement.** The homology class of a loop `γ` in `A(ℂ)` corresponds to
`Γ 1 - Γ 0`, for any continuous lift `Γ` of `γ` through the uniformisation. -/
theorem firstHomologyEquiv_loopClass (h : IsUniformization e) {x : Points (R := ℂ) A.hom}
    (γ : Path x x) (Γ : C(I, V)) (hΓ : ∀ t, (e (Γ t)).toMul = γ t) :
    (h.firstHomologyEquiv (H₁AddEquivHomology ℤ (TopCat.of (Points (R := ℂ) A.hom))
      (loopClass ℤ (X := TopCat.of (Points (R := ℂ) A.hom)) γ)) : V) = Γ 1 - Γ 0 := by
  have := h.discreteTopology_ker
  rw [coe_firstHomologyEquiv]
  exact e.ker.firstHomologyEquivOfHomeomorph_loopClass _ γ Γ fun t ↦ by simp [hΓ t]

/-- The loop `t ↦ e (t x)` at `1` in `A(ℂ)`, for a vector `x` of the kernel of a uniformisation
`e`. -/
@[expose, simps]
def loop (h : IsUniformization e) (x : e.ker.toIntSubmodule) :
    Path (1 : Points (R := ℂ) A.hom) 1 where
  toFun t := (e ((t : ℝ) • (x : V))).toMul
  continuous_toFun := continuous_toMul.comp (h.continuous_of_complex.comp (by fun_prop))
  source' := by simp
  target' := by
    have hx : e x = 0 := x.property
    simp [hx]

/-- **The homology class of a lattice vector** `x` is the class of the loop `t ↦ e (t x)`. -/
theorem firstHomologyEquiv_symm_apply (h : IsUniformization e) (x : e.ker.toIntSubmodule) :
    h.firstHomologyEquiv.symm x = H₁AddEquivHomology ℤ (TopCat.of (Points (R := ℂ) A.hom))
      (loopClass ℤ (X := TopCat.of (Points (R := ℂ) A.hom)) (h.loop x)) := by
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [h.firstHomologyEquiv_loopClass (h.loop x) ⟨fun t ↦ (t : ℝ) • (x : V), by fun_prop⟩
    fun t ↦ by simp]
  simp

section Map

variable {B : Over (Spec (.of ℂ))} [GrpObj B] {V' : Type} [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] {e' : V' →+ Additive (Points (R := ℂ) B.hom)}

/-- The action of `g : A ⟶ B` on complex points is induced by the linear lift of `g`. -/
private theorem map_orbitRelQuotientHomeomorph_mk (h : IsUniformization e)
    (h' : IsUniformization e') (g : A ⟶ B) [IsMonHom g] (v : V) :
    map g.left (Over.w g) (h.orbitRelQuotientHomeomorph (_root_.Quotient.mk _ v)) =
      h'.orbitRelQuotientHomeomorph
        (_root_.Quotient.mk (AddAction.orbitRel e'.ker V') (h.linearLift h' g v)) := by
  simp

/-- **Naturality in homology.** On first homology, a homomorphism `g : A ⟶ B` of uniformised group
schemes acts as its map of lattices. -/
theorem firstHomologyEquiv_singularHomologyMap (h : IsUniformization e) (h' : IsUniformization e')
    (g : A ⟶ B) [IsMonHom g]
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.hom))).homology 1) :
    h'.firstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1
          ⟨map (R := ℂ) g.left (Over.w g), continuous_map g.left (Over.w g)⟩ c) =
      h.latticeMap h' g (h.firstHomologyEquiv c) := by
  have := h.discreteTopology_ker
  have := h'.discreteTopology_ker
  refine Subtype.ext ?_
  rw [coe_latticeMap_apply, coe_firstHomologyEquiv, coe_firstHomologyEquiv]
  exact e.ker.firstHomologyEquivOfHomeomorph_singularHomologyMap_of_mk _ e'.ker _
    (h.linearLift h' g).toAddMonoidHom (h.linearLift h' g).continuous_of_finiteDimensional _
    (h.map_orbitRelQuotientHomeomorph_mk h' g) c

/-- **Naturality of the inverse.** A homomorphism `g : A ⟶ B` of uniformised group schemes sends
the homology class of a lattice vector to the class of its image. -/
theorem singularHomologyMap_firstHomologyEquiv_symm (h : IsUniformization e)
    (h' : IsUniformization e') (g : A ⟶ B) [IsMonHom g] (x : e.ker.toIntSubmodule) :
    ContinuousMap.singularHomologyMap ℤ 1
        ⟨map (R := ℂ) g.left (Over.w g), continuous_map g.left (Over.w g)⟩
        (h.firstHomologyEquiv.symm x) =
      h'.firstHomologyEquiv.symm (h.latticeMap h' g x) := by
  rw [LinearEquiv.eq_symm_apply, firstHomologyEquiv_singularHomologyMap h h',
    LinearEquiv.apply_symm_apply]

end Map

/-! ### First cohomology -/

variable (M : ModuleCat.{0} ℤ)

/-- **The first cohomology of a uniformised group is the dual of the kernel of the
uniformisation**: for a uniformisation `e : V → A(ℂ)` and an abelian group `M`, the isomorphism
`H¹(A(ℂ); M) ≃ Hom(ker e, M)` that sends a class to its Kronecker pairing with
`H₁(A(ℂ); ℤ) = ker e`. -/
def firstCohomologyEquiv (h : IsUniformization e) :
    (TopCat.of (Points (R := ℂ) A.hom)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1 ≃+
      (e.ker.toIntSubmodule →ₗ[ℤ] M) :=
  -- As in `AddSubgroup.orbitRelQuotientFirstCohomologyEquiv`, `LinearEquiv.toAddEquiv` would
  -- synthesize another `ℤ`-module structure on the target.
  -- The source of `h.firstHomologyEquiv` is the homology of `singularChains ℤ`, where a value of
  -- the singular homology functor at `𝟙_ (ModuleCat ℤ)` is expected. The two are equal by
  -- definition: `𝟙_ (ModuleCat ℤ)` is `ModuleCat.of ℤ ℤ`, and
  -- `TauCeti.singularHomologyFunctor_obj_obj` is `rfl`.
  { (TopCat.of _).singularCohomologyOneLinearEquivOfHomologyLinearEquiv M
      h.firstHomologyEquiv with }

/-- The homomorphism of a class `α ∈ H¹(A(ℂ); M)` takes a lattice vector `x` to the Kronecker
pairing of `α` with the homology class of `x`. -/
theorem firstCohomologyEquiv_apply (h : IsUniformization e)
    (α : (TopCat.of (Points (R := ℂ) A.hom)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1)
    (x : e.ker.toIntSubmodule) :
    h.firstCohomologyEquiv M α x =
      (TopCat.of (Points (R := ℂ) A.hom)).singularKronecker ℤ 1 α
        (h.firstHomologyEquiv.symm x) :=
  -- `h.firstHomologyEquiv` is read on the singular homology functor, as in `firstCohomologyEquiv`
  (TopCat.of _).singularCohomologyOneLinearEquivOfHomologyLinearEquiv_apply M
    h.firstHomologyEquiv α x

/-- The Kronecker pairing of the class of a homomorphism `χ : ker e → M` with a homology class `c`
is `χ` evaluated at the lattice vector of `c`. -/
@[simp]
theorem singularKronecker_firstCohomologyEquiv_symm (h : IsUniformization e)
    (χ : e.ker.toIntSubmodule →ₗ[ℤ] M)
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.hom))).homology 1) :
    (TopCat.of (Points (R := ℂ) A.hom)).singularKronecker ℤ 1
        ((h.firstCohomologyEquiv M).symm χ) c = χ (h.firstHomologyEquiv c) :=
  -- `h.firstHomologyEquiv` is read on the singular homology functor, as in `firstCohomologyEquiv`
  (TopCat.of _).singularKronecker_singularCohomologyOneLinearEquivOfHomologyLinearEquiv_symm M
    h.firstHomologyEquiv χ c

/-- **Naturality in cohomology.** Pulling a class of `H¹(B(ℂ); M)` back along a homomorphism
`g : A ⟶ B` of uniformised group schemes composes its homomorphism with the map of lattices of
`g`. -/
theorem firstCohomologyEquiv_singularCohomologyMap {B : Over (Spec (.of ℂ))} [GrpObj B] {V' : Type}
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V']
    {e' : V' →+ Additive (Points (R := ℂ) B.hom)} (h : IsUniformization e)
    (h' : IsUniformization e') (g : A ⟶ B) [IsMonHom g]
    (α : (TopCat.of (Points (R := ℂ) B.hom)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ M 1) :
    h.firstCohomologyEquiv M
        (TopCat.singularCohomologyMap (TopCat.ofHom
          ⟨map (R := ℂ) g.left (Over.w g), continuous_map g.left (Over.w g)⟩) 1 α) =
      h'.firstCohomologyEquiv M α ∘ₗ h.latticeMap h' g := by
  ext x
  rw [firstCohomologyEquiv_apply, TopCat.singularKronecker_naturality, LinearMap.comp_apply,
    firstCohomologyEquiv_apply]
  have hx := h.singularHomologyMap_firstHomologyEquiv_symm h' g x
  rw [ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map] at hx
  -- The class `h.firstHomologyEquiv.symm x` lies in the homology of `singularChains ℤ`, which is
  -- the value of the singular homology functor by definition only (see `firstCohomologyEquiv`), so
  -- `rw [ConcreteCategory.comp_apply]` does not apply; the term is checked up to that equality.
  exact (ConcreteCategory.comp_apply _ _ _).trans (congrArg _ hx)

end TauCeti.SchemePointTopology.IsUniformization
