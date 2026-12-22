/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.Topology.Category.TopCat.Cech.OpenCoverNerve
public import TauCeti.Topology.Sheaves.Cech.Pullback
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

/-!
# The Čech complex of the locally constant sheaf as the cochains of the nerve

Let `U : ι → Opens X` be a family of open subsets of a topological space `X` and `R` a ring. In
degree `n`, the Čech complex (`CategoryTheory.cechComplexFunctor`) of the sheaf
`TopCat.locallyConstantAddCommGrpSheaf X R` of locally constant `R`-valued functions has one
factor `LocallyConstant (U (a 0) ∩ ⋯ ∩ U (a n)) R` for every ordered tuple `a` of indices.

When every such tuple intersection is preconnected, a locally constant function on it is constant,
and on an empty intersection it carries no information. So a Čech cochain is determined by one
value for each tuple with nonempty intersection, that is, for each `n`-simplex of the nerve
`TauCeti.TopCat.openCoverNerve U` (`TauCeti.TopCat.cechLocallyConstantValuesEquiv`). In these
values the Čech differential is the alternating sum over the faces of a simplex
(`TauCeti.TopCat.cechLocallyConstantValues_d`), which is the coboundary of the simplicial cochains
`Hom(C(N; ℤ), R)` of the nerve in the coordinates of `TauCeti.cochainValuesEquiv`. Hence the Čech
complex of the locally constant sheaf is isomorphic, as a cochain complex of abelian groups, to the
cochains of the nerve (`TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`).

The values are natural in maps of families. A refinement `φ` of `U` by a family `V`, with
`V k ⊆ U (φ.f k)`, acts on components by restriction
(`TauCeti.TopCat.cechLocallyConstantComponent_cechComplexMap`), and pullback along a continuous
map `f : X ⟶ Y` acts by composition with `f`
(`TauCeti.TopCat.cechLocallyConstantComponent_cechComplexPullbackAlong`). On values, both become
precomposition with the map of nerves `σ ↦ φ.f ∘ σ`
(`TauCeti.TopCat.cechLocallyConstantValues_cechComplexMap`,
`TauCeti.TopCat.cechLocallyConstantValues_cechComplexMap_cechComplexPullbackAlong`); only the
intersections of the coarser family need to be preconnected. These are the chain maps through which
`TauCeti.SmoothGoodCover.transitionClass_refine` and
`TauCeti.SmoothGoodCover.transitionClass_refine_comap` move transition classes of circle bundles
between good covers. When both families have preconnected tuple intersections, the identifications
with the nerve cochains therefore carry these chain maps to the pullback of cochains along the map
of nerves (`TauCeti.TopCat.cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom`,
`TauCeti.TopCat.`
`cechComplexPullbackAlong_comp_cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom`).

Combined with the nerve theorem, this identifies the Čech cohomology of a good cover with
coefficients in `R_X` with singular cohomology; see
`TauCeti.TopCat.cechHomologyLocallyConstantIsoSingularCohomology`.

## Main definitions and results

* `TauCeti.TopCat.cechLocallyConstantComponent`: the component of a Čech cochain of `R_X` at a
  tuple, a locally constant function on the tuple intersection.
* `TauCeti.TopCat.cechLocallyConstantValues`: the values of a Čech cochain of `R_X` on the
  simplices of the nerve.
* `TauCeti.TopCat.cechLocallyConstantValues_d`: the Čech differential in these values.
* `TauCeti.TopCat.cechLocallyConstantValuesEquiv`: for preconnected tuple intersections, the
  values identify the Čech cochains with the functions on nerve simplices.
* `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains`: the Čech complex of `R_X` is the
  complex of cochains of the nerve.
* `TauCeti.TopCat.cechLocallyConstantValues_cechComplexMap` and
  `TauCeti.TopCat.cechLocallyConstantValues_cechComplexMap_cechComplexPullbackAlong`:
  refinement and pullback act on values by precomposition with the map of nerves.
* `TauCeti.TopCat.cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom` and
  `TauCeti.TopCat.`
  `cechComplexPullbackAlong_comp_cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom`
  the comparison with the nerve cochains is natural in refinements and in pullbacks.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §8 (the Čech complex of a good cover with constant coefficients as the
  cochains of its nerve).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory
open scoped Simplicial

universe u

namespace TauCeti.TopCat

section Values

variable {X : _root_.TopCat.{u}} {ι : Type u} (U : ι → Opens X) (R : Type u) [Ring R]

/-- A chosen point of the intersection of the members indexed by a simplex of the nerve, as a
point of the categorical product of these members in `Opens X`. -/
private def nerveSimplexPoint {n : ℕ} (σ : (openCoverNerve U) _⦋n⦌) :
    ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X) :=
  ⟨σ.property.some, by
    rw [← SetLike.mem_coe, coe_piObj_eq_openCoverTupleIntersection]
    exact σ.property.some_mem⟩

/-- The component at a tuple `a` of a Čech cochain of the sheaf of locally constant `R`-valued
functions: a locally constant function on the intersection `U (a 0) ∩ ⋯ ∩ U (a n)`. -/
def cechLocallyConstantComponent {n : ℕ} (a : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n →+
      LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens X) R :=
  ((cechXIso U (X.locallyConstantAddCommGrpSheaf R).obj n).hom ≫
    Pi.π (fun a : Fin (n + 1) → ι ↦
      (X.locallyConstantAddCommGrpSheaf R).obj.obj (op (∏ᶜ fun j ↦ U (a j)))) a).hom

/-- The component at a tuple is the projection of the product coordinates of the cochain. -/
theorem cechLocallyConstantComponent_apply {n : ℕ} (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent U R a x = Pi.π (fun a : Fin (n + 1) → ι ↦
      (X.locallyConstantAddCommGrpSheaf R).obj.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        ((cechXIso U (X.locallyConstantAddCommGrpSheaf R).obj n).hom x) :=
  (rfl)

/-- The values of a Čech cochain of the sheaf of locally constant `R`-valued functions on the
simplices of the nerve: at a simplex, the value of its component at a chosen point of the
intersection. When the tuple intersections are preconnected, this does not depend on the point
(`TauCeti.TopCat.cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues`). -/
def cechLocallyConstantValues (n : ℕ) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n →+
      ((openCoverNerve U) _⦋n⦌ → R) :=
  AddMonoidHom.pi fun σ ↦ (FunLike.evalAddMonoidHom _ (nerveSimplexPoint U σ)).comp
    (cechLocallyConstantComponent U R σ.val)

variable {U}

/-- Two Čech cochains of the sheaf of locally constant functions with the same components are
equal. -/
theorem cechLocallyConstantComponent_ext {n : ℕ}
    {x y : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n}
    (h : ∀ a : Fin (n + 1) → ι,
      cechLocallyConstantComponent U R a x = cechLocallyConstantComponent U R a y) :
    x = y :=
  cechComplexFunctor_obj_X_ext U _ h

/-- **The Čech differential in components.** The component of `δx` at a tuple `k` is the
alternating sum of the components of `x` at the faces `k ∘ m.succAbove`, restricted to the
intersection indexed by `k`. -/
theorem cechLocallyConstantComponent_d {n : ℕ} (k : Fin (n + 2) → ι)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent U R k
        (((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).d n (n + 1) x) =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        (cechLocallyConstantComponent U R (k ∘ m.succAbove) x).comap
          ⟨Set.inclusion (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x) :
            (∏ᶜ fun j ↦ U (k j) : Opens X) ⟶ ∏ᶜ fun j ↦ U (k (m.succAbove j))).le,
          continuous_inclusion _⟩ := by
  refine (congr($(cechComplexFunctor_obj_d_comp_cechXIso_hom_π U
    (X.locallyConstantAddCommGrpSheaf R).obj n k).hom x)).trans ?_
  refine (congrArg (· x) (map_sum (AddCommGrpCat.homAddEquiv
    (N := (X.locallyConstantAddCommGrpSheaf R).obj.obj (op (∏ᶜ fun j ↦ U (k j))))) _ _)).trans ?_
  -- Each summand is the restriction map of the sheaf of locally constant functions, which is
  -- `LocallyConstant.comap` along the inclusion of opens by definition.
  exact (sum_apply _ _ _).trans (Finset.sum_congr rfl fun m _ ↦ rfl)

/-- On a preconnected tuple intersection, the component of a Čech cochain at a simplex of the
nerve is the constant function with the value of the cochain at that simplex. -/
theorem cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve U) _⦋n⦌) (p : ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X)) :
    cechLocallyConstantComponent U R σ.val x p = cechLocallyConstantValues U R n x σ := by
  have : PreconnectedSpace ↥((∏ᶜ fun j ↦ U (σ.val j) : Opens X) : Set X) :=
    isPreconnected_iff_preconnectedSpace.mp (hU σ.val)
  exact LocallyConstant.apply_eq_of_preconnectedSpace _ _ _

/-- **The Čech differential in nerve coordinates.** When the tuple intersections are preconnected,
the value of `δx` at an `(n + 1)`-simplex `σ` of the nerve is the alternating sum of the values of
`x` at the faces of `σ`: the simplicial coboundary of the nerve. -/
theorem cechLocallyConstantValues_d {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve U) _⦋n + 1⦌) :
    cechLocallyConstantValues U R (n + 1)
        (((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).d n (n + 1) x) σ =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) •
        cechLocallyConstantValues U R n x ((openCoverNerve U).δ m σ) := by
  refine (congrArg (fun f ↦ f (nerveSimplexPoint U σ))
    (cechLocallyConstantComponent_d R σ.val x)).trans ?_
  refine (map_sum (FunLike.evalAddMonoidHom (LocallyConstant ↥(∏ᶜ fun j ↦ U (σ.val j) : Opens X) R)
    (nerveSimplexPoint U σ)) _ _).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  -- Scalar multiples and `LocallyConstant.comap` are evaluated pointwise, and the tuple of the face
  -- `δ m σ` is `σ ∘ m.succAbove` by definition of the nerve.
  exact congrArg ((-1 : ℤ) ^ (m : ℕ) • ·)
    (cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU x
      ((openCoverNerve U).δ m σ) _)

open Classical in
/-- The Čech cochain of the sheaf of locally constant functions whose component at a tuple with
nonempty intersection is the constant function with the prescribed value at that simplex of the
nerve. -/
private def cechLocallyConstantOfValues (n : ℕ) (v : (openCoverNerve U) _⦋n⦌ → R) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n :=
  (cechXIso U (X.locallyConstantAddCommGrpSheaf R).obj n).inv
    ((Concrete.productEquiv _).symm fun a ↦
      if h : (openCoverTupleIntersection U a).Nonempty then
        (LocallyConstant.const _ (v ⟨a, h⟩) : LocallyConstant ↥(∏ᶜ fun j ↦ U (a j) : Opens X) R)
      else 0)

open Classical in
private theorem cechLocallyConstantComponent_cechLocallyConstantOfValues (n : ℕ)
    (v : (openCoverNerve U) _⦋n⦌ → R) (a : Fin (n + 1) → ι) :
    cechLocallyConstantComponent U R a (cechLocallyConstantOfValues R n v) =
      if h : (openCoverTupleIntersection U a).Nonempty then LocallyConstant.const _ (v ⟨a, h⟩)
      else 0 := by
  rw [cechLocallyConstantComponent_apply, cechLocallyConstantOfValues, Iso.inv_hom_id_apply,
    Concrete.productEquiv_symm_apply_π]
  -- The two sides differ only in the reading of `0` as a section of the sheaf or as a locally
  -- constant function.
  rfl

/-- **Čech cochains of the locally constant sheaf as functions on the nerve.** When every tuple
intersection of the family is preconnected, as for a good cover, the degree-`n` Čech cochains of
the sheaf of locally constant `R`-valued functions are the `R`-valued functions on the
`n`-simplices of the nerve, by `TauCeti.TopCat.cechLocallyConstantValues`. -/
def cechLocallyConstantValuesEquiv {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n ≃+
      ((openCoverNerve U) _⦋n⦌ → R) where
  toFun := cechLocallyConstantValues U R n
  invFun := cechLocallyConstantOfValues R n
  left_inv x := cechLocallyConstantComponent_ext R fun a ↦ by
    rw [cechLocallyConstantComponent_cechLocallyConstantOfValues]
    split_ifs with h
    · ext p
      exact (cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU x ⟨a, h⟩ p).symm
    · ext p
      refine absurd ⟨p.val, ?_⟩ h
      rw [← coe_piObj_eq_openCoverTupleIntersection]
      exact p.property
  right_inv v := funext fun σ ↦ by
    simp only [cechLocallyConstantValues, AddMonoidHom.pi_apply, AddMonoidHom.comp_apply,
      cechLocallyConstantComponent_cechLocallyConstantOfValues, σ.property, dite_true,
      FunLike.evalAddMonoidHom_apply, LocallyConstant.coe_const, Function.const_apply]
    -- `⟨σ.val, _⟩` is `σ` by eta for subtypes, the simplices of the nerve.
    rfl
  map_add' := map_add _

/-- The forward map of `TauCeti.TopCat.cechLocallyConstantValuesEquiv` reads off the values on the
simplices of the nerve. -/
@[simp]
theorem coe_cechLocallyConstantValuesEquiv {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    ⇑(cechLocallyConstantValuesEquiv R hU) = cechLocallyConstantValues U R n :=
  (rfl)

/-- The inverse of `TauCeti.TopCat.cechLocallyConstantValuesEquiv` has, at a simplex of the nerve,
the constant component with the prescribed value. -/
@[simp]
theorem cechLocallyConstantComponent_cechLocallyConstantValuesEquiv_symm {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (v : (openCoverNerve U) _⦋n⦌ → R) (σ : (openCoverNerve U) _⦋n⦌) :
    cechLocallyConstantComponent U R σ.val ((cechLocallyConstantValuesEquiv R hU).symm v) =
      LocallyConstant.const _ (v σ) := by
  ext p
  rw [cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU, ←
    coe_cechLocallyConstantValuesEquiv R hU, AddEquiv.apply_symm_apply]
  rfl

end Values

section Naturality

variable {X : _root_.TopCat.{u}} {ι κ : Type u} {U : ι → Opens X} (R : Type u) [Ring R]

/-- **Refinement in components.** For a refinement `φ` of the family `U` by the family `V`, the
component of the refined Čech cochain at a tuple `a` is the component of the original cochain at
the tuple `φ.f ∘ a`, restricted to the smaller intersection. -/
@[simp]
theorem cechLocallyConstantComponent_cechComplexMap {V : κ → Opens X}
    (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) {n : ℕ} (a : Fin (n + 1) → κ)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent V R a
        ((cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ).f n x) =
      (cechLocallyConstantComponent U R (φ.f ∘ a) x).comap
        ⟨Set.inclusion (leOfHom (Limits.Pi.map fun j ↦ φ.φ (a j) :
          (∏ᶜ fun j ↦ V (a j) : Opens X) ⟶ ∏ᶜ fun j ↦ U (φ.f (a j)))), continuous_inclusion _⟩ := by
  have h := congr($(cechComplexMap_f_comp_cechXIso_hom_π
    (X.locallyConstantAddCommGrpSheaf R).obj φ n a).hom x)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h
  rw [cechLocallyConstantComponent_apply, h, cechLocallyConstantComponent_apply]
  exact TopCat.locallyConstantAddCommGrpSheaf_obj_map_apply ..

/-- **Refinement in nerve coordinates.** Let `φ` refine the family `U` by the family `V`, and let
the tuple intersections of `U` be preconnected. Then the value of the refined Čech cochain at a
simplex `σ` of the nerve of `V` is the value of the original cochain at the simplex `τ` of the
nerve of `U` with tuple `φ.f ∘ σ`: in the coordinates of
`TauCeti.TopCat.cechLocallyConstantValuesEquiv`, refinement is precomposition with the map of
nerves `σ ↦ φ.f ∘ σ`. -/
theorem cechLocallyConstantValues_cechComplexMap {V : κ → Opens X}
    (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve V) _⦋n⦌) (τ : (openCoverNerve U) _⦋n⦌) (hτ : τ.val = φ.f ∘ σ.val) :
    cechLocallyConstantValues V R n
        ((cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ).f n x) σ =
      cechLocallyConstantValues U R n x τ := by
  obtain ⟨τ, hτ'⟩ := τ
  subst hτ
  refine (LocallyConstant.congr_fun (cechLocallyConstantComponent_cechComplexMap R φ σ.val x)
    (nerveSimplexPoint V σ)).trans ?_
  exact cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU x ⟨φ.f ∘ σ.val, hτ'⟩ _

variable {Y : _root_.TopCat.{u}} (f : X ⟶ Y) {U : ι → Opens Y} {W : κ → Opens X}

/-- **Pullback in components.** For a continuous map `f : X ⟶ Y` and a family `U` of opens of `Y`,
the component of the pullback of a Čech cochain of `R_Y` at a tuple `a` of the inverse-image family
`f⁻¹(U)` is the component of the original cochain at `a`, composed with `f`. -/
@[simp]
theorem cechLocallyConstantComponent_cechComplexPullbackAlong {n : ℕ} (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj (Y.locallyConstantAddCommGrpSheaf R).obj).X n) :
    cechLocallyConstantComponent (fun i ↦ (Opens.map f).obj (U i)) R a
        ((Functor.cechComplexPullbackAlong (Opens.map f) U
          (X.locallyConstantAddCommGrpSheaf R).obj (fun _ _ ↦ inferInstance)
          (f.locallyConstantAddCommGrpComap R)).f n x) =
      (cechLocallyConstantComponent U R a x).comap
        ((f.hom.restrictPreimage ((∏ᶜ fun j ↦ U (a j) : Opens Y) : Set Y)).comp
          ⟨Set.inclusion (leOfHom (inv (piComparison (Opens.map f) fun j ↦ U (a j)) :
            (∏ᶜ fun j ↦ (Opens.map f).obj (U (a j)) : Opens X) ⟶
              (Opens.map f).obj (∏ᶜ fun j ↦ U (a j)))), continuous_inclusion _⟩) := by
  -- Compose the factor equation of the pullback with the product coordinates on both sides, as
  -- terms: the native tuple projections and the product coordinates agree only after unfolding.
  have h := (_ ≫= cechXIso_hom_π (fun i ↦ (Opens.map f).obj (U i))
    (X.locallyConstantAddCommGrpSheaf R).obj n a).trans
      ((Functor.cechComplexPullbackAlong_f_π (Opens.map f) U
        (X.locallyConstantAddCommGrpSheaf R).obj (fun _ _ ↦ inferInstance)
        (f.locallyConstantAddCommGrpComap R) n a).trans
        (cechXIso_hom_π_assoc U (Y.locallyConstantAddCommGrpSheaf R).obj n a _).symm)
  have h' := congr($(h).hom x)
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h'
  rw [cechLocallyConstantComponent_apply, h', cechLocallyConstantComponent_apply]
  -- The restriction acts on locally constant functions by `LocallyConstant.comap`; so does the
  -- coefficient map. The restriction morphism is named, since the composite hides it.
  refine (TopCat.locallyConstantAddCommGrpSheaf_obj_map_apply
    (i := (inv (piComparison (Opens.map f) fun j ↦ U (a j))).op) ..).trans ?_
  exact congrArg (LocallyConstant.comap _) (TopCat.Hom.locallyConstantAddCommGrpComap_app_apply ..)

/-- **Pullback and refinement in nerve coordinates.** Let `f : X ⟶ Y` be continuous, `U` a
family of opens of `Y` with preconnected tuple intersections, and `φ` a refinement of the
inverse-image family `f⁻¹(U)` by a family `W` of opens of `X`. Then the value of the pulled back
and refined Čech cochain at a simplex `σ` of the nerve of `W` is the value of the original cochain
at the simplex `τ` of the nerve of `U` with tuple `φ.f ∘ σ`. No condition is imposed on the
intersections of `f⁻¹(U)` or of `W`. -/
theorem cechLocallyConstantValues_cechComplexMap_cechComplexPullbackAlong
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i))
    {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens Y) : Set Y))
    (x : ((cechComplexFunctor U).obj (Y.locallyConstantAddCommGrpSheaf R).obj).X n)
    (σ : (openCoverNerve W) _⦋n⦌) (τ : (openCoverNerve U) _⦋n⦌) (hτ : τ.val = φ.f ∘ σ.val) :
    cechLocallyConstantValues W R n ((cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ).f n
        ((Functor.cechComplexPullbackAlong (Opens.map f) U
          (X.locallyConstantAddCommGrpSheaf R).obj (fun _ _ ↦ inferInstance)
          (f.locallyConstantAddCommGrpComap R)).f n x)) σ =
      cechLocallyConstantValues U R n x τ := by
  obtain ⟨τ, hτ'⟩ := τ
  subst hτ
  refine (LocallyConstant.congr_fun ((cechLocallyConstantComponent_cechComplexMap R φ σ.val _).trans
    (congrArg (LocallyConstant.comap _)
      (cechLocallyConstantComponent_cechComplexPullbackAlong R f (φ.f ∘ σ.val) x)))
    (nerveSimplexPoint W σ)).trans ?_
  exact cechLocallyConstantComponent_apply_eq_cechLocallyConstantValues R hU x ⟨φ.f ∘ σ.val, hτ'⟩ _

end Naturality

section Comparison

variable {X : _root_.TopCat.{0}} {ι : Type} {U : ι → Opens X} (R : Type) [Ring R]

/-- **The Čech complex of the locally constant sheaf is the cochain complex of the nerve.** When
every tuple intersection of the family `U` is preconnected, the Čech complex of the sheaf of
locally constant `R`-valued functions is isomorphic, as a cochain complex of abelian groups, to the
simplicial cochains `Hom(C(N; ℤ), R)` of the nerve `N` of `U`. In degree `n` a Čech cochain goes to
the cochain with the same values on the `n`-simplices of the nerve. -/
def cechComplexLocallyConstantIsoNerveCochains (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    (cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj ≅
      ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).obj
        (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
          (ModuleCat.of ℤ R)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ ((cechLocallyConstantValuesEquiv R (hU n)).trans
      (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n).symm.toAddEquiv
        ).toAddCommGrpIso)
    (by
      rintro n _ rfl
      ext x
      apply (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) (n + 1)).injective
      funext σ
      refine (cochainValuesEquiv_linearYonedaObj_d ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n
        ((cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n).symm
          (cechLocallyConstantValues U R n x)) σ).trans ?_
      refine Eq.trans ?_ (congrFun ((cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U)
        (n + 1)).apply_symm_apply _) σ).symm
      simp only [LinearEquiv.apply_symm_apply]
      exact (cechLocallyConstantValues_d R (hU n) x σ).symm)

/-- The comparison `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains` preserves the
values on the simplices of the nerve. -/
@[simp]
theorem cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) (n : ℕ)
    (x : ((cechComplexFunctor U).obj (X.locallyConstantAddCommGrpSheaf R).obj).X n) :
    (dsimp% cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n
        ((cechComplexLocallyConstantIsoNerveCochains R hU).hom.f n x)) =
      cechLocallyConstantValues U R n x :=
  (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n).apply_symm_apply _

/-- The inverse comparison `TauCeti.TopCat.cechComplexLocallyConstantIsoNerveCochains` sends a
cochain of the nerve to the Čech cochain with the same values on the simplices of the nerve. -/
@[simp]
theorem cechLocallyConstantValues_cechComplexLocallyConstantIsoNerveCochains_inv_f
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) (n : ℕ)
    (φ : (((openCoverNerve U).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObj ℤ
      (ModuleCat.of ℤ R)).X n) :
    (dsimp% cechLocallyConstantValues U R n
        ((cechComplexLocallyConstantIsoNerveCochains R hU).inv.f n φ)) =
      cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve U) n φ :=
  (cechLocallyConstantValuesEquiv R (hU n)).apply_symm_apply _

variable {κ : Type} {V : κ → Opens X}

/-- A map of Čech complexes of locally constant sheaves which acts on the values of cochains by
precomposition with a map of nerves `m` is carried by the identifications with the nerve cochains
to the pullback of cochains along `m`. -/
private theorem comp_cechComplexLocallyConstantIsoNerveCochains_hom_of_values
    {Y : _root_.TopCat.{0}} {U : ι → Opens Y} {W : κ → Opens X}
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens Y) : Set Y))
    (hW : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsPreconnected ((∏ᶜ fun j ↦ W (a j) : Opens X) : Set X))
    (m : openCoverNerve W ⟶ openCoverNerve U)
    (g : (cechComplexFunctor U).obj (Y.locallyConstantAddCommGrpSheaf R).obj ⟶
      (cechComplexFunctor W).obj (X.locallyConstantAddCommGrpSheaf R).obj)
    (hg : ∀ (n : ℕ) (x : ((cechComplexFunctor U).obj (Y.locallyConstantAddCommGrpSheaf R).obj).X n)
      (σ : (openCoverNerve W) _⦋n⦌),
      cechLocallyConstantValues W R n (g.f n x) σ = cechLocallyConstantValues U R n x (m.app _ σ)) :
    g ≫ (cechComplexLocallyConstantIsoNerveCochains R hW).hom =
      (cechComplexLocallyConstantIsoNerveCochains R hU).hom ≫
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
          ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
            (SSet.chainComplexMap m (ModuleCat.of ℤ ℤ)).op) := by
  ext n x
  apply (cochainValuesEquiv ℤ (ModuleCat.of ℤ R) (openCoverNerve W) n).injective
  funext σ
  have h₁ := congrFun (cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f R hW n
    (g.f n x)) σ
  have h₃ := congrFun (cochainValuesEquiv_cechComplexLocallyConstantIsoNerveCochains_hom_f R hU n
    x) (m.app _ σ)
  have h₄ := cochainValuesEquiv_chainComplexMap ℤ (ModuleCat.of ℤ R) (openCoverNerve W) m n
    ((cechComplexLocallyConstantIsoNerveCochains R hU).hom.f n x) σ
  exact h₁.trans ((hg n x σ).trans (h₃.symm.trans h₄.symm))

/-- **The comparison with the nerve cochains is natural in refinements.** For a refinement `φ` of
a family `U` by a family `V` of opens of `X`, both with preconnected tuple intersections, the
identifications of their Čech complexes of `R_X` with the cochains of their nerves carry the
refinement map of Čech complexes to the pullback of cochains along the map of nerves
`σ ↦ φ.f ∘ σ`. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom
    (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U)
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsPreconnected ((∏ᶜ fun j ↦ V (a j) : Opens X) : Set X)) :
    cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ ≫
        (cechComplexLocallyConstantIsoNerveCochains R hV).hom =
      (cechComplexLocallyConstantIsoNerveCochains R hU).hom ≫
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
          ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
            (SSet.chainComplexMap (openCoverNerveMap V U (𝟙 X) φ.f
              fun k _ hx ↦ leOfHom (φ.φ k) hx) (ModuleCat.of ℤ ℤ)).op) :=
  comp_cechComplexLocallyConstantIsoNerveCochains_hom_of_values R hU hV _ _ fun n x σ ↦
    cechLocallyConstantValues_cechComplexMap R φ (hU n) x σ _ (openCoverNerveMap_app_coe ..)

/-- **The comparison with the nerve cochains is natural in pullbacks.** Let `f : X ⟶ Y` be
continuous, `U` a family of opens of `Y` and `φ` a refinement of the inverse-image family `f⁻¹(U)`
by a family `W` of opens of `X`, with `U` and `W` having preconnected tuple intersections. Then the
identifications of the Čech complexes of `R_Y` on `U` and of `R_X` on `W` with the cochains of
their nerves carry the pullback along `f` followed by the refinement along `φ` to the pullback of
cochains along the map of nerves `σ ↦ φ.f ∘ σ` induced by `f`. -/
@[reassoc]
theorem
    cechComplexPullbackAlong_comp_cechComplexMap_comp_cechComplexLocallyConstantIsoNerveCochains_hom
    {Y : _root_.TopCat.{0}} (f : X ⟶ Y) {U : ι → Opens Y} {W : κ → Opens X}
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i))
    (hU : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens Y) : Set Y))
    (hW : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsPreconnected ((∏ᶜ fun j ↦ W (a j) : Opens X) : Set X)) :
    Functor.cechComplexPullbackAlong (Opens.map f) U (X.locallyConstantAddCommGrpSheaf R).obj
        (fun _ _ ↦ inferInstance) (f.locallyConstantAddCommGrpComap R) ≫
        cechComplexMap (X.locallyConstantAddCommGrpSheaf R).obj φ ≫
          (cechComplexLocallyConstantIsoNerveCochains R hW).hom =
      (cechComplexLocallyConstantIsoNerveCochains R hU).hom ≫
        ((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).mapHomologicalComplex _).map
          ((ChainComplex.linearYonedaFunctor ℤ (ModuleCat.of ℤ R)).map
            (SSet.chainComplexMap (openCoverNerveMap W U f φ.f
              fun k _ hx ↦ leOfHom (φ.φ k) hx) (ModuleCat.of ℤ ℤ)).op) := by
  rw [← Category.assoc]
  exact comp_cechComplexLocallyConstantIsoNerveCochains_hom_of_values R hU hW _ _ fun n x σ ↦
    cechLocallyConstantValues_cechComplexMap_cechComplexPullbackAlong R f φ (hU n) x σ _
      (openCoverNerveMap_app_coe ..)

end Comparison

end TauCeti.TopCat
