/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Bidual
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.DSimpPercent
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Changing coefficients at a pointed node

For the quadratic chart `R = A[Y][X] ⧸ (q(X,Y) - q(s,t))`, changing the coefficients along
`f : A →+* B` preserves both coordinates and commutes with evaluation at the section.
The induced map on the section ideal intertwines Knudsen's dual generators, even when
specialization kills a nonzero element.

The algebra equivalence `TauCeti.PointedNodeRing.baseChange` combines polynomial base change
with `AdjoinRoot.algebraTensorAlgEquiv`. The splitting of section evaluation lets us restrict
it to the tensor product of the actual section ideal without assuming flatness of `B` over `A`.
The resulting equivalence is `TauCeti.PointedNodeRing.sectionIdealBaseChange`.

For the dual, `TauCeti.PointedNodeRing.sectionDualBaseChange` identifies scalar extension of
`Hom_R(J,R)` with forms on the new ideal linear over the new chart. We compare both modules
by evaluating on the original ideal. The coefficient pairing
`TauCeti.PointedNodeRing.sectionDualTensorEquiv` separates tensors of forms, and the two
distinguished generators identify the images. The pure-tensor evaluation formula determines
the comparison uniquely and makes it compatible with successive coefficient changes.

## Reference

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2,
  §3, Key Example and Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti

open Polynomial TensorProduct

variable {A B C' : Type*} [CommRing A] [CommRing B] [CommRing C'] (γ δ s t : A)

/-- Coefficient change in both polynomial variables preserves the pointed equation. -/
@[simp]
theorem map_pointedNodePolynomial (f : A →+* B) :
    (pointedNodePolynomial γ δ s t).map (Polynomial.mapRingHom f) =
      pointedNodePolynomial (f γ) (f δ) (f s) (f t) := by
  simp [pointedNodePolynomial_def]

namespace PointedNodeRing

local notation "R" => PointedNodeRing γ δ s t
local notation "J" => sectionIdeal γ δ s t

section Map

variable (f : A →+* B)

local notation "R'" => PointedNodeRing (f γ) (f δ) (f s) (f t)
local notation "J'" => sectionIdeal (f γ) (f δ) (f s) (f t)

/-- The coefficient homomorphism on the pointed chart, preserving the chosen root. -/
def mapRingHom : R →+* R' :=
  AdjoinRoot.map (Polynomial.mapRingHom f) _ _ (map_pointedNodePolynomial γ δ s t f).symm.dvd

@[simp]
theorem mapRingHom_mk (p : A[X][X]) :
    mapRingHom γ δ s t f (AdjoinRoot.mk _ p) =
      AdjoinRoot.mk _ (p.map (Polynomial.mapRingHom f)) :=
  AdjoinRoot.map_mk _ p

@[simp]
theorem mapRingHom_coordX :
    mapRingHom γ δ s t f (coordX γ δ s t) = coordX (f γ) (f δ) (f s) (f t) := by
  rw [← mk_X, mapRingHom_mk, map_X, mk_X]

@[simp]
theorem mapRingHom_coordY :
    mapRingHom γ δ s t f (coordY γ δ s t) = coordY (f γ) (f δ) (f s) (f t) := by
  rw [← mk_C_X, mapRingHom_mk]
  simp

@[simp]
theorem mapRingHom_algebraMap (x : A) :
    mapRingHom γ δ s t f (algebraMap A R x) = algebraMap B R' (f x) := by
  rw [← mk_C_C, mapRingHom_mk]
  simp

@[simp]
theorem mapRingHom_id : mapRingHom γ δ s t (RingHom.id A) = RingHom.id R := by
  apply RingHom.ext
  intro x
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [mapRingHom_mk, Polynomial.mapRingHom_id, Polynomial.map_id]
  rfl

/-- The coefficient homomorphisms compose in the order of the base maps. -/
theorem mapRingHom_comp (g : B →+* C') :
    (mapRingHom (f γ) (f δ) (f s) (f t) g).comp (mapRingHom γ δ s t f) =
      mapRingHom γ δ s t (g.comp f) := by
  simp only [mapRingHom, AdjoinRoot.map_comp_map, Polynomial.mapRingHom_comp,
    RingHom.comp_apply]

/-- The four entries of the section matrix specialize with their signs and order intact. -/
@[simp]
theorem mapRingHom_sectionMatrix :
    (sectionMatrix γ δ s t).map (mapRingHom γ δ s t f) =
      sectionMatrix (f γ) (f δ) (f s) (f t) := by
  simp only [sectionMatrix_def, BinaryQuadraticForm.map_sectionMatrix,
    BinaryQuadraticForm.map_nodeForm, mapRingHom_algebraMap, mapRingHom_coordX, mapRingHom_coordY]

/-- Evaluation at the mapped section commutes with coefficient change. -/
@[simp]
theorem sectionEval_mapRingHom (x : R) :
    sectionEval (f γ) (f δ) (f s) (f t) (mapRingHom γ δ s t f x) =
      f (sectionEval γ δ s t x) := by
  have h : (sectionEval (f γ) (f δ) (f s) (f t)).toRingHom.comp (mapRingHom γ δ s t f) =
      f.comp (sectionEval γ δ s t).toRingHom := by
    refine AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext (fun a ↦ ?_) ?_) ?_ <;> simp
  exact RingHom.congr_fun h x

/-- Extension of the section ideal along the chart map gives the new section ideal. -/
@[simp]
theorem map_sectionIdeal : Ideal.map (mapRingHom γ δ s t f) J = J' := by
  simp [sectionIdeal_def, Ideal.map_span]

/-- The restriction to the section ideal, semilinear over the map of chart rings. -/
def mapSectionIdeal : J →ₛₗ[mapRingHom γ δ s t f] J' :=
  (mapRingHom γ δ s t f).toSemilinearMap.restrict fun j hj ↦ by
    rw [← map_sectionIdeal γ δ s t f]
    exact Ideal.mem_map_of_mem _ hj

@[simp]
theorem coe_mapSectionIdeal (j : J) :
    (mapSectionIdeal γ δ s t f j : R') = mapRingHom γ δ s t f j :=
  (rfl)

@[simp]
theorem mapSectionIdeal_coordX_sub :
    mapSectionIdeal γ δ s t f ⟨_, coordX_sub_mem_sectionIdeal γ δ s t⟩ =
      ⟨_, coordX_sub_mem_sectionIdeal (f γ) (f δ) (f s) (f t)⟩ := by
  ext
  simp

@[simp]
theorem mapSectionIdeal_coordY_sub :
    mapSectionIdeal γ δ s t f ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩ =
      ⟨_, coordY_sub_mem_sectionIdeal (f γ) (f δ) (f s) (f t)⟩ := by
  ext
  simp

@[simp]
theorem mapSectionIdeal_id (j : J) :
    dsimp% only [RingHom.id_apply] mapSectionIdeal γ δ s t (RingHom.id A) j = j := by
  apply Subtype.ext
  rw [coe_mapSectionIdeal, mapRingHom_id]
  rfl

theorem mapSectionIdeal_comp (g : B →+* C') (j : J) :
    mapSectionIdeal (f γ) (f δ) (f s) (f t) g (mapSectionIdeal γ δ s t f j) =
      mapSectionIdeal γ δ s t (g.comp f) j := by
  apply Subtype.ext
  rw [coe_mapSectionIdeal, coe_mapSectionIdeal]
  exact RingHom.congr_fun (mapRingHom_comp γ δ s t f g) _

/-- Knudsen's generator commutes with specialization on every element of the section ideal. -/
@[simp]
theorem mapRingHom_sectionDualGenerator (j : J) :
    mapRingHom γ δ s t f (sectionDualGenerator γ δ s t j) =
      sectionDualGenerator (f γ) (f δ) (f s) (f t) (mapSectionIdeal γ δ s t f j) := by
  apply (isRegular_coordY_sub (f γ) (f δ) (f s) (f t)).left
  dsimp only
  rw [coordY_sub_mul_sectionDualGenerator, coe_mapSectionIdeal]
  simpa only [map_mul, map_add, map_sub, mapRingHom_coordX, mapRingHom_coordY,
    mapRingHom_algebraMap] using
    congrArg (mapRingHom γ δ s t f) (coordY_sub_mul_sectionDualGenerator γ δ s t j)

end Map

section BaseChange

variable (B) [Algebra A B]

local notation "ι" => algebraMap A B
local notation "R'" => PointedNodeRing (ι γ) (ι δ) (ι s) (ι t)
local notation "J'" => sectionIdeal (ι γ) (ι δ) (ι s) (ι t)

attribute [local instance] Polynomial.algebra

/-- Scalar extension of the pointed chart is the chart with all four parameters mapped to
the new base. For a given ring homomorphism `f`, use the algebra structure `f.toAlgebra`. -/
def baseChange : B ⊗[A] R ≃ₐ[B] R' :=
  (Algebra.IsPushout.cancelBaseChangeAlg A B A[X] B[X] R).symm.trans
    (((AdjoinRoot.algebraTensorAlgEquiv B[X] (pointedNodePolynomial γ δ s t)).trans
      (AdjoinRoot.algEquivOfEq B[X] _ _ (map_pointedNodePolynomial γ δ s t ι))).restrictScalars B)

@[simp]
theorem baseChange_tmul (b : B) (x : R) :
    baseChange B γ δ s t (b ⊗ₜ[A] x) = algebraMap B R' b * mapRingHom γ δ s t ι x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [baseChange, AlgEquiv.trans_apply, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul,
    AlgEquiv.restrictScalars_apply, AdjoinRoot.coe_algEquivOfEq]
  rw [AdjoinRoot.algebraTensorAlgEquiv_tmul_mk, AdjoinRoot.algHomOfDvd_mk]
  simp

/-- The pure-tensor formula determines the algebra equivalence. -/
theorem eq_baseChange_iff (e : B ⊗[A] R ≃ₐ[B] R') :
    e = baseChange B γ δ s t ↔
      ∀ (b : B) (x : R), e (b ⊗ₜ[A] x) = algebraMap B R' b * mapRingHom γ δ s t ι x := by
  refine ⟨fun h ↦ h.symm ▸ baseChange_tmul B γ δ s t, fun h ↦ ?_⟩
  apply AlgEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  exact AlgebraTensorModule.ext fun b x ↦ (h b x).trans (baseChange_tmul B γ δ s t b x).symm

@[simp]
theorem baseChange_symm_mapRingHom (x : R) :
    (baseChange B γ δ s t).symm (mapRingHom γ δ s t ι x) = 1 ⊗ₜ[A] x := by
  rw [AlgEquiv.symm_apply_eq]
  simp

/-- Iterated scalar extension agrees on pure tensors with extension along the composite. -/
theorem baseChange_baseChange_tmul [Algebra B C'] (c : C') (b : B) (x : R) :
    letI := ((algebraMap B C').comp ι).toAlgebra
    baseChange C' (ι γ) (ι δ) (ι s) (ι t) (c ⊗ₜ[B] baseChange B γ δ s t (b ⊗ₜ[A] x)) =
      baseChange C' γ δ s t ((c * algebraMap B C' b) ⊗ₜ[A] x) := by
  let := ((algebraMap B C').comp ι).toAlgebra
  simp only [baseChange_tmul, map_mul, mapRingHom_algebraMap, mul_assoc]
  exact congrArg (fun y ↦ _ * (_ * y)) (RingHom.congr_fun
    (mapRingHom_comp γ δ s t ι (algebraMap B C')) x)

local notation "incl" => LinearMap.baseChange B (LinearMap.restrictScalars A (Submodule.subtype J))
local notation "E" => baseChange B γ δ s t

/-- Inside the changed chart the image of the tensor of the inclusion is exactly the new
section ideal. Surjectivity follows by subtracting the value at the section from each term
of a tensor representative. -/
theorem range_baseChange_subtype_sectionIdeal :
    LinearMap.range ((E).toLinearMap.comp incl) = (J').restrictScalars B := by
  let ev := sectionEval (ι γ) (ι δ) (ι s) (ι t)
  let L := (E).toLinearMap.comp incl
  have hL (b : B) (j : J) :
      L (b ⊗ₜ[A] j) = algebraMap B R' b * mapRingHom γ δ s t ι j := by
    simp [L]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    suffices L z ∈ J' from this
    induction z with
    | tmul b j =>
      rw [hL]
      exact Ideal.mul_mem_left _ _ (mapSectionIdeal γ δ s t ι j).property
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · have h (z : B ⊗[A] R) : E z - algebraMap B R' (ev (E z)) ∈ LinearMap.range L := by
      induction z with
      | add x y hx hy =>
        rw [map_add, map_add, map_add, add_sub_add_comm]
        exact add_mem hx hy
      | tmul b x =>
        have hx := (sectionEval γ δ s t).sub_algebraMap_apply_mem_ker x
        rw [ker_sectionEval] at hx
        refine ⟨b ⊗ₜ[A] (⟨_, hx⟩ : J), ?_⟩
        rw [hL, baseChange_tmul]
        simp [ev, mul_sub]
    intro y hy
    have hy' : ev y = 0 := (mem_sectionIdeal_iff ..).mp hy
    obtain ⟨z, rfl⟩ := (E).surjective y
    simpa only [hy', map_zero, sub_zero] using h z

/-- The section ideal commutes with arbitrary change of coefficients. -/
def sectionIdealBaseChange : B ⊗[A] J ≃ₗ[B] J' :=
  (LinearEquiv.ofInjective ((E).toLinearMap.comp incl) <| (E).injective.comp <| by
    rw [LinearMap.baseChange_eq_lTensor]
    exact lTensor_subtype_sectionIdeal_injective γ δ s t B).trans
      (LinearEquiv.ofEq _ _ (range_baseChange_subtype_sectionIdeal B γ δ s t))

/-- The ideal comparison lies over the algebra comparison. -/
@[simp]
theorem coe_sectionIdealBaseChange (z : B ⊗[A] J) :
    (sectionIdealBaseChange B γ δ s t z : R') = E (incl z) :=
  (rfl)

@[simp]
theorem sectionIdealBaseChange_tmul (b : B) (j : J) :
    sectionIdealBaseChange B γ δ s t (b ⊗ₜ[A] j) = b • mapSectionIdeal γ δ s t ι j := by
  apply Subtype.ext
  simp [Algebra.smul_def]

@[simp]
theorem sectionIdealBaseChange_symm_mapSectionIdeal (j : J) :
    (sectionIdealBaseChange B γ δ s t).symm (mapSectionIdeal γ δ s t ι j) = 1 ⊗ₜ[A] j := by
  rw [LinearEquiv.symm_apply_eq]
  simp

/-- The ideal comparison commutes with successive changes of base. -/
theorem sectionIdealBaseChange_sectionIdealBaseChange_tmul [Algebra B C']
    (c : C') (b : B) (j : J) :
    letI := ((algebraMap B C').comp ι).toAlgebra
    sectionIdealBaseChange C' (ι γ) (ι δ) (ι s) (ι t)
        (c ⊗ₜ[B] sectionIdealBaseChange B γ δ s t (b ⊗ₜ[A] j)) =
      sectionIdealBaseChange C' γ δ s t ((c * algebraMap B C' b) ⊗ₜ[A] j) := by
  let := ((algebraMap B C').comp ι).toAlgebra
  apply Subtype.ext
  simpa only [coe_sectionIdealBaseChange, LinearMap.baseChange_tmul,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply] using
    baseChange_baseChange_tmul B γ δ s t c b (j : R)

local notation "D" => Module.Dual R J
local notation "D'" => Module.Dual R' J'
local notation "φ" => mapRingHom γ δ s t ι
local notation "ψ" => mapSectionIdeal γ δ s t ι

-- Compare both modules of forms inside the same module of functions on the old ideal.
private def tensorValues : B ⊗[A] D →ₗ[B] (J → R') :=
  LinearMap.pi fun j ↦
    (E).toLinearMap.comp (((Module.Dual.eval R J j).restrictScalars A).baseChange B)

private theorem tensorValues_tmul (b : B) (h : D) (j : J) :
    tensorValues B γ δ s t (b ⊗ₜ[A] h) j = algebraMap B R' b * φ (h j) := by
  simp [tensorValues]

private def restrictedValues : D' →ₗ[B] (J → R') :=
  LinearMap.pi fun j ↦ (Module.Dual.eval R' J' (ψ j)).restrictScalars B

private theorem restrictedValues_apply (k : D') (j : J) :
    restrictedValues B γ δ s t k j = k (ψ j) :=
  (rfl)

private theorem restrictedValues_injective :
    Function.Injective (restrictedValues B γ δ s t) := by
  intro h k he
  apply sectionDual_ext
  simpa only [restrictedValues_apply, mapSectionIdeal_coordY_sub] using
    congrFun he ⟨_, coordY_sub_mem_sectionIdeal γ δ s t⟩

private theorem tensorValues_injective : Function.Injective (tensorValues B γ δ s t) := by
  have h (z : B ⊗[A] D) (j : J) :
      E (TensorProduct.comm A R B
        (sectionDualTensorEquiv γ δ s t B (TensorProduct.comm A B D z) j)) =
          tensorValues B γ δ s t z j := by
    induction z with
    | tmul b k => simp [tensorValues_tmul]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy]
  intro x y hxy
  apply (TensorProduct.comm A B D).injective
  apply (sectionDualTensorEquiv γ δ s t B).injective
  ext j
  apply (TensorProduct.comm A R B).injective
  apply (E).injective
  rw [h, h, hxy]

-- A linear combination of the two distinguished forms can be specialized term by term.
private theorem tensorValues_mem_range (z : B ⊗[A] D) :
    tensorValues B γ δ s t z ∈ LinearMap.range (restrictedValues B γ δ s t) := by
  induction z with
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul b h =>
    obtain ⟨v, rfl⟩ := sectionDualPresentation_surjective γ δ s t h
    refine ⟨b • sectionDualPresentation (ι γ) (ι δ) (ι s) (ι t) (φ ∘ v), ?_⟩
    funext j
    rw [restrictedValues_apply, tensorValues_tmul]
    simp [sectionDualPresentation_apply, Algebra.smul_def]

-- Every scalar in the new chart is a sum of products of base scalars and old chart elements.
private theorem smul_mem_range_tensorValues (h : D) (k : D')
    (hk : ∀ j : J, k (ψ j) = φ (h j)) (r : R') :
    restrictedValues B γ δ s t (r • k) ∈ LinearMap.range (tensorValues B γ δ s t) := by
  obtain ⟨z, rfl⟩ := (E).surjective r
  induction z with
  | add x y hx hy => rw [map_add, add_smul, map_add]; exact add_mem hx hy
  | tmul b x =>
    refine ⟨b ⊗ₜ[A] (x • h), ?_⟩
    funext j
    rw [tensorValues_tmul, restrictedValues_apply, baseChange_tmul]
    simp only [LinearMap.smul_apply, smul_eq_mul, hk, map_mul, mul_assoc]

private theorem range_tensorValues :
    LinearMap.range (tensorValues B γ δ s t) = LinearMap.range (restrictedValues B γ δ s t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact tensorValues_mem_range B γ δ s t z
  · rintro _ ⟨k, rfl⟩
    obtain ⟨v, rfl⟩ := sectionDualPresentation_surjective (ι γ) (ι δ) (ι s) (ι t) k
    rw [sectionDualPresentation_def, map_sub]
    exact sub_mem (smul_mem_range_tensorValues B γ δ s t (J).subtype _ (by simp) _)
      (smul_mem_range_tensorValues B γ δ s t (sectionDualGenerator γ δ s t) _ (by simp) _)

/-- The dual of the section ideal commutes with arbitrary coefficient change. The target
consists of forms linear over the new chart ring. -/
def sectionDualBaseChange : B ⊗[A] D ≃ₗ[B] D' :=
  (LinearEquiv.ofInjective _ (tensorValues_injective B γ δ s t)).trans
    ((LinearEquiv.ofEq _ _ (range_tensorValues B γ δ s t)).trans
      (LinearEquiv.ofInjective _ (restrictedValues_injective B γ δ s t)).symm)

/-- Evaluation on an old ideal element is obtained by extending its evaluation functional. -/
theorem sectionDualBaseChange_apply_mapSectionIdeal (z : B ⊗[A] D) (j : J) :
    sectionDualBaseChange B γ δ s t z (ψ j) =
      E (((Module.Dual.eval R J j).restrictScalars A).baseChange B z) := by
  rw [← restrictedValues_apply]
  simp only [sectionDualBaseChange, LinearEquiv.trans_apply, LinearEquiv.ofInjective_symm_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  simp only [tensorValues, LinearMap.pi_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]

/-- Evaluation of a pure tensor of forms on the image of an ideal element. -/
@[simp]
theorem sectionDualBaseChange_tmul_apply (b : B) (h : D) (j : J) :
    sectionDualBaseChange B γ δ s t (b ⊗ₜ[A] h) (ψ j) =
      algebraMap B R' b * φ (h j) := by
  simp [sectionDualBaseChange_apply_mapSectionIdeal]

/-- The evaluation formula uniquely specifies the dual comparison, even for nonflat maps. -/
theorem eq_sectionDualBaseChange_iff (e : B ⊗[A] D ≃ₗ[B] D') :
    e = sectionDualBaseChange B γ δ s t ↔
      ∀ (b : B) (h : D) (j : J), e (b ⊗ₜ[A] h) (ψ j) = algebraMap B R' b * φ (h j) := by
  constructor
  · rintro rfl
    exact sectionDualBaseChange_tmul_apply B γ δ s t
  intro he
  apply LinearEquiv.toLinearMap_injective
  refine AlgebraTensorModule.ext fun b h ↦ restrictedValues_injective B γ δ s t ?_
  funext j
  simp only [restrictedValues_apply, LinearEquiv.coe_toLinearMap, he,
    sectionDualBaseChange_tmul_apply]

/-- The scalar action of the old chart on forms goes over to the mapped scalar action. -/
theorem sectionDualBaseChange_tmul_smul (b : B) (r : R) (h : D) :
    sectionDualBaseChange B γ δ s t (b ⊗ₜ[A] (r • h)) =
      φ r • sectionDualBaseChange B γ δ s t (b ⊗ₜ[A] h) := by
  apply restrictedValues_injective B γ δ s t
  funext j
  simp only [restrictedValues_apply, LinearMap.smul_apply, sectionDualBaseChange_tmul_apply,
    smul_eq_mul, map_mul, mul_left_comm]

/-- The first distinguished form is the inclusion, before and after base change. -/
@[simp]
theorem sectionDualBaseChange_tmul_subtype (b : B) :
    sectionDualBaseChange B γ δ s t (b ⊗ₜ[A] (J).subtype) = b • (J').subtype := by
  apply restrictedValues_injective B γ δ s t
  funext j
  simp [restrictedValues_apply, Algebra.smul_def]

/-- The second distinguished form is Knudsen's generator, with the same sign. -/
@[simp]
theorem sectionDualBaseChange_tmul_sectionDualGenerator (b : B) :
    sectionDualBaseChange B γ δ s t (b ⊗ₜ[A] sectionDualGenerator γ δ s t) =
      b • sectionDualGenerator (ι γ) (ι δ) (ι s) (ι t) := by
  apply restrictedValues_injective B γ δ s t
  funext j
  simp [restrictedValues_apply, Algebra.smul_def]

/-- Base change of dual sections commutes with composition of coefficient maps. -/
theorem sectionDualBaseChange_sectionDualBaseChange_tmul [Algebra B C']
    (c : C') (b : B) (h : D) :
    letI := ((algebraMap B C').comp ι).toAlgebra
    sectionDualBaseChange C' (ι γ) (ι δ) (ι s) (ι t)
        (c ⊗ₜ[B] sectionDualBaseChange B γ δ s t (b ⊗ₜ[A] h)) =
      sectionDualBaseChange C' γ δ s t ((c * algebraMap B C' b) ⊗ₜ[A] h) := by
  let := ((algebraMap B C').comp ι).toAlgebra
  apply restrictedValues_injective C' γ δ s t
  funext j
  have hj : mapSectionIdeal γ δ s t (algebraMap A C') j =
      mapSectionIdeal (ι γ) (ι δ) (ι s) (ι t) (algebraMap B C') (ψ j) :=
    (mapSectionIdeal_comp γ δ s t ι (algebraMap B C') j).symm
  simp only [restrictedValues_apply, sectionDualBaseChange_tmul_apply]
  rw [hj, sectionDualBaseChange_tmul_apply, sectionDualBaseChange_tmul_apply]
  simpa only [baseChange_tmul] using baseChange_baseChange_tmul B γ δ s t c b (h j)

end BaseChange

/-- Over the unchanged base the chart comparison is the tensor unit map. -/
@[simp]
theorem baseChange_self :
    baseChange A γ δ s t = Algebra.TensorProduct.lid A R := by
  symm
  apply (eq_baseChange_iff A γ δ s t _).mpr
  intro a x
  rw [Algebra.TensorProduct.lid_tmul, Algebra.smul_def]
  exact congrArg (algebraMap A R a * ·) (RingHom.congr_fun (mapRingHom_id γ δ s t) x).symm

/-- Over the unchanged base the ideal comparison is the tensor unit map. -/
@[simp]
theorem sectionIdealBaseChange_self :
    sectionIdealBaseChange A γ δ s t = TensorProduct.lid A J := by
  apply LinearEquiv.toLinearMap_injective
  refine AlgebraTensorModule.ext fun a j ↦ ?_
  have hj : mapSectionIdeal γ δ s t (algebraMap A A) j = j := mapSectionIdeal_id γ δ s t j
  simp only [LinearEquiv.coe_toLinearMap, sectionIdealBaseChange_tmul, hj, TensorProduct.lid_tmul]

/-- Over the unchanged base the dual comparison is the tensor unit map. -/
@[simp]
theorem sectionDualBaseChange_self :
    sectionDualBaseChange A γ δ s t = TensorProduct.lid A (Module.Dual R J) := by
  symm
  apply (eq_sectionDualBaseChange_iff A γ δ s t _).mpr
  intro a h j
  have hj : mapSectionIdeal γ δ s t (algebraMap A A) j = j := mapSectionIdeal_id γ δ s t j
  rw [TensorProduct.lid_tmul, hj, LinearMap.smul_apply, ← baseChange_tmul]
  exact (congrArg (fun e : A ⊗[A] R ≃ₐ[A] R ↦ e (a ⊗ₜ[A] h j))
    (baseChange_self γ δ s t)).symm

end PointedNodeRing

end TauCeti
