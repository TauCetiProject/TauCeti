/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.BaseChange.Basic
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.DegreeFiltration
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale.Basic
public import TauCeti.RepresentationTheory.KLR.Parameters.Rees
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Ideal
import TauCeti.Algebra.GradedFunLike
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.Projective.Regular
import TauCeti.RepresentationTheory.KLR.DegreeFiltration.Grading
import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Projective

/-!
# The Rees algebra and associated graded of a cyclotomic quiver Hecke algebra

For filtered parameters, the cyclotomic algebra for the Rees parameters is the Rees algebra
of the cyclotomic degree filtration. A coloured generator of degree `d` maps to the original
generator multiplied by `T^d`. Inverting the parameter gives the constant Laurent family by
cyclotomic scalar extension and Rouquier's rescaling. One-strand projectivity makes
the parameter regular before localization.

Still for filtered parameters, specializing the deformation parameter to zero identifies
the algebra for the homogeneous parameters with the associated graded. The identification is
the principal-symbol map, so it preserves the usual grading for homogeneous parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §3 and §4.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
-/

public section

noncomputable section

open LaurentPolynomial
open scoped LaurentPolynomial Polynomial TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open Parameters QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ} {Λ : I → ℕ}

/-- For filtered parameters, the cyclotomic algebra for the Rees parameters becomes, over the
Laurent ring, the constant family for the original parameters, with generators rescaled by
their degrees. -/
def reesLaurentEquiv (hP : P.IsFiltered) :
    k[T;T⁻¹] ⊗[k[X]] CyclotomicQuiverHeckeAlgebra P.rees n Λ ≃ₐ[k[T;T⁻¹]]
      k[T;T⁻¹] ⊗[k] CyclotomicQuiverHeckeAlgebra P n Λ :=
  (baseChangeAlgEquiv rfl).trans <|
    (rescaleAlgEquiv hP.rescale_map_eq_rees_map).trans (baseChangeAlgEquiv rfl).symm

/-- On a coloured generator, the Laurent comparison gives the Laurent monomial in its
assigned degree, tensored with the generator in the original cyclotomic quotient. -/
@[simp]
theorem reesLaurentEquiv_tmul_coloredGenerator (hP : P.IsFiltered) (f : k[T;T⁻¹])
    (s : Generator I n × (Fin n → I)) :
    reesLaurentEquiv (Λ := Λ) hP (f ⊗ₜ[k[X]] mkAlgHom (coloredGenerator P.rees s)) =
      (f * T (generatorDegree A n s)) ⊗ₜ[k] mkAlgHom (coloredGenerator P s) := by
  apply (baseChangeAlgEquiv (n := n) (Λ := Λ) (P := P) (k' := k[T;T⁻¹]) rfl).injective
  rw [reesLaurentEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  rw [baseChangeAlgEquiv_tmul, baseChangeAlgEquiv_tmul, ← AlgEquiv.toLinearEquiv_apply,
    _root_.map_smul, AlgEquiv.toLinearEquiv_apply]
  simp only [map_mkAlgHom, map_coloredGenerator, rescaleAlgEquiv_mkAlgHom,
    rescaleAlgHom_degreeScale_coloredGenerator, _root_.map_smul, mul_smul]

/-- The inverse Laurent comparison rescales a coloured generator by the negative of its
assigned degree. -/
@[simp]
theorem reesLaurentEquiv_symm_tmul_coloredGenerator (hP : P.IsFiltered) (f : k[T;T⁻¹])
    (s : Generator I n × (Fin n → I)) :
    (reesLaurentEquiv (Λ := Λ) hP).symm (f ⊗ₜ[k] mkAlgHom (coloredGenerator P s)) =
      (f * T (-generatorDegree A n s)) ⊗ₜ[k[X]] mkAlgHom (coloredGenerator P.rees s) := by
  rw [AlgEquiv.symm_apply_eq, reesLaurentEquiv_tmul_coloredGenerator, mul_assoc, ← T_add,
    neg_add_cancel, T_zero, mul_one]

/-- For filtered parameters, the deformation map from the cyclotomic algebra for the Rees
parameters into Laurent polynomials over the original cyclotomic quotient. -/
def reesLaurentHom (hP : P.IsFiltered) :
    CyclotomicQuiverHeckeAlgebra P.rees n Λ →+* (CyclotomicQuiverHeckeAlgebra P n Λ)[T;T⁻¹] :=
  (AddMonoidAlgebra.tensorAlgEquiv k _ ℤ).toRingHom.comp <|
    (reesLaurentEquiv hP).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

/-- The deformation map is the localized comparison on the right factor, expressed
as a Laurent polynomial. -/
theorem reesLaurentHom_apply (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    reesLaurentHom hP x =
      AddMonoidAlgebra.tensorAlgEquiv k _ ℤ
        (reesLaurentEquiv hP (Algebra.TensorProduct.includeRight x)) := (rfl)

/-- The localized comparison on a polynomial scalar is the scalar's Laurent image in
the left tensor factor. -/
private theorem reesLaurentEquiv_includeRight_algebraMap (hP : P.IsFiltered) (p : k[X]) :
    reesLaurentEquiv (n := n) (Λ := Λ) hP
        (Algebra.TensorProduct.includeRight (algebraMap k[X] _ p)) =
      Polynomial.toLaurent p ⊗ₜ[k] 1 := by
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k[X] k[T;T⁻¹]
      (k[T;T⁻¹] ⊗[k[X]] CyclotomicQuiverHeckeAlgebra P.rees n Λ),
    AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    algebraMap_eq_toLaurent]

/-- The deformation map takes a coloured generator to the monomial of its assigned degree. -/
@[simp]
theorem reesLaurentHom_mkAlgHom_coloredGenerator (hP : P.IsFiltered)
    (s : Generator I n × (Fin n → I)) :
    reesLaurentHom (Λ := Λ) hP (mkAlgHom (coloredGenerator P.rees s)) =
      AddMonoidAlgebra.single (generatorDegree A n s) (mkAlgHom (coloredGenerator P s)) := by
  simp only [reesLaurentHom_apply, Algebra.TensorProduct.includeRight_apply,
    reesLaurentEquiv_tmul_coloredGenerator, one_mul, T, AddMonoidAlgebra.tensorAlgEquiv_tmul,
    AddMonoidAlgebra.mapAlgHom_single, map_one, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Coefficients in the deformation map to their Laurent images as scalar polynomials. -/
@[simp]
theorem reesLaurentHom_algebraMap (hP : P.IsFiltered) (p : k[X]) :
    reesLaurentHom (n := n) (Λ := Λ) hP (algebraMap k[X] _ p) =
      (Polynomial.toLaurent (p.map (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ)))) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp_all only [map_add, Polynomial.map_add]
  | monomial d a =>
    rw [reesLaurentHom_apply, reesLaurentEquiv_includeRight_algebraMap,
      AddMonoidAlgebra.tensorAlgEquiv_tmul, one_smul, Polynomial.map_monomial,
      Polynomial.toLaurent_C_mul_T, Polynomial.toLaurent_C_mul_T]
    simp only [← single_eq_C_mul_T, AddMonoidAlgebra.mapAlgHom_single, Algebra.ofId_apply]

private theorem reesLaurentHom_algebraMap_monomial (hP : P.IsFiltered) (d : ℕ) (a : k) :
    reesLaurentHom (n := n) (Λ := Λ) hP (algebraMap k[X] _ (Polynomial.monomial d a)) =
      AddMonoidAlgebra.single (d : ℤ) (algebraMap k _ a) := by
  rw [reesLaurentHom_algebraMap, Polynomial.map_monomial, Polynomial.toLaurent_C_mul_T,
    single_eq_C_mul_T]

open TauCeti.laurentCoeffSubalgebra

private theorem reesLaurentHom_algebraMap_mem (hP : P.IsFiltered) (p : k[X]) :
    reesLaurentHom hP (algebraMap k[X] _ p) ∈
      laurentCoeffSubalgebra (degreeFiltration P n Λ) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simpa only [map_add] using add_mem hf hg
  | monomial d a =>
    rw [reesLaurentHom_algebraMap_monomial, single_mem_laurentCoeffSubalgebra_iff,
      Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (degreeFiltration_mono P n Λ (by positivity)
      (SetLike.one_mem_graded _))

/-- For filtered parameters, the deformation map lands in the Rees algebra of the cyclotomic
degree filtration. -/
theorem reesLaurentHom_mem (hP : P.IsFiltered) (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    reesLaurentHom hP x ∈ laurentCoeffSubalgebra (degreeFiltration P n Λ) := by
  obtain ⟨y, rfl⟩ := mkAlgHom_surjective x
  have hy : y ∈ Algebra.adjoin k[X] (Set.range (coloredGenerator P.rees (n := n))) := by
    rw [adjoin_range_coloredGenerator]
    trivial
  induction hy using Algebra.adjoin_induction with
  | mem _ hz =>
    obtain ⟨s, rfl⟩ := hz
    rw [reesLaurentHom_mkAlgHom_coloredGenerator, single_mem_laurentCoeffSubalgebra_iff]
    exact mkAlgHom_mem_degreeFiltration P n Λ (coloredGenerator_mem_degreeFiltration P n s)
  | algebraMap p =>
    rw [AlgHom.commutes]
    exact reesLaurentHom_algebraMap_mem hP p
  | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | mul _ _ _ _ hx hy => simpa only [map_mul] using mul_mem hx hy

variable (n Λ)

/-- For filtered parameters, the comparison of the polynomial deformation with the Rees algebra
of the cyclotomic degree filtration. -/
def toReesAlgebra (hP : P.IsFiltered) :
    CyclotomicQuiverHeckeAlgebra P.rees n Λ →+*
      laurentCoeffSubalgebra (degreeFiltration P n Λ) :=
  (reesLaurentHom hP).codRestrict _ (reesLaurentHom_mem hP)

variable {n Λ}

/-- The comparison is the degree rescaling into Laurent polynomials. -/
@[simp]
theorem coe_toReesAlgebra_apply (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    (toReesAlgebra n Λ hP x : (CyclotomicQuiverHeckeAlgebra P n Λ)[T;T⁻¹]) =
      reesLaurentHom hP x := (rfl)

/-- The comparison sends a coloured generator to its Rees monomial. -/
@[simp]
theorem toReesAlgebra_mkAlgHom_coloredGenerator (hP : P.IsFiltered)
    (s : Generator I n × (Fin n → I)) :
    toReesAlgebra n Λ hP (mkAlgHom (coloredGenerator P.rees s)) =
      single (degreeFiltration P n Λ) (generatorDegree A n s)
        ⟨mkAlgHom (coloredGenerator P s),
          mkAlgHom_mem_degreeFiltration P n Λ
            (coloredGenerator_mem_degreeFiltration P n s)⟩ := by
  apply Subtype.ext
  rw [coe_toReesAlgebra_apply, reesLaurentHom_mkAlgHom_coloredGenerator, coe_single]

private def reesImageFiltration (hP : P.IsFiltered) (d : ℤ) :
    Submodule k (CyclotomicQuiverHeckeAlgebra P n Λ) where
  carrier := {b | AddMonoidAlgebra.single d b ∈ (reesLaurentHom hP).range}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq, AddMonoidAlgebra.single_zero] using
      (zero_mem (reesLaurentHom (n := n) (Λ := Λ) hP).range)
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [AddMonoidAlgebra.single_add]
    exact add_mem ha hb
  smul_mem' := by
    intro c b hb
    simp only [Set.mem_ofPred_eq] at hb ⊢
    have hc : AddMonoidAlgebra.single 0 (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ) c)
        ∈ (reesLaurentHom hP).range := ⟨_, reesLaurentHom_algebraMap_monomial hP 0 c⟩
    simpa only [AddMonoidAlgebra.single_mul_single, zero_add, ← Algebra.smul_def] using
      mul_mem hc hb

private theorem mem_reesImageFiltration (hP : P.IsFiltered) {d : ℤ}
    {b : CyclotomicQuiverHeckeAlgebra P n Λ} :
    b ∈ reesImageFiltration hP d ↔ AddMonoidAlgebra.single d b ∈ (reesLaurentHom hP).range :=
  (Iff.rfl)

private theorem reesImageFiltration_gradedMonoid (hP : P.IsFiltered) :
    SetLike.GradedMonoid (reesImageFiltration (n := n) (Λ := Λ) hP) where
  one_mem := by
    rw [mem_reesImageFiltration, ← AddMonoidAlgebra.one_def]
    exact one_mem _
  mul_mem d f a b ha hb := by
    rw [mem_reesImageFiltration, ← AddMonoidAlgebra.single_mul_single]
    exact mul_mem ((mem_reesImageFiltration hP).mp ha) ((mem_reesImageFiltration hP).mp hb)

private theorem mkAlgHom_coloredGenerator_mem_reesImageFiltration (hP : P.IsFiltered)
    (s : Generator I n × (Fin n → I)) :
    mkAlgHom (coloredGenerator P s) ∈ reesImageFiltration (Λ := Λ) hP
      (generatorDegree A n s) :=
  (mem_reesImageFiltration hP).mpr ⟨_, reesLaurentHom_mkAlgHom_coloredGenerator hP s⟩

private theorem degreeFiltration_le_reesImageFiltration (hP : P.IsFiltered) (d : ℤ) :
    degreeFiltration P n Λ d ≤ reesImageFiltration hP d := by
  let := reesImageFiltration_gradedMonoid (n := n) (Λ := Λ) hP
  have h1 : (1 : CyclotomicQuiverHeckeAlgebra P n Λ) ∈ reesImageFiltration hP 1 := by
    rw [mem_reesImageFiltration]
    exact ⟨_, by rw [reesLaurentHom_algebraMap_monomial hP 1 1, map_one, Nat.cast_one]⟩
  rw [degreeFiltration_def]
  refine (QuiverHeckeAlgebra.map_degreeFiltration_le_iff _
    (SetLike.GradedMonoid.monotone_of_one_mem_one _ h1)
    mkAlgHom).mpr ⟨?_, ?_, ?_⟩ d
  · intro i
    simpa [coloredGenerator_idempotent, generatorDegree_idempotent] using
      mkAlgHom_coloredGenerator_mem_reesImageFiltration (Λ := Λ) hP (.idempotent i, i)
  · intro r i
    simpa only [coloredGenerator_dot, generatorDegree_dot] using
      mkAlgHom_coloredGenerator_mem_reesImageFiltration (Λ := Λ) hP (.dot r, i)
  · intro r i
    simpa only [coloredGenerator_crossing, generatorDegree_crossing] using
      mkAlgHom_coloredGenerator_mem_reesImageFiltration (Λ := Λ) hP (.crossing r, i)

/-- For filtered parameters, every element of the Rees algebra of the cyclotomic degree
filtration comes from the cyclotomic algebra for the Rees parameters. -/
theorem toReesAlgebra_surjective (hP : P.IsFiltered) :
    Function.Surjective (toReesAlgebra n Λ hP) := by
  intro x
  have hx (d : ℤ) := degreeFiltration_le_reesImageFiltration hP d
    (mem_laurentCoeffSubalgebra_iff.mp x.property d)
  have hsum := (reesLaurentHom hP).range.sum_mem (t := x.val.coeff.support)
    fun d _ ↦ (mem_reesImageFiltration hP).mp (hx d)
  have hsum' := AddMonoidAlgebra.sum_coeff_single x.val
  dsimp only [Finsupp.sum] at hsum'
  rw [hsum'] at hsum
  obtain ⟨y, hy⟩ := hsum
  exact ⟨y, Subtype.ext hy⟩

/-- The deformation parameter acts injectively before localization. -/
private theorem isSMulRegular_X_rees :
    IsSMulRegular (CyclotomicQuiverHeckeAlgebra P.rees n Λ) (Polynomial.X : k[X]) := by
  induction n with
  | zero =>
    intro x y h
    apply (zeroStrandAlgEquiv P.rees Λ).injective
    apply Polynomial.isRegular_X.left
    simpa only [_root_.map_smul, smul_eq_mul] using congrArg (zeroStrandAlgEquiv P.rees Λ) h
  | succ n ih =>
    let := initialBlockModule P.rees Λ n (n + 1) (Nat.le_succ n)
    let := projective_initialBlockModule P.rees Λ n
    have hr : IsRightRegular
        (algebraMap k[X] (CyclotomicQuiverHeckeAlgebra P.rees n Λ) Polynomial.X) := by
      intro x y h
      apply ih
      simpa only [Algebra.smul_def, (Algebra.commutes _ x), (Algebra.commutes _ y)] using h
    have hop := (isLeftRegular_op.mpr hr).isSMulRegular_of_projective
      (M := CyclotomicQuiverHeckeAlgebra P.rees (n + 1) Λ)
    intro x y h
    apply hop
    simpa only [initialBlockModule_smul, MulOpposite.unop_op, AlgHom.commutes,
      ← (Algebra.commutes _ x), ← (Algebra.commutes _ y), ← Algebra.smul_def] using h

/-- For filtered parameters, the deformation map from the cyclotomic algebra for the Rees
parameters into Laurent polynomials over the original cyclotomic quotient is injective. -/
theorem reesLaurentHom_injective (hP : P.IsFiltered) :
    Function.Injective (reesLaurentHom (n := n) (Λ := Λ) hP) := by
  have hloc : Function.Injective
      (TensorProduct.mk k[X] k[T;T⁻¹] (CyclotomicQuiverHeckeAlgebra P.rees n Λ) 1) :=
    IsLocalizedModule.injective_of_isSMulRegular_powers (r := (Polynomial.X : k[X])) _
      (isSMulRegular_X_rees (P := P) (n := n) (Λ := Λ))
  exact (AddMonoidAlgebra.tensorAlgEquiv k _ ℤ).injective.comp
    ((reesLaurentEquiv hP).injective.comp hloc)

variable (n Λ)

/-- For filtered parameters, the cyclotomic algebra for the Rees parameters is isomorphic to the
Rees algebra of the cyclotomic degree filtration. -/
def reesAlgebraRingEquiv (hP : P.IsFiltered) :
    CyclotomicQuiverHeckeAlgebra P.rees n Λ ≃+*
      laurentCoeffSubalgebra (degreeFiltration P n Λ) :=
  RingEquiv.ofBijective (toReesAlgebra n Λ hP)
    ⟨fun _ _ h ↦ reesLaurentHom_injective hP (congrArg Subtype.val h), toReesAlgebra_surjective hP⟩

/-- The Rees isomorphism has the same values as the comparison homomorphism. -/
@[simp]
theorem reesAlgebraRingEquiv_apply (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    reesAlgebraRingEquiv n Λ hP x = toReesAlgebra n Λ hP x := (rfl)

/-- The inverse Rees isomorphism recovers the element mapped by the comparison. -/
@[simp]
theorem reesAlgebraRingEquiv_symm_toReesAlgebra (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    (reesAlgebraRingEquiv n Λ hP).symm (toReesAlgebra n Λ hP x) = x := by
  rw [← reesAlgebraRingEquiv_apply, RingEquiv.symm_apply_apply]

/-- The Rees comparison maps the inverse image of an element back to that element. -/
@[simp]
theorem toReesAlgebra_reesAlgebraRingEquiv_symm (hP : P.IsFiltered)
    (x : laurentCoeffSubalgebra (degreeFiltration P n Λ)) :
    toReesAlgebra n Λ hP ((reesAlgebraRingEquiv n Λ hP).symm x) = x := by
  rw [← reesAlgebraRingEquiv_apply, RingEquiv.apply_symm_apply]

/-- The variable of the polynomial deformation maps to the central Rees parameter. -/
@[simp]
theorem toReesAlgebra_algebraMap_X (hP : P.IsFiltered) :
    toReesAlgebra n Λ hP (algebraMap k[X] _ Polynomial.X) =
      laurentCoeffSubalgebra.T _ (one_mem_degreeFiltration_one P n Λ) := by
  apply Subtype.ext
  rw [coe_toReesAlgebra_apply, coe_T, ← Polynomial.monomial_one_one_eq_X,
    reesLaurentHom_algebraMap_monomial, map_one, Nat.cast_one]

/-- A constant coefficient maps to the scalar of the Rees algebra. -/
@[simp]
theorem toReesAlgebra_algebraMap_C (hP : P.IsFiltered) (a : k) :
    toReesAlgebra n Λ hP (algebraMap k[X] _ (Polynomial.C a)) =
      algebraMap k _ a := by
  apply Subtype.ext
  rw [coe_toReesAlgebra_apply, ← Polynomial.monomial_zero_left, reesLaurentHom_algebraMap_monomial]
  have hc := (Subalgebra.val (laurentCoeffSubalgebra (degreeFiltration P n Λ))).commutes a
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply] at hc
  exact hc.symm

variable {n Λ}

private def reesSpecializationZero (hP : P.IsFiltered) :
    CyclotomicQuiverHeckeAlgebra P.rees n Λ →+*
      CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ :=
  map (Polynomial.evalRingHom 0) hP.rees_map_eval_zero

private theorem reesSpecializationZero_surjective (hP : P.IsFiltered) :
    Function.Surjective (reesSpecializationZero (n := n) (Λ := Λ) hP) :=
  map_surjective _ _ (Polynomial.eval_surjective 0)

private theorem reesSpecializationZero_eq_zero_iff (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    reesSpecializationZero hP x = 0 ↔
      ∃ y, y * algebraMap k[X] (CyclotomicQuiverHeckeAlgebra P.rees n Λ) Polynomial.X = x := by
  open scoped Pointwise in
  rw [reesSpecializationZero, map_eq_zero_iff _ _ (Polynomial.eval_surjective 0),
    Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top, true_and, Algebra.smul_def, Algebra.commutes]

private theorem comparison_on_coefficients (hP : P.IsFiltered) (f : k[X]) :
    toDegreeAssociatedGraded n Λ hP (reesSpecializationZero hP (algebraMap k[X] _ f)) =
      Ideal.Quotient.mk _ (toReesAlgebra n Λ hP (algebraMap k[X] _ f)) := by
  let g : k[X] →+* DegreeAssociatedGraded P n Λ :=
    (toDegreeAssociatedGraded n Λ hP).toRingHom.comp
      ((reesSpecializationZero hP).comp (algebraMap k[X] _))
  let g' : k[X] →+* DegreeAssociatedGraded P n Λ :=
    (Ideal.Quotient.mk _).comp ((toReesAlgebra n Λ hP).comp (algebraMap k[X] _))
  suffices g = g' from DFunLike.congr_fun this f
  apply Polynomial.ringHom_ext
  · intro a
    simp only [g, g', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      reesSpecializationZero, map_algebraMap, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      AlgHom.commutes, toReesAlgebra_algebraMap_C]
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      ((Ideal.Quotient.mkₐ k (Ideal.span {(
        laurentCoeffSubalgebra.T _ (one_mem_degreeFiltration_one P n Λ))})).commutes a).symm
  · simp only [g, g', RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      reesSpecializationZero, map_algebraMap, Polynomial.coe_evalRingHom, Polynomial.eval_X,
      map_zero, toReesAlgebra_algebraMap_X]
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))).symm

/-- For filtered parameters, specializing the deformation at zero and taking principal symbols
agrees with reducing its Rees image modulo the central Rees parameter. -/
theorem toDegreeAssociatedGraded_map_eval_zero (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.rees n Λ) :
    toDegreeAssociatedGraded n Λ hP (map (Polynomial.evalRingHom 0) hP.rees_map_eval_zero x) =
      Ideal.Quotient.mk _ (toReesAlgebra n Λ hP x) := by
  obtain ⟨z, rfl⟩ := mkAlgHom_surjective x
  have hz : z ∈ Algebra.adjoin k[X] (Set.range (coloredGenerator P.rees (n := n))) := by
    rw [adjoin_range_coloredGenerator]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem _ hw =>
    obtain ⟨s, rfl⟩ := hw
    rw [map_mkAlgHom, map_coloredGenerator,
      toDegreeAssociatedGraded_mkAlgHom, toDegreeAssociatedGraded_coloredGenerator,
      totalSymbol_of_mem _ (coloredGenerator_mem_degreeFiltration P n s),
      mkDegreeAssociatedGraded_symbol, symbol_apply, toReesAlgebra_mkAlgHom_coloredGenerator]
  | algebraMap f =>
    rw [AlgHom.commutes]
    exact comparison_on_coefficients hP f
  | add _ _ _ _ hu hv => simp only [map_add, hu, hv]
  | mul _ _ _ _ hu hv => simp only [map_mul, hu, hv]

/-- For filtered parameters, the principal-symbol map from the homogeneous cyclotomic
algebra to the associated graded of the cyclotomic degree filtration is injective. -/
theorem toDegreeAssociatedGraded_injective (hP : P.IsFiltered) :
    Function.Injective (toDegreeAssociatedGraded n Λ hP) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := reesSpecializationZero_surjective hP x
  rw [reesSpecializationZero, toDegreeAssociatedGraded_map_eval_zero,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hx
  obtain ⟨z, hz⟩ := hx
  obtain ⟨w, rfl⟩ := toReesAlgebra_surjective hP z
  apply (reesSpecializationZero_eq_zero_iff hP y).mpr
  refine ⟨w, ?_⟩
  apply (reesAlgebraRingEquiv n Λ hP).injective
  simpa only [reesAlgebraRingEquiv_apply, map_mul, toReesAlgebra_algebraMap_X] using hz

variable (n Λ)

/-- For filtered parameters the homogeneous cyclotomic algebra is isomorphic to the associated
graded algebra of the cyclotomic degree filtration, via the principal-symbol map. -/
def degreeAssociatedGradedEquiv (hP : P.IsFiltered) :
    CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ ≃ₐ[k] DegreeAssociatedGraded P n Λ :=
  AlgEquiv.ofBijective (toDegreeAssociatedGraded n Λ hP)
    ⟨toDegreeAssociatedGraded_injective hP, toDegreeAssociatedGraded_surjective hP⟩

/-- The isomorphism to the associated graded agrees on elements with the principal-symbol
map `toDegreeAssociatedGraded`. -/
@[simp]
theorem degreeAssociatedGradedEquiv_apply (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ) :
    degreeAssociatedGradedEquiv n Λ hP x = toDegreeAssociatedGraded n Λ hP x :=
  AlgEquiv.ofBijective_apply _ _ _

/-- As an algebra homomorphism, the associated-graded isomorphism is the principal-symbol map. -/
@[simp]
theorem degreeAssociatedGradedEquiv_toAlgHom (hP : P.IsFiltered) :
    (degreeAssociatedGradedEquiv n Λ hP).toAlgHom = toDegreeAssociatedGraded n Λ hP :=
  AlgHom.ext (degreeAssociatedGradedEquiv_apply n Λ hP)

/-- The inverse associated-graded isomorphism recovers an element from its principal symbol. -/
@[simp]
theorem degreeAssociatedGradedEquiv_symm_toDegreeAssociatedGraded (hP : P.IsFiltered)
    (x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ) :
    (degreeAssociatedGradedEquiv n Λ hP).symm (toDegreeAssociatedGraded n Λ hP x) = x := by
  rw [← degreeAssociatedGradedEquiv_apply, AlgEquiv.symm_apply_apply]

/-- The principal-symbol map recovers an associated-graded element from its inverse image. -/
@[simp]
theorem toDegreeAssociatedGraded_degreeAssociatedGradedEquiv_symm (hP : P.IsFiltered)
    (x : DegreeAssociatedGraded P n Λ) :
    toDegreeAssociatedGraded n Λ hP ((degreeAssociatedGradedEquiv n Λ hP).symm x) = x := by
  rw [← degreeAssociatedGradedEquiv_apply, AlgEquiv.apply_symm_apply]

/-- For filtered parameters, the principal-symbol map preserves and reflects the homogeneous
pieces. -/
@[simp]
theorem toDegreeAssociatedGraded_mem_gradedPiece_iff (hP : P.IsFiltered) (d : ℤ)
    (x : CyclotomicQuiverHeckeAlgebra P.homogeneousPart n Λ) :
    toDegreeAssociatedGraded n Λ hP x ∈
      laurentCoeffSubalgebra.gradedPiece (degreeFiltration P n Λ)
        (one_mem_degreeFiltration_one P n Λ) d ↔
      x ∈ gradedPiece P.homogeneousPart n Λ d := by
  rw [← toDegreeAssociatedGradedHom_apply]
  exact Graded.map_mem_iff_of_injective _ fun a b h ↦ toDegreeAssociatedGraded_injective hP
    (by simpa only [toDegreeAssociatedGradedHom_apply] using h)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
