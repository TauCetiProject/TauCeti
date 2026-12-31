/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Algebra.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
import TauCeti.Topology.ConnectedComponents

/-!
# Functoriality of the affine point topology

Precomposition and continuous change of coefficients are continuous for the evaluation topology.
`AlgEquiv.pointComapHomeomorph` upgrades Mathlib's `AlgEquiv.arrowCongr` to a homeomorphism
for a coordinate algebra equivalence. A surjection of coordinate rings gives a closed embedding
of points over a T1 ring. Change of coefficients preserves embeddings and closed embeddings,
and preserves open embeddings when the coordinate algebra is of finite type. For the points of an
affine space it preserves density of the range. Along an injective map of coefficients `R → S`,
with no topology on `R`, the points with values in `R` form a closed subset of those with values in
`S` when the image of `R` is closed, and a discrete subset when it is discrete and the coordinate
algebra is commutative of finite type.
Finiteness of the set of connected components of the points passes along a continuous map of
coefficients with a section.
Over a reduced ring, passing to the quotient by the nilradical does not change the point space.
Tensor products give products of point spaces, and base change does not alter the point topology.

These results allow affine presentations and changes of coefficient rings to be used in the
construction of topological groups of rational points and integral points.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Prop. 2.1 and Examples 2.2–2.3.
* The surjective-precomposition argument follows Andrew Yang and Christian Merten's
  `CommRingCat.HomTopology.isClosedEmbedding_precomp_of_surjective` in Mathlib.
-/

public section

open Topology TensorProduct

namespace TauCeti.PointTopology

section Semiring

variable {k A B R S : Type*} [CommSemiring k]
  [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
  [Semiring R] [Algebra k R] [Semiring S] [Algebra k S]
  [TopologicalSpace R] [TopologicalSpace S]

/-- Precomposition by a coordinate algebra map is continuous on points. -/
@[continuity, fun_prop]
theorem continuous_comap (φ : B →ₐ[k] A) :
    Continuous fun x : A →ₐ[k] R ↦ x.comp φ :=
  continuous_iff.2 fun b ↦ continuous_eval (φ b)

/-- Precomposition by a coordinate algebra equivalence is a homeomorphism of point spaces. -/
def _root_.AlgEquiv.pointComapHomeomorph (e : B ≃ₐ[k] A) : (A →ₐ[k] R) ≃ₜ (B →ₐ[k] R) where
  toEquiv := AlgEquiv.arrowCongr e.symm AlgEquiv.refl
  continuous_toFun := continuous_comap e.toAlgHom
  continuous_invFun := continuous_comap e.symm.toAlgHom

/-- The point-space homeomorphism sends a point to its composite with the equivalence. -/
@[simp]
theorem _root_.AlgEquiv.coe_pointComapHomeomorph (e : B ≃ₐ[k] A) :
    ⇑(e.pointComapHomeomorph (R := R)) = fun p ↦ p.comp e.toAlgHom :=
  (rfl)

/-- The inverse point-space homeomorphism is precomposition with the inverse equivalence. -/
@[simp]
theorem _root_.AlgEquiv.coe_pointComapHomeomorph_symm (e : B ≃ₐ[k] A) :
    ⇑(e.pointComapHomeomorph (R := R)).symm = fun p ↦ p.comp e.symm.toAlgHom :=
  (rfl)

/-- A surjection of coordinate algebras induces an embedding of point spaces. -/
theorem isEmbedding_comap_of_surjective (φ : B →ₐ[k] A) (hφ : Function.Surjective φ) :
    IsEmbedding fun x : A →ₐ[k] R ↦ x.comp φ := by
  refine .of_comp (continuous_comap φ) isEmbedding_coeFn.continuous ?_
  exact (Function.Surjective.isEmbedding_comp φ hφ).comp isEmbedding_coeFn

/-- Continuous change of coefficients is continuous on points. -/
@[continuity, fun_prop]
theorem continuous_map_codomain (ψ : R →ₐ[k] S) (hψ : Continuous ψ) :
    Continuous fun x : A →ₐ[k] R ↦ ψ.comp x :=
  continuous_iff.2 fun a ↦ hψ.comp (continuous_eval a)

/-- If `ψ : R → S` is a continuous algebra map with a section `σ`, which need not be continuous, and
the space of points with values in `R` has finitely many connected components, then so does the
space of points with values in `S`. -/
theorem finite_connectedComponents_of_comp_eq_id [Finite (ConnectedComponents (A →ₐ[k] R))]
    (ψ : R →ₐ[k] S) (hψ : Continuous ψ) (σ : S →ₐ[k] R) (h : ψ.comp σ = .id k S) :
    Finite (ConnectedComponents (A →ₐ[k] S)) :=
  (continuous_map_codomain ψ hψ).finite_connectedComponents_of_surjective fun x ↦
    ⟨σ.comp x, by simp [← AlgHom.comp_assoc, h]⟩

/-- An embedding of coefficient rings induces an embedding of point spaces. -/
theorem isEmbedding_map_codomain (ψ : R →ₐ[k] S) (hψ : IsEmbedding ψ) :
    IsEmbedding fun x : A →ₐ[k] R ↦ ψ.comp x := by
  refine .of_comp (continuous_map_codomain ψ hψ.continuous)
    isEmbedding_coeFn.continuous ?_
  exact (IsEmbedding.piMap (fun _ : A ↦ hψ)).comp isEmbedding_coeFn

omit [TopologicalSpace R] in
/-- If an injective coefficient map `ψ : R → S` has closed image, then the points with values in
`R` form a closed subset of the points with values in `S`. No topology on `R` and no finiteness
or separation assumption on the coordinate algebra or on `S` is needed. -/
theorem isClosed_range_map_codomain (ψ : R →ₐ[k] S) (hψ : Function.Injective ψ)
    (hc : IsClosed (Set.range ψ)) :
    IsClosed (Set.range fun x : A →ₐ[k] R ↦ ψ.comp x) := by
  rw [AlgHom.range_comp_left_of_injective ψ hψ, Set.ofPred_forall]
  exact isClosed_iInter fun a ↦ hc.preimage (continuous_eval a)

/-- A closed embedding of coefficient rings induces a closed embedding on points, with no
finiteness or separation assumption on the coordinate algebra or the coefficient rings. -/
theorem isClosedEmbedding_map_codomain (ψ : R →ₐ[k] S) (hψ : IsClosedEmbedding ψ) :
    IsClosedEmbedding fun x : A →ₐ[k] R ↦ ψ.comp x :=
  ⟨isEmbedding_map_codomain ψ hψ.isEmbedding,
    isClosed_range_map_codomain ψ hψ.injective hψ.isClosed_range⟩

end Semiring

section FiniteType

variable {k A R S : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring R] [Algebra k R] [Semiring S] [Algebra k S]
  [TopologicalSpace R] [TopologicalSpace S]

/-- An open embedding of coefficient rings induces an open embedding on points of a finite type
algebra. Finite type is needed because infinitely many coordinate conditions need not be open. -/
theorem isOpenEmbedding_map_codomain [Algebra.FiniteType k A]
    (ψ : R →ₐ[k] S) (hψ : IsOpenEmbedding ψ) :
    IsOpenEmbedding fun x : A →ₐ[k] R ↦ ψ.comp x := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  refine ⟨isEmbedding_map_codomain ψ hψ.isEmbedding, ?_⟩
  rw [AlgHom.range_comp_left_eq_of_adjoin_eq_top ψ hψ.injective
    (a := ((↑) : s → A)) (by simpa using hs)]
  convert isOpen_iInter_of_finite (fun i : s ↦
    hψ.isOpen_range.preimage (continuous_eval (k := k) (A := A) (i : A))) using 1
  ext x
  simp

end FiniteType

section AffineSpace

variable {k A R S : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [CommSemiring R] [Algebra k R] [CommSemiring S] [Algebra k S] [TopologicalSpace S]
  [IsTopologicalSemiring S]

/-- A coefficient map with dense range induces a map with dense range on the points of an affine
scheme isomorphic to an affine space, of any dimension. The coordinate algebra must be a polynomial
algebra: `ℚ` is dense in `ℝ`, but the rational points of `x² = 2` are not dense in the real
points. -/
theorem denseRange_map_codomain_of_algEquiv_mvPolynomial {σ : Type*} (e : A ≃ₐ[k] MvPolynomial σ k)
    (ψ : R →ₐ[k] S) (hψ : DenseRange ψ) : DenseRange fun x : A →ₐ[k] R ↦ ψ.comp x := by
  -- In the coordinates `S^σ` of the points, the image contains that of `R^σ`.
  let f := (mvPolynomialHomeomorph k S σ).symm.trans e.pointComapHomeomorph
  have hd : DenseRange fun (v : σ → R) i ↦ ψ (v i) := .piMap fun _ ↦ hψ
  refine (f.surjective.denseRange.comp hd f.continuous).mono ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨(MvPolynomial.aeval v).comp e.toAlgHom, ?_⟩
  simp [f, ← AlgHom.comp_assoc, MvPolynomial.comp_aeval]

end AffineSpace

section Discrete

variable {k A R S : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
  [CommSemiring R] [Algebra k R] [Semiring S] [Algebra k S] [TopologicalSpace S]

/-- If an injective coefficient map `ψ : R → S` has discrete image, then the points with values in
`R` of a finite type algebra form a discrete subset of the points with values in `S`. Finite type
is needed: for a polynomial ring in infinitely many variables the points over a discrete ring are
not discrete (`TauCeti.PointTopology.not_discreteTopology_mvPolynomial`). -/
theorem isDiscrete_range_map_codomain [Algebra.FiniteType k A] (ψ : R →ₐ[k] S)
    (hψ : Function.Injective ψ) (hd : IsDiscrete (Set.range ψ)) :
    IsDiscrete (Set.range fun x : A →ₐ[k] R ↦ ψ.comp x) := by
  -- With the topology induced from `S`, the ring `R` is discrete and `ψ` is an embedding, so the
  -- points with values in `R` are discrete and embed in the points with values in `S`.
  let : TopologicalSpace R := .induced ψ ‹_›
  have hψe : IsEmbedding ψ := ⟨⟨rfl⟩, hψ⟩
  have := isDiscrete_iff_discreteTopology.1 hd
  have : DiscreteTopology R := hψe.toHomeomorph.isEmbedding.discreteTopology
  have := discreteTopology_of_finiteType (k := k) (A := A) (R := R)
  exact (isEmbedding_map_codomain ψ hψe).isInducing.isDiscrete_range

end Discrete

section Ring

variable {k A B R : Type*} [CommSemiring k] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [Ring R] [Algebra k R] [TopologicalSpace R]

/-- A surjection of coordinate rings induces a closed embedding of points over a T1 ring. -/
theorem isClosedEmbedding_comap_of_surjective [T1Space R]
    (φ : B →ₐ[k] A) (hφ : Function.Surjective φ) :
    IsClosedEmbedding fun x : A →ₐ[k] R ↦ x.comp φ := by
  refine ⟨isEmbedding_comap_of_surjective φ hφ, ?_⟩
  rw [AlgHom.range_comp_right_of_surjective φ hφ]
  convert isClosed_biInter (fun b (_ : b ∈ RingHom.ker (φ : B →+* A)) ↦
    (isClosed_singleton (x := (0 : R))).preimage
      (continuous_eval (k := k) (A := B) (R := R) b)) using 1
  ext x
  simp

end Ring

section Nilradical

variable {k A R : Type*} [CommSemiring k] [CommRing A] [Algebra k A]
  [Semiring R] [Algebra k R] [IsReduced R] [TopologicalSpace R]

variable (k A R) in
/-- Over a reduced ring, every point of `A` factors uniquely through `A ⧸ nilradical A`:
precomposition with the quotient map is a homeomorphism of point spaces. No separation or
finiteness hypothesis is needed. -/
noncomputable def quotientNilradicalHomeomorph :
    (A ⧸ nilradical A →ₐ[k] R) ≃ₜ (A →ₐ[k] R) where
  toFun x := x.comp (Ideal.Quotient.mkₐ k (nilradical A))
  invFun x := Ideal.Quotient.liftₐ (nilradical A) x fun a ha ↦
    IsReduced.eq_zero _ ((mem_nilradical.mp ha).map x)
  left_inv x := Ideal.Quotient.algHom_ext k (Ideal.Quotient.liftₐ_comp _ _ _)
  right_inv x := Ideal.Quotient.liftₐ_comp _ _ _
  continuous_toFun := continuous_comap _
  continuous_invFun := by
    refine (isEmbedding_comap_of_surjective (R := R) _
      (Ideal.Quotient.mkₐ_surjective k (nilradical A))).continuous_iff.2 ?_
    convert continuous_id
    funext x
    exact Ideal.Quotient.liftₐ_comp _ _ _

/-- The homeomorphism `quotientNilradicalHomeomorph` is precomposition with the quotient map. -/
@[simp]
theorem quotientNilradicalHomeomorph_apply (x : A ⧸ nilradical A →ₐ[k] R) :
    quotientNilradicalHomeomorph k A R x = x.comp (Ideal.Quotient.mkₐ k (nilradical A)) :=
  (rfl)

/-- The inverse of `quotientNilradicalHomeomorph` is the lift of a point to the quotient by the
nilradical. -/
theorem quotientNilradicalHomeomorph_symm_apply (x : A →ₐ[k] R) :
    (quotientNilradicalHomeomorph k A R).symm x = Ideal.Quotient.liftₐ (nilradical A) x
      fun _ ha ↦ IsReduced.eq_zero _ ((mem_nilradical.mp ha).map x) :=
  (rfl)

/-- The inverse of `quotientNilradicalHomeomorph` sends a point to the map it induces on
the quotient by the nilradical. -/
@[simp]
theorem quotientNilradicalHomeomorph_symm_apply_mk (x : A →ₐ[k] R) (a : A) :
    (quotientNilradicalHomeomorph k A R).symm x (Ideal.Quotient.mk (nilradical A) a) = x a := by
  rw [quotientNilradicalHomeomorph_symm_apply, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk _ _ _

end Nilradical

/-- For a family of algebra maps out of a tensor product, continuity of evaluation on pure
tensors implies continuity in the point topology. The algebra-map scalar ring can differ from
the tensor-product scalar ring. -/
theorem continuous_of_continuous_tmul {k C A B R X : Type*}
    [CommSemiring k] [CommSemiring C] [Semiring A] [Algebra C A]
    [Semiring B] [Algebra C B] [Algebra k (A ⊗[C] B)]
    [Semiring R] [Algebra k R] [TopologicalSpace R] [ContinuousAdd R]
    [TopologicalSpace X] (f : X → (A ⊗[C] B →ₐ[k] R))
    (h : ∀ a b, Continuous fun x ↦ f x (a ⊗ₜ[C] b)) : Continuous f := by
  refine continuous_iff.2 fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add t u ht hu => simpa only [map_add] using ht.fun_add hu

section TensorProduct

variable {k A B R : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Semiring B] [Algebra k B] [CommSemiring R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalSemiring R]

variable (k A B R) in
/-- Points of a tensor product are homeomorphic to the product of the two point spaces. -/
noncomputable def tensorProductHomeomorph :
    (A ⊗[k] B →ₐ[k] R) ≃ₜ (A →ₐ[k] R) × (B →ₐ[k] R) where
  toFun x := ⟨x.comp Algebra.TensorProduct.includeLeft,
    x.comp Algebra.TensorProduct.includeRight⟩
  invFun x := Algebra.TensorProduct.lift x.1 x.2 (fun _ _ ↦ .all _ _)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  continuous_toFun := (continuous_comap _).prodMk (continuous_comap _)
  continuous_invFun := by
    refine continuous_of_continuous_tmul _ fun a b ↦ ?_
    simpa only [Algebra.TensorProduct.lift_tmul, Function.comp_apply] using
      ((continuous_eval a).comp continuous_fst).fun_mul
        ((continuous_eval b).comp continuous_snd)

/-- The tensor-product comparison restricts a point to the left factor, by precomposing with the
left inclusion `a ↦ a ⊗ₜ 1`. -/
@[simp]
theorem tensorProductHomeomorph_apply_fst (x : A ⊗[k] B →ₐ[k] R) :
    (tensorProductHomeomorph k A B R x).1 = x.comp Algebra.TensorProduct.includeLeft :=
  (rfl)

/-- The tensor-product comparison restricts a point to the right factor, by precomposing with the
right inclusion `b ↦ 1 ⊗ₜ b`. -/
@[simp]
theorem tensorProductHomeomorph_apply_snd (x : A ⊗[k] B →ₐ[k] R) :
    (tensorProductHomeomorph k A B R x).2 = x.comp Algebra.TensorProduct.includeRight :=
  (rfl)

/-- The inverse tensor-product comparison multiplies the two coordinate values. -/
@[simp]
theorem tensorProductHomeomorph_symm_apply_tmul
    (x : (A →ₐ[k] R) × (B →ₐ[k] R)) (a : A) (b : B) :
    (tensorProductHomeomorph k A B R).symm x (a ⊗ₜ[k] b) = x.1 a * x.2 b :=
  Algebra.TensorProduct.lift_tmul x.1 x.2 (fun _ _ ↦ .all _ _) a b

end TensorProduct

section BaseChange

variable {k K A R : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]
  [Semiring A] [Algebra k A] [Semiring R] [Algebra k R] [Algebra K R]
  [IsScalarTower k K R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousConstSMul K R]

variable (k K A R) in
/-- The base-change adjunction is a homeomorphism for the evaluation point topologies.
Extending a point uses only finite sums of scalar multiples, so continuity of addition and of
multiplication by each scalar from `K` suffices. -/
noncomputable def baseChangeHomeomorph :
    (K ⊗[k] A →ₐ[K] R) ≃ₜ (A →ₐ[k] R) where
  toEquiv := (AlgHom.liftEquiv k K A R).symm
  continuous_toFun := continuous_iff.2 fun a ↦ by
    simpa only [Equiv.toFun_as_coe, AlgHom.liftEquiv_symm_apply] using
      (continuous_eval (k := K) (A := K ⊗[k] A) (R := R) (1 ⊗ₜ[k] a))
  continuous_invFun := by
    refine continuous_of_continuous_tmul _ fun c a ↦ ?_
    simp only [Equiv.invFun_as_coe, Equiv.symm_symm, AlgHom.liftEquiv_tmul]
    exact (continuous_eval a).const_smul c

/-- Restriction along base change evaluates at `1 ⊗ a`. -/
@[simp]
theorem baseChangeHomeomorph_apply (x : K ⊗[k] A →ₐ[K] R) (a : A) :
    baseChangeHomeomorph k K A R x a = x (1 ⊗ₜ[k] a) := by
  simp only [baseChangeHomeomorph, Homeomorph.homeomorph_mk_coe,
    AlgHom.liftEquiv_symm_apply]

/-- Extending a point across base change uses the prescribed coefficient algebra structure. -/
@[simp]
theorem baseChangeHomeomorph_symm_apply_tmul (x : A →ₐ[k] R) (c : K) (a : A) :
    (baseChangeHomeomorph k K A R).symm x (c ⊗ₜ[k] a) = c • x a :=
  AlgHom.liftEquiv_tmul x c a

variable (k K A R) in
/-- The base-change adjunction `baseChangeHomeomorph` on the convolution types of points. -/
noncomputable def baseChangeConvHomeomorph :
    WithConv (K ⊗[k] A →ₐ[K] R) ≃ₜ WithConv (A →ₐ[k] R) where
  toEquiv := WithConv.congr (baseChangeHomeomorph k K A R).toEquiv
  continuous_toFun := isHomeomorph_ofConv.isEmbedding.isInducing.continuous_iff.2 <|
    (baseChangeHomeomorph k K A R).continuous.comp isHomeomorph_ofConv.continuous
  continuous_invFun := isHomeomorph_ofConv.isEmbedding.isInducing.continuous_iff.2 <|
    (baseChangeHomeomorph k K A R).symm.continuous.comp isHomeomorph_ofConv.continuous

/-- Restriction along base change of convolution points evaluates at `1 ⊗ a`. -/
@[simp]
theorem baseChangeConvHomeomorph_apply (x : WithConv (K ⊗[k] A →ₐ[K] R)) (a : A) :
    (baseChangeConvHomeomorph k K A R x).ofConv a = x.ofConv (1 ⊗ₜ[k] a) :=
  baseChangeHomeomorph_apply x.ofConv a

/-- Extending a convolution point across base change uses the prescribed coefficient algebra
structure. -/
@[simp]
theorem baseChangeConvHomeomorph_symm_apply_tmul (x : WithConv (A →ₐ[k] R)) (c : K) (a : A) :
    ((baseChangeConvHomeomorph k K A R).symm x).ofConv (c ⊗ₜ[k] a) = c • x.ofConv a :=
  baseChangeHomeomorph_symm_apply_tmul x.ofConv c a

end BaseChange

end TauCeti.PointTopology
