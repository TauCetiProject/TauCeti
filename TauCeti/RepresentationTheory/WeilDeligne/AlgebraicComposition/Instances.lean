/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.Determinant
public import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition.Product
public import TauCeti.RepresentationTheory.WeilDeligne.Determinant

/-!
# The standard operations on Weil–Deligne parameters are composites with algebraic representations

Let `(Vᵢ, rᵢ, Nᵢ)` be a finite family of raw Weil–Deligne parameters over a field. The direct sum,
the tensor product, the dual, the character twist and the determinant of members of the family are
composites `ρ ∘ (r, N)` with the algebraic representations `Vᵢ ⊕ Vⱼ`, `Vᵢ ⊗ Vⱼ`, `Vᵢ*`, `Vᵢ ⊗ Vⱼ`
for a line `Vⱼ`, and `det Vᵢ` of `∏ᵢ GL(Vᵢ)`. Their monodromies `N ⊕ N'`, `N ⊗ 1 + 1 ⊗ N'`, `-Nᵗ`,
`N` and `0` are the values of the differentials.

The representations act on column vectors. The first four composites are therefore isomorphic, not
equal, to the operations on the spaces `Vᵢ`, by the coordinates in the bases. The determinant acts
on the field in both cases, and there the two parameters are equal.

## Main definitions

* `TauCeti.WeilDeligneParameter.algebraicCompPiStandardIso`: the parameter at `i` is the composite
  with the standard representation of the factor `i`.
* `TauCeti.WeilDeligneParameter.prodIsoAlgebraicCompPi`,
  `.tensorIsoAlgebraicCompPi`, `.dualIsoAlgebraicCompPi`, `.twistIsoAlgebraicCompPi`: direct sums,
  tensor products, duals and character twists as composites.
* `TauCeti.WeilDeligneParameter.tensorOfCharacterIso`: the tensor product with the rank-one
  parameter of a character is the twist by this character.

## Main results

* `TauCeti.WeilDeligneParameter.algebraicComp_determinantComodule`,
  `.algebraicCompPi_determinantComodule`: the determinant as a composite.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

noncomputable section

namespace TauCeti.WeilDeligneParameter

open GeneralLinear Comodule
open scoped TensorProduct

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### Character twists as tensor products -/

section Twist

variable {V : Type*} [AddCommGroup V] [Module E V] (D : WeilDeligneParameter E W V deg q)
  (χ : W →* Eˣ) (hχ : IsOpen (χ.ker : Set W))

/-- **The tensor product with the rank-one parameter `(E, χ, 0)` is the twist by `χ`**, through the
canonical isomorphism `V ⊗ E ≃ V`. -/
def tensorOfCharacterIso : Iso (D.tensor (ofCharacter deg q χ hχ)) (D.twist χ hχ) :=
  Iso.ofBijective
    { toLinearMap := (TensorProduct.rid E V).toLinearMap
      isIntertwining' w := TensorProduct.ext' fun v x ↦ by
        simp [smul_smul, mul_comm]
      comp_N := TensorProduct.ext' fun v x ↦ by simp }
    (TensorProduct.rid E V).bijective

@[simp]
theorem tensorOfCharacterIso_tmul (v : V) (x : E) :
    D.tensorOfCharacterIso χ hχ (v ⊗ₜ[E] x) = x • v :=
  (congrFun (Iso.coe_ofBijective _ _) _).trans (TensorProduct.rid_tmul v x)

end Twist

/-! ### Determinants -/

section Determinant

variable {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ} (D : WeilDeligneParameter E W V deg q)
  (b : Module.Basis (Fin n) E V)

/-- **The determinant is the composite with the determinant representation of `GL(V)`.** Its
monodromy is zero, because the trace of the nilpotent endomorphism `N` is zero. -/
theorem algebraicComp_determinantComodule :
    letI : Comodule E (coordinateHopfAlgebra E n) E := determinantComodule E n E
    D.algebraicComp b E = D.det := by
  let _ : Comodule E (coordinateHopfAlgebra E n) E := determinantComodule E n E
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ LinearMap.ext fun x ↦ ?_) ?_
  · rw [algebraicComp_r, matrixAction_determinantComodule, coe_matrixHom, LinearMap.det_toMatrix,
      det_r_apply, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul]
  · have hN : IsNilpotent (LinearMap.toMatrix b b D.N) :=
      D.isNilpotent_N.map (LinearMap.toMatrixAlgEquiv b)
    rw [algebraicComp_N, matrixDifferential_determinantComodule, det_N,
      (Matrix.isNilpotent_trace_of_isNilpotent hN).eq_zero, zero_smul]

end Determinant

/-! ### Operations on a family -/

section Family

variable {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)]
  {n : ι → ℕ} (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i)) (i j : ι)

/-- The determinant of the parameter at `i` is the composite with the determinant representation of
the factor `i` of `∏ᵢ GL(Vᵢ)`. -/
theorem algebraicCompPi_determinantComodule :
    letI : Comodule E (coordinateHopfAlgebra E (n i)) E := determinantComodule E (n i) E
    letI : Comodule E (coordinateHopfAlgebraPi E n) E :=
      Corestrict (includeGLFactor E n i).hom.toCoalgHom
    algebraicCompPi D b E = (D i).det := by
  let _ : Comodule E (coordinateHopfAlgebra E (n i)) E := determinantComodule E (n i) E
  exact (algebraicCompPi_corestrict_includeFactor D b i E).trans
    ((D i).algebraicComp_determinantComodule (b i))

attribute [local instance] standardFactorComodule

/-- **Composition with the standard representation of the factor `i`** is the parameter at `i`: the
coordinates in the basis are an isomorphism onto the composite. -/
def algebraicCompPiStandardIso : Iso (D i) (algebraicCompPi D b (Fin (n i) → E)) :=
  Iso.ofBijective
    { toLinearMap := (b i).equivFun.toLinearMap
      isIntertwining' w := LinearMap.ext fun v ↦ by
        rw [algebraicCompPi_r, matrixActionPi_standardFactorComodule, coe_matrixHom]
        exact (LinearMap.toMatrix_mulVec_repr (b i) (b i) ((D i).r w) v).symm
      comp_N := LinearMap.ext fun v ↦ by
        rw [algebraicCompPi_N, matrixDifferentialPi_standardFactorComodule]
        exact (LinearMap.toMatrix_mulVec_repr (b i) (b i) (D i).N v).symm }
    (b i).equivFun.bijective

@[simp]
theorem algebraicCompPiStandardIso_apply (v : V i) :
    algebraicCompPiStandardIso D b i v = (b i).equivFun v :=
  congrFun (Iso.coe_ofBijective _ _) v

/-- **The direct sum is a composite**, with the representation `Vᵢ ⊕ Vⱼ` of `∏ᵢ GL(Vᵢ)`. The
isomorphism is given by the coordinates in the bases. -/
def prodIsoAlgebraicCompPi :
    letI : Comodule E (coordinateHopfAlgebraPi E n) ((Fin (n i) → E) × (Fin (n j) → E)) :=
      Comodule.Prod
    Iso ((D i).prod (D j)) (algebraicCompPi D b ((Fin (n i) → E) × (Fin (n j) → E))) :=
  let f := (algebraicCompPiStandardIso D b i).prodCongr (algebraicCompPiStandardIso D b j)
  { toLinearEquiv := f.toLinearEquiv
    isIntertwining' w := by
      rw [algebraicCompPi_prod]
      exact f.comp_r w
    comp_N := by
      rw [algebraicCompPi_prod]
      exact f.comp_N }

@[simp]
theorem prodIsoAlgebraicCompPi_apply (x : V i × V j) :
    prodIsoAlgebraicCompPi D b i j x = ((b i).equivFun x.1, (b j).equivFun x.2) :=
  (Iso.prodCongr_apply (algebraicCompPiStandardIso D b i) (algebraicCompPiStandardIso D b j)
    x).trans (by simp only [algebraicCompPiStandardIso_apply])

/-- **The tensor product is a composite**, with the representation `Vᵢ ⊗ Vⱼ` of `∏ᵢ GL(Vᵢ)`. The
isomorphism is given by the coordinates in the bases. -/
def tensorIsoAlgebraicCompPi :
    letI : Comodule E (coordinateHopfAlgebraPi E n) ((Fin (n i) → E) ⊗[E] (Fin (n j) → E)) :=
      Comodule.tensor _ _ _ _
    Iso ((D i).tensor (D j)) (algebraicCompPi D b ((Fin (n i) → E) ⊗[E] (Fin (n j) → E))) :=
  let f := (algebraicCompPiStandardIso D b i).tensor (algebraicCompPiStandardIso D b j)
  { toLinearEquiv := f.toLinearEquiv
    isIntertwining' w := by
      rw [algebraicCompPi_tensor]
      exact f.comp_r w
    comp_N := by
      rw [algebraicCompPi_tensor]
      exact f.comp_N }

@[simp]
theorem tensorIsoAlgebraicCompPi_tmul (v : V i) (v' : V j) :
    tensorIsoAlgebraicCompPi D b i j (v ⊗ₜ[E] v') =
      (b i).equivFun v ⊗ₜ[E] (b j).equivFun v' :=
  (Iso.tensor_tmul (algebraicCompPiStandardIso D b i) (algebraicCompPiStandardIso D b j)
    v v').trans (by simp only [algebraicCompPiStandardIso_apply])

/-- **The dual is a composite**, with the representation `Vᵢ*` of `∏ᵢ GL(Vᵢ)`. The isomorphism is
the transpose of the inverse of the coordinates in the basis. -/
def dualIsoAlgebraicCompPi :
    letI : Comodule E (coordinateHopfAlgebraPi E n) (Module.Dual E (Fin (n i) → E)) :=
      Comodule.dual _ _ _
    Iso (D i).dual (algebraicCompPi D b (Module.Dual E (Fin (n i) → E))) :=
  let f := (algebraicCompPiStandardIso D b i).symm.dual
  { toLinearEquiv := f.toLinearEquiv
    isIntertwining' w := by
      rw [algebraicCompPi_dual]
      exact f.comp_r w
    comp_N := by
      rw [algebraicCompPi_dual]
      exact f.comp_N }

@[simp]
theorem dualIsoAlgebraicCompPi_apply (φ : Module.Dual E (V i)) (x : Fin (n i) → E) :
    dualIsoAlgebraicCompPi D b i φ x = φ ((b i).equivFun.symm x) := by
  refine (DFunLike.congr_fun
    (Iso.dual_apply (algebraicCompPiStandardIso D b i).symm φ) x).trans ?_
  refine congrArg φ ((algebraicCompPiStandardIso D b i).injective ?_)
  exact ((algebraicCompPiStandardIso D b i).apply_symm_apply x).trans
    ((algebraicCompPiStandardIso_apply D b i _).trans ((b i).equivFun.apply_symm_apply x)).symm

/-- **The character twist is a composite**, with the representation `Vᵢ ⊗ Vⱼ` of `∏ᵢ GL(Vᵢ)`, when
the parameter at `j` is isomorphic to the rank-one parameter of the character. -/
def twistIsoAlgebraicCompPi {χ : W →* Eˣ} {hχ : IsOpen (χ.ker : Set W)}
    (e : Iso (D j) (ofCharacter deg q χ hχ)) :
    letI : Comodule E (coordinateHopfAlgebraPi E n) ((Fin (n i) → E) ⊗[E] (Fin (n j) → E)) :=
      Comodule.tensor _ _ _ _
    Iso ((D i).twist χ hχ) (algebraicCompPi D b ((Fin (n i) → E) ⊗[E] (Fin (n j) → E))) :=
  letI : Comodule E (coordinateHopfAlgebraPi E n) ((Fin (n i) → E) ⊗[E] (Fin (n j) → E)) :=
    Comodule.tensor _ _ _ _
  (((D i).tensorOfCharacterIso χ hχ).symm.trans ((Iso.refl (D i)).tensor e.symm)).trans
    (tensorIsoAlgebraicCompPi D b i j)

/-- The coordinates of the twist: a vector `v` goes to the tensor product of its coordinates with
the coordinates of the vector of the line `Vⱼ` that `e` sends to `1`. -/
@[simp]
theorem twistIsoAlgebraicCompPi_apply {χ : W →* Eˣ} {hχ : IsOpen (χ.ker : Set W)}
    (e : Iso (D j) (ofCharacter deg q χ hχ)) (v : V i) :
    twistIsoAlgebraicCompPi D b i j e v =
      (b i).equivFun v ⊗ₜ[E] (b j).equivFun (e.symm 1) := by
  have h : ((D i).tensorOfCharacterIso χ hχ).symm v = v ⊗ₜ[E] (1 : E) :=
    ((D i).tensorOfCharacterIso χ hχ).injective (by simp)
  rw [twistIsoAlgebraicCompPi, Iso.trans_apply, Iso.trans_apply, h, Iso.tensor_tmul,
    tensorIsoAlgebraicCompPi_tmul, Iso.refl_apply]

end Family

end TauCeti.WeilDeligneParameter
