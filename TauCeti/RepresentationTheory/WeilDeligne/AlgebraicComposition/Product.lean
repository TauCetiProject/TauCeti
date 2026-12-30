/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation.Product
public import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Composition of Weil–Deligne parameters with an algebraic representation of `∏ᵢ GL(Vᵢ)`

Let `(Vᵢ, rᵢ, Nᵢ)`, for `i : ι`, be a finite family of raw Weil–Deligne parameters over a field `E`
with the same degree homomorphism and the same `q`, and let `ρ : ∏ᵢ GL(Vᵢ) → GL(M)` be a
finite-dimensional algebraic representation with differential `dρ`. The **composite** is the
parameter

`ρ ∘ (r, N) = (M, ρ ∘ (rᵢ)ᵢ, dρ((Nᵢ)ᵢ))`.

Here `ρ` is a comodule `M` over the coordinate Hopf algebra of `∏ᵢ GLₙᵢ`, and `rᵢ(w)` and `Nᵢ` are
read as matrices in a basis of `Vᵢ`. The kernel of the composite contains the intersection of the
kernels of the `rᵢ`, so it is open; the relation `r(w) N r(w)⁻¹ = q ^ deg w • N` passes to the
composite because `ρ(g) dρ(X) ρ(g)⁻¹ = dρ(g X g⁻¹)`; and `dρ(N)` is nilpotent. Over a field of
characteristic zero the monodromy is determined by
`ρ(exp(tN₁), …, exp(tNₖ)) = exp(t dρ(N₁, …, Nₖ))`.

The composite is functorial in `ρ`, and functorial for isomorphisms of parameters: a family `g` of
isomorphisms induces the isomorphism `ρ(g)`. Composition is associative.
For a representation of one factor it is the composite with a representation of a single general
linear group, `TauCeti.GroupWeilDeligneParameter.algebraicComp` of
`TauCeti.GroupWeilDeligneParameter.ofLinear`.

## Main definitions

* `TauCeti.WeilDeligneParameter.algebraicCompPi`: the parameter `ρ ∘ (r, N)`.
* `TauCeti.WeilDeligneParameter.algebraicCompPiMap`: the morphism given by a morphism of algebraic
  representations.
* `TauCeti.WeilDeligneParameter.Iso.algebraicCompPi`: the isomorphism `ρ(g)` given by a family `g`
  of isomorphisms of parameters.

## Main results

* `TauCeti.WeilDeligneParameter.iInf_ker_r_le_ker_algebraicCompPi_r`: the kernel of the composite.
* `TauCeti.WeilDeligneParameter.finite_image_algebraicCompPi_r_ker`: composition preserves
  finiteness of the inertia images.
* `TauCeti.WeilDeligneParameter.exp_smul_algebraicCompPi_N`: the exponential of the monodromy.
* `TauCeti.WeilDeligneParameter.isFrobeniusSemisimple_algebraicCompPi`: composition preserves
  Frobenius semisimplicity.
* `TauCeti.WeilDeligneParameter.algebraicCompPi_corestrict_includeFactor`: representations of one
  factor.
* `TauCeti.WeilDeligneParameter.algebraicCompPi_algebraicCompPi`: associativity.
* `TauCeti.WeilDeligneParameter.algebraicCompPi_prod`, `.algebraicCompPi_tensor`,
  `.algebraicCompPi_dual`: composition with a direct sum, a tensor product or a dual of
  representations.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

noncomputable section

namespace TauCeti.WeilDeligneParameter

open GeneralLinear Comodule
open GroupWeilDeligneParameter (ofLinear ofLinear_algebraicComp_r ofLinear_algebraicComp_N)
open scoped TensorProduct

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] {ι : Type*} [Finite ι] {V V' V'' : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)] [∀ i, AddCommGroup (V' i)]
  [∀ i, Module E (V' i)] [∀ i, AddCommGroup (V'' i)] [∀ i, Module E (V'' i)]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {n : ι → ℕ}

section Composition

variable (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i))

omit [SeparatelyContinuousMul W] [Finite ι] in
private theorem matrixHom_eq_one_of_mem_iInf_ker {w : W} (hw : w ∈ ⨅ i, (D i).r.ker) :
    (fun i ↦ (D i).r.matrixHom (b i) w) = 1 :=
  funext fun i ↦ MonoidHom.mem_ker.1
    ((D i).ker_r_le_ker_matrixHom (b i) (Subgroup.mem_iInf.1 hw i))

variable (M : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebraPi E n) M]
  [FiniteDimensional E M]

/-- **The composite `ρ ∘ (r, N) = (M, ρ ∘ (rᵢ)ᵢ, dρ((Nᵢ)ᵢ))`** of a finite family of parameters
with an algebraic representation `ρ : ∏ᵢ GLₙᵢ → GL(M)`, given by a comodule `M` over the coordinate
Hopf algebra of the product. The Weil actions and the monodromies are read as matrices in the bases
`b i`. -/
def algebraicCompPi : WeilDeligneParameter E W M deg q where
  r := (matrixActionPi M).comp (MonoidHom.pi fun i ↦ (D i).r.matrixHom (b i))
  isOpen_ker := by
    have h : IsOpen ((⨅ i, (D i).r.ker : Subgroup W) : Set W) := by
      rw [Subgroup.coe_iInf]
      exact isOpen_iInter_of_finite fun i ↦ (D i).isOpen_ker
    refine Subgroup.isOpen_mono (fun w hw ↦ ?_) h
    exact (congrArg (matrixActionPi M) (matrixHom_eq_one_of_mem_iInf_ker D b hw)).trans (map_one _)
  N := matrixDifferentialPi M fun i ↦ LinearMap.toMatrix (b i) (b i) (D i).N
  isNilpotent_N := isNilpotent_matrixDifferentialPi M fun i ↦
    (D i).isNilpotent_N.map (LinearMap.toMatrixAlgEquiv (b i))
  conj_N w := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv,
      matrixActionPi_mul_matrixDifferentialPi_mul, ← map_smul]
    refine congrArg _ (funext fun i ↦ ?_)
    rw [MonoidHom.pi_apply, ← map_inv, Representation.coe_matrixHom,
      Representation.coe_matrixHom, ← LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_mul, (D i).conj_N, map_smul, Pi.smul_apply]

/-- An element `w` acts on the composite by `ρ((rᵢ(w))ᵢ)`. -/
@[simp]
theorem algebraicCompPi_r (w : W) :
    (algebraicCompPi D b M).r w = matrixActionPi M fun i ↦ (D i).r.matrixHom (b i) w :=
  (rfl)

/-- The monodromy of the composite is `dρ((Nᵢ)ᵢ)`. -/
@[simp]
theorem algebraicCompPi_N :
    (algebraicCompPi D b M).N =
      matrixDifferentialPi M fun i ↦ LinearMap.toMatrix (b i) (b i) (D i).N :=
  (rfl)

/-- The kernel of the Weil action of the composite contains the intersection of the kernels of the
given actions. -/
theorem iInf_ker_r_le_ker_algebraicCompPi_r :
    ⨅ i, (D i).r.ker ≤ (algebraicCompPi D b M).r.ker := fun w hw ↦ by
  rw [MonoidHom.mem_ker, algebraicCompPi_r, matrixHom_eq_one_of_mem_iInf_ker D b hw, map_one]

/-- The composite of a finite family of parameters with finite inertia images has finite inertia
image. -/
theorem finite_image_algebraicCompPi_r_ker
    (hI : ∀ i, ((D i).r '' (deg.ker : Set W)).Finite) :
    ((algebraicCompPi D b M).r '' (deg.ker : Set W)).Finite := by
  refine ((Set.Finite.pi' fun i ↦ (D i).finite_image_matrixHom_ker (b i) (hI i)).image
    (matrixActionPi M)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨_, fun i ↦ ⟨w, hw, rfl⟩, (algebraicCompPi_r D b M w).symm⟩

/-- **The monodromy of the composite through exponentials**:
`ρ(exp(tN₁), …, exp(tNₖ)) = exp(t dρ(N₁, …, Nₖ))` for every `t` in the coefficient field. -/
theorem exp_smul_algebraicCompPi_N [Algebra ℚ E] [∀ i, Module ℚ (V i)] [Module ℚ M] (t : E) :
    IsNilpotent.exp (t • (algebraicCompPi D b M).N) =
      matrixActionPi M fun i ↦ Units.map
        (LinearMap.toMatrixAlgEquiv (b i) : Module.End E (V i) →* Matrix (Fin (n i)) (Fin (n i)) E)
        (expSMulHom E (D i).isNilpotent_N (Multiplicative.ofAdd t)) := by
  have hN (i : ι) : IsNilpotent (LinearMap.toMatrix (b i) (b i) (D i).N) :=
    (D i).isNilpotent_N.map (LinearMap.toMatrixAlgEquiv (b i))
  rw [algebraicCompPi_N, ← matrixActionPi_expSMulHom M hN (isNilpotent_matrixDifferentialPi M hN)]
  refine congrArg (matrixActionPi M) (funext fun i ↦ Units.ext ?_)
  rw [LinearMap.coe_unitsMap_toMatrixAlgEquiv, coe_expSMulHom, coe_expSMulHom, toAdd_ofAdd,
    ← map_smul, ← LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    ← LinearMap.toMatrixAlgEquiv_eq_toMatrix, IsNilpotent.map_exp ((D i).isNilpotent_N.smul t)]

variable {D} in
/-- **Composition preserves Frobenius semisimplicity**, over a perfect field. -/
theorem isFrobeniusSemisimple_algebraicCompPi [PerfectField E]
    (h : ∀ i, (D i).IsFrobeniusSemisimple) : (algebraicCompPi D b M).IsFrobeniusSemisimple :=
  (isFrobeniusSemisimple_def _).2 fun w hw ↦ by
    rw [algebraicCompPi_r]
    refine isSemisimple_matrixActionPi M fun i ↦
      (LinearEquiv.isSemisimple_iff ((D i).r w) _ (b i).equivFun
        (LinearMap.ext fun v ↦ ?_)).1 ((h i).isSemisimple hw)
    rw [Representation.coe_matrixHom]
    exact (LinearMap.toMatrix_mulVec_repr (b i) (b i) ((D i).r w) v).symm

end Composition

section Functoriality

variable (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i))
  {M M' M'' : Type*} [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebraPi E n) M]
  [FiniteDimensional E M] [AddCommGroup M'] [Module E M']
  [Comodule E (coordinateHopfAlgebraPi E n) M'] [FiniteDimensional E M']
  [AddCommGroup M''] [Module E M''] [Comodule E (coordinateHopfAlgebraPi E n) M'']
  [FiniteDimensional E M'']

/-- **Composition is functorial in the algebraic representation**: a morphism of representations is
a morphism between the composites. -/
def algebraicCompPiMap (f : Comodule.Hom E (coordinateHopfAlgebraPi E n) M M') :
    Hom (algebraicCompPi D b M) (algebraicCompPi D b M') where
  toLinearMap := f.toLinearMap
  isIntertwining' w := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, algebraicCompPi_r, algebraicCompPi_r]
    exact f.map_matrixActionPi _ m
  comp_N := LinearMap.ext fun m ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, algebraicCompPi_N, algebraicCompPi_N]
    exact f.map_matrixDifferentialPi _ m

@[simp]
theorem algebraicCompPiMap_apply (f : Comodule.Hom E (coordinateHopfAlgebraPi E n) M M') (m : M) :
    algebraicCompPiMap D b f m = f m :=
  (rfl)

/-- The identity of a representation gives the identity of the composite. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem algebraicCompPiMap_id :
    algebraicCompPiMap D b
        (Comodule.Hom.id (R := E) (C := coordinateHopfAlgebraPi E n) (M := M)) = Hom.id _ :=
  Hom.ext (LinearMap.ext fun m ↦
    (Comodule.Hom.id_apply E (coordinateHopfAlgebraPi E n) M m).trans (Hom.id_apply m).symm)

/-- A composite of morphisms of representations gives the composite of the morphisms. -/
@[simp]
theorem algebraicCompPiMap_comp (g : Comodule.Hom E (coordinateHopfAlgebraPi E n) M' M'')
    (f : Comodule.Hom E (coordinateHopfAlgebraPi E n) M M') :
    algebraicCompPiMap D b (g.comp f) =
      (algebraicCompPiMap D b g).comp (algebraicCompPiMap D b f) :=
  Hom.ext (LinearMap.ext fun m ↦ by simp)

variable {D} {D' : ∀ i, WeilDeligneParameter E W (V' i) deg q} {b}
  (b' : ∀ i, Module.Basis (Fin (n i)) E (V' i))

variable (b M) in
/-- **A family `g` of isomorphisms of parameters induces the isomorphism `ρ(g)`** of the composites
with an algebraic representation `ρ`, where `g i` is read as a matrix in bases of the two spaces.
For the identities and two families of bases, this is the independence of the bases. -/
def Iso.algebraicCompPi (f : ∀ i, Iso (D i) (D' i)) :
    Iso (WeilDeligneParameter.algebraicCompPi D b M)
      (WeilDeligneParameter.algebraicCompPi D' b' M) :=
  Iso.ofBijective
    { toLinearMap := matrixActionPi M fun i ↦
        LinearEquiv.toMatrixGL (b i) (b' i) (f i).toLinearEquiv
      isIntertwining' w := by
        rw [algebraicCompPi_r, algebraicCompPi_r, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp, ← map_mul, ← map_mul]
        refine congrArg (matrixActionPi M) (funext fun i ↦ Units.ext ?_)
        rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul,
          Representation.coe_matrixHom, Representation.coe_matrixHom,
          LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq (b i) (b' i) ((f i).comp_r w)]
      comp_N := by
        rw [algebraicCompPi_N, algebraicCompPi_N, ← Module.End.mul_eq_comp,
          ← Module.End.mul_eq_comp]
        exact matrixActionPi_mul_matrixDifferentialPi_of_mul_eq M fun i ↦
          LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq (b i) (b' i) (f i).comp_N }
    ((Module.End.isUnit_iff _).1 ((Group.isUnit _).map (matrixActionPi M)))

variable (M) in
/-- The isomorphism of composites given by a family `g` of isomorphisms of parameters is `ρ(g)`. -/
@[simp]
theorem Iso.algebraicCompPi_apply (f : ∀ i, Iso (D i) (D' i)) (m : M) :
    Iso.algebraicCompPi b M b' f m =
      matrixActionPi M (fun i ↦ LinearEquiv.toMatrixGL (b i) (b' i) (f i).toLinearEquiv) m :=
  congrFun (Iso.coe_ofBijective _ _) m

variable (b M) in
/-- The identities of the parameters, read in one family of bases, induce the identity of the
composite. -/
@[simp]
theorem Iso.algebraicCompPi_refl :
    Iso.algebraicCompPi b M b (fun i ↦ Iso.refl (D i)) =
      Iso.refl (WeilDeligneParameter.algebraicCompPi D b M) := by
  ext1
  refine LinearEquiv.ext fun m ↦ ?_
  have h : (fun i ↦ LinearEquiv.toMatrixGL (b i) (b i) (Iso.refl (D i)).toLinearEquiv) = 1 :=
    funext fun i ↦ by simp
  rw [Iso.coe_toLinearEquiv, Iso.algebraicCompPi_apply, h, map_one]
  simp

variable {D'' : ∀ i, WeilDeligneParameter E W (V'' i) deg q}

variable (b M) in
/-- Composites of isomorphisms of parameters induce the composite of the isomorphisms. -/
theorem Iso.algebraicCompPi_trans (f : ∀ i, Iso (D i) (D' i)) (g : ∀ i, Iso (D' i) (D'' i))
    (b'' : ∀ i, Module.Basis (Fin (n i)) E (V'' i)) :
    Iso.algebraicCompPi b M b'' (fun i ↦ (f i).trans (g i)) =
      (Iso.algebraicCompPi b M b' f).trans (Iso.algebraicCompPi b' M b'' g) := by
  ext1
  refine LinearEquiv.ext fun m ↦ ?_
  have h : (fun i ↦ LinearEquiv.toMatrixGL (b i) (b'' i) ((f i).trans (g i)).toLinearEquiv) =
      (fun i ↦ LinearEquiv.toMatrixGL (b' i) (b'' i) (g i).toLinearEquiv) *
        fun i ↦ LinearEquiv.toMatrixGL (b i) (b' i) (f i).toLinearEquiv :=
    funext fun i ↦ by simp [LinearEquiv.toMatrixGL_trans (b i) (b' i) (b'' i)]
  rw [Iso.coe_toLinearEquiv, Iso.algebraicCompPi_apply, h, map_mul]
  simp

variable (b M) in
/-- The inverses of isomorphisms of parameters induce the inverse isomorphism. -/
@[simp]
theorem Iso.algebraicCompPi_symm (f : ∀ i, Iso (D i) (D' i)) :
    (Iso.algebraicCompPi b M b' f).symm = Iso.algebraicCompPi b' M b fun i ↦ (f i).symm := by
  rw [← (Iso.algebraicCompPi b M b' f).symm.trans_refl, ← Iso.algebraicCompPi_refl,
    ← funext fun i ↦ (f i).self_trans_symm, Iso.algebraicCompPi_trans b M b', ← Iso.trans_assoc,
    Iso.symm_trans_self, Iso.refl_trans]

end Functoriality

section Factor

variable (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i)) (i : ι) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E (coordinateHopfAlgebra E (n i)) M] [FiniteDimensional E M]

/-- **Composition with a representation of one factor** `GLₙᵢ` is the composite of the parameter at
`i` with this representation. -/
theorem algebraicCompPi_corestrict_includeFactor :
    letI : Comodule E (coordinateHopfAlgebraPi E n) M :=
      Corestrict (includeGLFactor E n i).hom.toCoalgHom
    algebraicCompPi D b M = (ofLinear (D i) (b i)).algebraicComp M := by
  let _ : Comodule E (coordinateHopfAlgebraPi E n) M :=
    Corestrict (includeGLFactor E n i).hom.toCoalgHom
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [algebraicCompPi_r, ofLinear_algebraicComp_r, matrixActionPi_corestrict_includeFactor]
  · rw [algebraicCompPi_N, ofLinear_algebraicComp_N, matrixDifferentialPi_corestrict_includeFactor]

end Factor

section Associativity

variable (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i)) {κ : Type*} [Finite κ] {M : κ → Type*}
  [∀ j, AddCommGroup (M j)] [∀ j, Module E (M j)]
  [∀ j, Comodule E (coordinateHopfAlgebraPi E n) (M j)] [∀ j, FiniteDimensional E (M j)]
  {m : κ → ℕ} (c : ∀ j, Module.Basis (Fin (m j)) E (M j)) (M' : Type*) [AddCommGroup M']
  [Module E M'] [Comodule E (coordinateHopfAlgebraPi E m) M'] [FiniteDimensional E M']

/-- **Composition is associative.** Composing with a family `∏ᵢ GLₙᵢ → GL(Mⱼ) ≅ GLₘⱼ` and then with
an algebraic representation of `∏ⱼ GLₘⱼ` is composing with the composite, the corestricted
comodule. -/
theorem algebraicCompPi_algebraicCompPi :
    letI : Comodule E (coordinateHopfAlgebraPi E n) M' :=
      Corestrict (coordinateHopfAlgebraPiDesc n c).hom.toCoalgHom
    algebraicCompPi (fun j ↦ algebraicCompPi D b (M j)) c M' = algebraicCompPi D b M' := by
  let _ : Comodule E (coordinateHopfAlgebraPi E n) M' :=
    Corestrict (coordinateHopfAlgebraPiDesc n c).hom.toCoalgHom
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [algebraicCompPi_r, algebraicCompPi_r, matrixActionPi_corestrict_desc c]
    refine congrArg _ (funext fun j ↦ Units.ext ?_)
    rw [Representation.coe_matrixHom, algebraicCompPi_r, LinearMap.coe_unitsMap_toMatrixAlgEquiv,
      MonoidHom.coe_toHomUnits]
  · rw [algebraicCompPi_N, algebraicCompPi_N, matrixDifferentialPi_corestrict_desc c]
    simp only [algebraicCompPi_N]

end Associativity

section Operations

variable (D : ∀ i, WeilDeligneParameter E W (V i) deg q)
  (b : ∀ i, Module.Basis (Fin (n i)) E (V i))
  (M M' : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebraPi E n) M]
  [FiniteDimensional E M] [AddCommGroup M'] [Module E M']
  [Comodule E (coordinateHopfAlgebraPi E n) M'] [FiniteDimensional E M']

/-- Composition with a direct sum of representations is the direct sum of the composites. -/
theorem algebraicCompPi_prod :
    letI : Comodule E (coordinateHopfAlgebraPi E n) (M × M') := Comodule.Prod
    algebraicCompPi D b (M × M') = (algebraicCompPi D b M).prod (algebraicCompPi D b M') :=
  WeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ by
      rw [prod_r, algebraicCompPi_r, matrixActionPi_prod, ← algebraicCompPi_r,
        ← algebraicCompPi_r, Representation.prod_apply])
    (by rw [prod_N, algebraicCompPi_N, algebraicCompPi_N, algebraicCompPi_N,
      matrixDifferentialPi_prod])

/-- Composition with a tensor product of representations is the tensor product of the composites. -/
theorem algebraicCompPi_tensor :
    letI : Comodule E (coordinateHopfAlgebraPi E n) (M ⊗[E] M') := Comodule.tensor _ _ _ _
    algebraicCompPi D b (M ⊗[E] M') = (algebraicCompPi D b M).tensor (algebraicCompPi D b M') :=
  WeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ by
      rw [tensor_r, algebraicCompPi_r, matrixActionPi_tensor, ← algebraicCompPi_r,
        ← algebraicCompPi_r, Representation.tprod_apply])
    (by rw [tensor_N, algebraicCompPi_N, algebraicCompPi_N, algebraicCompPi_N,
      matrixDifferentialPi_tensor])

/-- Composition with the dual of a representation is the dual of the composite. -/
theorem algebraicCompPi_dual :
    letI : Comodule E (coordinateHopfAlgebraPi E n) (Module.Dual E M) := Comodule.dual _ _ _
    algebraicCompPi D b (Module.Dual E M) = (algebraicCompPi D b M).dual :=
  WeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ by
      have h : (fun i ↦ (D i).r.matrixHom (b i) w)⁻¹ = fun i ↦ (D i).r.matrixHom (b i) w⁻¹ :=
        funext fun i ↦ (map_inv ((D i).r.matrixHom (b i)) w).symm
      rw [dual_r, algebraicCompPi_r, matrixActionPi_dual, h, ← algebraicCompPi_r,
        Representation.dual_apply, LinearMap.dualMap_def])
    (by rw [dual_N, algebraicCompPi_N, algebraicCompPi_N, matrixDifferentialPi_dual])

end Operations

end TauCeti.WeilDeligneParameter
