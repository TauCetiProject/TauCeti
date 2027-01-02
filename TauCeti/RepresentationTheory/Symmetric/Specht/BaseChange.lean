/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.BaseChange
public import TauCeti.RepresentationTheory.PermutationForm.ScalarExtension
public import TauCeti.RepresentationTheory.Symmetric.Specht.FormRadical

/-!
# Change of coefficients for Specht modules

For an algebra `R → S` of commutative rings, extending the coefficients of the Young permutation
module `M^μ_R → M^μ_S` sends the polytabloid `e_t` over `R` to the polytabloid `e_t` over `S`, so it
restricts to an `R`-linear map `S^μ_R → S^μ_S` of Specht modules, `TauCeti.spechtScalarMap`. It
commutes with the symmetric group, and it carries the standard basis of `S^μ_R` to the standard
basis of `S^μ_S`. Hence it exhibits `S^μ_S` as the base change `S ⊗[R] S^μ_R`, and

`S ⊗[R] S^μ_R ≅ S^μ_S`,   `1 ⊗ e_t ↦ e_t`,

is an equivalence of representations of the symmetric group (`TauCeti.baseChangeSpechtEquiv`),
over every commutative ring and without any flatness assumption. Taking `R = ℤ`, every Specht
module is obtained from the integral Specht lattice `S^μ_ℤ` by extending scalars; this is how
modular Specht modules are compared with reductions of integral lattices.

These identifications are compatible with the inclusions into the permutation modules, with the
identity and with composite extensions `R → S → T`, and the tabloid form of two vectors with
extended coefficients is the image of their tabloid form. In particular the Gram matrix of the
standard polytabloids over `S` is the image of the Gram matrix over `R`. Over every commutative ring
it is the image of the single integral matrix `G^μ` of pairings of standard polytabloids over `ℤ`,
and the rank of James's module `D^μ` is the rank of the image of `G^μ`.

## Main definitions

* `TauCeti.spechtScalarMap`: extension of coefficients `S^μ_R → S^μ_S`.
* `TauCeti.baseChangeSpechtEquiv`: the equivalence `S ⊗[R] S^μ_R ≅ S^μ_S` of representations.
* `TauCeti.baseChangeSpechtModuleEquiv`: the same for the Specht module of a partition of `n`, as
  representations of `Sₙ`.

## Main results

* `TauCeti.spechtScalarMap_polytabloid` and `TauCeti.spechtScalarMap_standardPolytabloidBasis`:
  the scalar map sends each polytabloid, and each standard basis vector, to the same one over `S`.
* `TauCeti.spechtScalarMap_toRepresentation`: the scalar map commutes with the symmetric group.
* `TauCeti.isBaseChange_spechtScalarMap`: the scalar map exhibits `S^μ_S` as `S ⊗[R] S^μ_R`.
* `TauCeti.baseChangeSpechtEquiv_one_tmul_polytabloid`: the equivalence sends `1 ⊗ e_t` to `e_t`.
* `TauCeti.coe_baseChangeSpechtEquiv`: the equivalence is compatible with the inclusions of the
  Specht modules into the permutation modules.
* `TauCeti.spechtScalarMap_self`, `TauCeti.spechtScalarMap_spechtScalarMap`,
  `TauCeti.baseChangeSpechtEquiv_self` and `TauCeti.baseChangeSpechtEquiv_cancelBaseChange`:
  compatibility with the identity and with composite extensions.
* `TauCeti.tabloidForm_spechtScalarMap`: the scalar map carries the tabloid form to the tabloid
  form.
* `TauCeti.map_spechtGramMatrix`: the Gram matrix of the standard polytabloids commutes with
  extension of coefficients.
* `TauCeti.baseChangeSpechtModuleEquiv_one_tmul_spechtModuleStandardBasis` and
  `TauCeti.spechtModuleForm_spechtScalarMap`: the partition-level equivalence sends `1 ⊗ e_T` to
  `e_T`, and the form on the Specht module commutes with extension of coefficients.
* `TauCeti.finrank_jamesModule_eq_rank_map_int`: the rank of `D^μ` is the rank of the reduced
  integral Gram matrix.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 8, where
  the standard basis of the Specht module is shown to be defined over `ℤ`, so that the Specht
  modules over a field are the reductions of the integral one, with the reduced integral Gram
  matrix.
-/

public section

namespace TauCeti

open YoungTableau
open scoped TensorProduct

section ScalarMap

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (μ : YoungDiagram)

/-- Extending the coefficients of a vector of the Specht module over `R` along `R → S` gives a
vector of the Specht module over `S`: a combination of polytabloids becomes the combination of the
same polytabloids with extended coefficients. -/
theorem monoidAlgebraScalarMap_mem_spechtSubrepresentation
    {v : (permutationModule (R := R) (shapePartition μ)).V}
    (hv : v ∈ (spechtSubrepresentation (R := R) μ).toSubmodule) :
    monoidAlgebraScalarMap R S _ v ∈ (spechtSubrepresentation (R := S) μ).toSubmodule := by
  rw [spechtSubrepresentation_toSubmodule] at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨t, rfl⟩ := h
    rw [monoidAlgebraScalarMap_polytabloid]
    exact polytabloid_mem_spechtSubrepresentation t
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa only [map_add] using Submodule.add_mem _ h₁ h₂
  | smul r _ _ h =>
    rw [map_smul, ← algebraMap_smul S r]
    exact Submodule.smul_mem _ _ h

/-- **Extension of coefficients of Specht modules** `S^μ_R → S^μ_S` along an algebra `R → S`: the
restriction of the coefficient map `M^μ_R → M^μ_S` of the Young permutation modules. -/
noncomputable def spechtScalarMap :
    (spechtSubrepresentation (R := R) μ).toSubmodule →ₗ[R]
      (spechtSubrepresentation (R := S) μ).toSubmodule :=
  ((monoidAlgebraScalarMap R S _).comp
    (spechtSubrepresentation (R := R) μ).toSubmodule.subtype).codRestrict
      ((spechtSubrepresentation (R := S) μ).toSubmodule.restrictScalars R)
      fun v => monoidAlgebraScalarMap_mem_spechtSubrepresentation R S μ v.property

/-- The scalar map of Specht modules is the restriction of the coefficient map of the ambient
permutation modules. -/
@[simp]
theorem coe_spechtScalarMap (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only (spechtScalarMap R S μ v : (permutationModule (R := S) (shapePartition μ)).V)) =
      monoidAlgebraScalarMap R S _ (v : (permutationModule (R := R) (shapePartition μ)).V) :=
  (rfl)

/-- The scalar map sends the polytabloid `e_t` over `R` to the polytabloid `e_t` over `S`. -/
@[simp]
theorem spechtScalarMap_polytabloid (t : YoungTableau μ) :
    (dsimp% only
        (spechtScalarMap R S μ
          ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩)) =
      ⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ :=
  Subtype.ext <| by
    rw [coe_spechtScalarMap]
    exact monoidAlgebraScalarMap_polytabloid t

/-- The scalar map sends the standard basis of the Specht module over `R` to the standard basis of
the Specht module over `S`. -/
@[simp]
theorem spechtScalarMap_standardPolytabloidBasis (T : StandardYoungTableau μ) :
    (dsimp% only (spechtScalarMap R S μ (standardPolytabloidBasis (R := R) μ T))) =
      standardPolytabloidBasis (R := S) μ T :=
  Subtype.ext <| by
    rw [coe_spechtScalarMap, coe_standardPolytabloidBasis, coe_standardPolytabloidBasis,
      monoidAlgebraScalarMap_polytabloid]

/-- The scalar map of Specht modules commutes with the symmetric group. -/
@[simp]
theorem spechtScalarMap_toRepresentation (σ : Equiv.Perm (Fin μ.card))
    (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only
        (spechtScalarMap R S μ ((spechtSubrepresentation (R := R) μ).toRepresentation σ v))) =
      (spechtSubrepresentation (R := S) μ).toRepresentation σ (spechtScalarMap R S μ v) :=
  Subtype.ext <| by
    rw [coe_spechtScalarMap, Subrepresentation.coe_toRepresentation_apply,
      Subrepresentation.coe_toRepresentation_apply, coe_spechtScalarMap]
    exact monoidAlgebraScalarMap_ofMulAction S σ _

/-- **The tabloid form commutes with extension of coefficients** of Specht modules: the form of two
vectors with extended coefficients is the image of their form over `R`. -/
theorem tabloidForm_spechtScalarMap (v w : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only (tabloidForm (R := S) (shapePartition μ) (spechtScalarMap R S μ v)
        (spechtScalarMap R S μ w))) =
      algebraMap R S (tabloidForm (R := R) (shapePartition μ) v w) := by
  rw [coe_spechtScalarMap, coe_spechtScalarMap]
  exact permutationForm_monoidAlgebraScalarMap S _ _

/-- Extending coefficients along the identity of `R` is the identity of the Specht module. -/
@[simp]
theorem spechtScalarMap_self (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only (spechtScalarMap R R μ v)) = v :=
  Subtype.ext <| by rw [coe_spechtScalarMap, monoidAlgebraScalarMap_self]

/-- **Extension of coefficients of Specht modules is transitive**: extending along `R → S` and then
along `S → T` is extending along `R → T`. -/
@[simp]
theorem spechtScalarMap_spechtScalarMap (T : Type*) [CommRing T] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only (spechtScalarMap S T μ (spechtScalarMap R S μ v))) = spechtScalarMap R T μ v :=
  Subtype.ext <| by
    rw [coe_spechtScalarMap, coe_spechtScalarMap, coe_spechtScalarMap,
      monoidAlgebraScalarMap_monoidAlgebraScalarMap]

end ScalarMap

/-! ### The Specht module over `S` as a base change -/

section BaseChange

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (μ : YoungDiagram)

/-- **The Specht module commutes with extension of scalars.** The scalar map
`TauCeti.spechtScalarMap` exhibits `S^μ_S` as the base change `S ⊗[R] S^μ_R`, because it carries
the standard basis to the standard basis. No flatness assumption is needed. -/
theorem isBaseChange_spechtScalarMap : IsBaseChange S (spechtScalarMap R S μ) := by
  classical
  refine (IsBaseChange.iff_of_equiv_comm (standardPolytabloidBasis (R := R) μ).repr.symm
    ((standardPolytabloidBasis (R := S) μ).repr.symm)
    (Finsupp.lhom_ext fun T r => ?_)).mp
      ((IsBaseChange.linearMap R S).finsuppPow (StandardYoungTableau μ))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_symm_single,
    LinearMap.map_smul, spechtScalarMap_standardPolytabloidBasis, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, Algebra.linearMap_apply, LinearEquiv.restrictScalars_apply,
    algebraMap_smul]

/-- **The Specht module over `S` is the scalar extension of the Specht module over `R`**:
`S ⊗[R] S^μ_R ≅ S^μ_S`, `a ⊗ v ↦ a • v`, as representations of the symmetric group, for every
algebra `R → S` of commutative rings. -/
noncomputable def baseChangeSpechtEquiv :
    (Representation.baseChange S (spechtSubrepresentation (R := R) μ).toRepresentation).Equiv
      (spechtSubrepresentation (R := S) μ).toRepresentation :=
  .mk (isBaseChange_spechtScalarMap R S μ).equiv fun σ ↦ by
    ext v : 3
    simp [Representation.baseChange_apply]

/-- The equivalence `TauCeti.baseChangeSpechtEquiv` extends coefficients and multiplies by the
scalar. -/
@[simp]
theorem baseChangeSpechtEquiv_tmul (a : S) (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only (baseChangeSpechtEquiv R S μ (a ⊗ₜ[R] v))) = a • spechtScalarMap R S μ v :=
  (isBaseChange_spechtScalarMap R S μ).equiv_tmul a v

/-- The equivalence `TauCeti.baseChangeSpechtEquiv` sends `1 ⊗ e_t` to `e_t`. -/
theorem baseChangeSpechtEquiv_one_tmul_polytabloid (t : YoungTableau μ) :
    baseChangeSpechtEquiv R S μ
        ((1 : S) ⊗ₜ[R] ⟨polytabloid (R := R) t, polytabloid_mem_spechtSubrepresentation t⟩) =
      ⟨polytabloid (R := S) t, polytabloid_mem_spechtSubrepresentation t⟩ := by
  rw [baseChangeSpechtEquiv_tmul, one_smul, spechtScalarMap_polytabloid]

/-- The inverse of `TauCeti.baseChangeSpechtEquiv` on the vectors with coefficients extended from
`R`, which span its source over `S`. -/
@[simp]
theorem baseChangeSpechtEquiv_symm_spechtScalarMap
    (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only ((baseChangeSpechtEquiv R S μ).symm (spechtScalarMap R S μ v))) = 1 ⊗ₜ[R] v :=
  (isBaseChange_spechtScalarMap R S μ).equiv_symm_apply v

/-- **The equivalence `S ⊗[R] S^μ_R ≅ S^μ_S` is compatible with the tabloid inclusions**: followed
by the inclusion `S^μ_S ⊆ M^μ_S`, it is the base change of the inclusion `S^μ_R ⊆ M^μ_R` followed
by the identification `S ⊗[R] M^μ_R ≅ M^μ_S` of the permutation representations
(`TauCeti.baseChangeOfMulActionEquiv`). -/
theorem coe_baseChangeSpechtEquiv
    (x : S ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule) :
    (dsimp% only
        (baseChangeSpechtEquiv R S μ x : (permutationModule (R := S) (shapePartition μ)).V)) =
      baseChangeOfMulActionEquiv R S (Equiv.Perm (Fin μ.card)) _
        ((spechtSubrepresentation (R := R) μ).toSubmodule.subtype.baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [baseChangeSpechtEquiv_tmul, LinearMap.baseChange_tmul, baseChangeOfMulActionEquiv_tmul,
      Submodule.coe_smul, coe_spechtScalarMap, Submodule.subtype_apply]
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

/-- The equivalence `R ⊗[R] S^μ_R ≅ S^μ_R` along the identity of `R` is multiplication, Mathlib's
`TensorProduct.lid`. -/
theorem baseChangeSpechtEquiv_self (x : R ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule) :
    baseChangeSpechtEquiv R R μ x = TensorProduct.lid R _ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rw [baseChangeSpechtEquiv_tmul, spechtScalarMap_self, TensorProduct.lid_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The equivalences `S ⊗[R] S^μ_R ≅ S^μ_S` are compatible with composite extensions**
`R → S → T`: extending from `R` to `S` and then from `S` to `T` is extending from `R` to `T`, after
the identification `T ⊗[S] (S ⊗[R] S^μ_R) ≅ T ⊗[R] S^μ_R` (Mathlib's
`TensorProduct.AlgebraTensorModule.cancelBaseChange`). -/
theorem baseChangeSpechtEquiv_cancelBaseChange (T : Type*) [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T]
    (x : T ⊗[S] (S ⊗[R] (spechtSubrepresentation (R := R) μ).toSubmodule)) :
    baseChangeSpechtEquiv R T μ (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T _ x) =
      baseChangeSpechtEquiv S T μ
        (LinearMap.baseChange T (baseChangeSpechtEquiv R S μ).toLinearEquiv.toLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t y =>
    induction y using TensorProduct.inductionOn with
    | tmul a v =>
      -- Both sides extend the coefficients of `v` from `R` to `T` and multiply by `a` and `t`.
      simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul,
        Representation.IntertwiningMap.toLinearMap_apply,
        Representation.Equiv.coe_toIntertwiningMap, baseChangeSpechtEquiv_tmul, map_smul,
        spechtScalarMap_spechtScalarMap]
      -- What remains is the scalar tower identity `(a • t) • w = t • a • w`.
      rw [smul_assoc, smul_comm]
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

end BaseChange

/-! ### Gram matrices -/

section Gram

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (μ : YoungDiagram)

/-- **The Gram matrix of the standard polytabloids commutes with extension of coefficients**: the
matrix `TauCeti.spechtGramMatrix` of pairings `⟨e_U, e_V⟩` of standard polytabloids over `S` is the
image of the matrix of pairings over `R`. For `R = ℤ`, the Gram matrix over every commutative ring
is the image of the single integral Gram matrix `G^μ`. -/
@[simp]
theorem map_spechtGramMatrix :
    (spechtGramMatrix R μ).map (algebraMap R S) = spechtGramMatrix S μ :=
  Matrix.ext fun U V => by
    simp only [Matrix.map_apply, spechtGramMatrix_apply, ← permutationForm_monoidAlgebraScalarMap,
      monoidAlgebraScalarMap_polytabloid]

end Gram

/-! ### Partitions of `n` -/

section Partition

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} (μ : n.Partition)

/-- **The Specht module `S^μ` of a partition `μ` of `n` commutes with extension of scalars**:
`S ⊗[R] S^μ_R ≅ S^μ_S`, `a ⊗ v ↦ a • v`, as representations of `Sₙ`, for every algebra `R → S` of
commutative rings. -/
noncomputable def baseChangeSpechtModuleEquiv :
    (Representation.baseChange S (spechtModule (R := R) μ).ρ).Equiv (spechtModule (R := S) μ).ρ :=
  .mk (isBaseChange_spechtScalarMap R S (YoungDiagram.ofPartition μ)).equiv fun σ ↦ by
    ext v : 3
    simp [Representation.baseChange_apply]

/-- The equivalence `TauCeti.baseChangeSpechtModuleEquiv` for a partition `μ` is the equivalence
`TauCeti.baseChangeSpechtEquiv` for its Young diagram. -/
theorem baseChangeSpechtModuleEquiv_apply (x : S ⊗[R] spechtModule (R := R) μ) :
    baseChangeSpechtModuleEquiv R S μ x =
      baseChangeSpechtEquiv R S (YoungDiagram.ofPartition μ) x :=
  (rfl)

-- Not a `simp` lemma: `simp` does not match this left-hand side, stated plainly or through
-- `dsimp%`, against the same term. The source `S ⊗[R] S^μ_R` is built on the `FGModuleCat` carrier
-- of `spechtModule μ`. The lemma is used with `rw`.
/-- The equivalence `TauCeti.baseChangeSpechtModuleEquiv` extends coefficients and multiplies by
the scalar. -/
theorem baseChangeSpechtModuleEquiv_tmul (a : S) (v : spechtModule (R := R) μ) :
    baseChangeSpechtModuleEquiv R S μ (a ⊗ₜ[R] v) =
      a • spechtScalarMap R S (YoungDiagram.ofPartition μ) v :=
  (isBaseChange_spechtScalarMap R S (YoungDiagram.ofPartition μ)).equiv_tmul a v

/-- The equivalence `TauCeti.baseChangeSpechtModuleEquiv` sends `1 ⊗ e_T` to `e_T` for every
vector `e_T` of the standard basis. -/
theorem baseChangeSpechtModuleEquiv_one_tmul_spechtModuleStandardBasis
    (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    baseChangeSpechtModuleEquiv R S μ ((1 : S) ⊗ₜ[R] spechtModuleStandardBasis (R := R) μ T) =
      spechtModuleStandardBasis (R := S) μ T := by
  rw [baseChangeSpechtModuleEquiv_tmul, one_smul]
  exact Subtype.ext <|
    (congrArg (monoidAlgebraScalarMap R S _) (coe_spechtModuleStandardBasis (R := R) μ T)).trans <|
      (monoidAlgebraScalarMap_polytabloid T.toTableau).trans
        (coe_spechtModuleStandardBasis (R := S) μ T).symm

/-- The inverse of `TauCeti.baseChangeSpechtModuleEquiv` on the vectors with coefficients extended
from `R`, which span its source over `S`. -/
theorem baseChangeSpechtModuleEquiv_symm_spechtScalarMap (v : spechtModule (R := R) μ) :
    (baseChangeSpechtModuleEquiv R S μ).symm (spechtScalarMap R S (YoungDiagram.ofPartition μ) v) =
      1 ⊗ₜ[R] v :=
  (isBaseChange_spechtScalarMap R S (YoungDiagram.ofPartition μ)).equiv_symm_apply v

/-- **The form on the Specht module commutes with extension of coefficients**: the form of two
vectors with extended coefficients is the image of their form over `R`. -/
theorem spechtModuleForm_spechtScalarMap (v w : spechtModule (R := R) μ) :
    spechtModuleForm (R := S) μ (spechtScalarMap R S (YoungDiagram.ofPartition μ) v)
        (spechtScalarMap R S (YoungDiagram.ofPartition μ) w) =
      algebraMap R S (spechtModuleForm μ v w) := by
  rw [spechtModuleForm_apply, spechtModuleForm_apply]
  exact tabloidForm_spechtScalarMap R S _ v w

variable {R} in
/-- **The rank of James's module `D^μ` is the rank of the reduced integral Gram matrix**: over every
commutative ring `R`, the rank of `D^μ` is the rank of the image in `R` of the integral matrix
`G^μ` of pairings of standard polytabloids. -/
theorem finrank_jamesModule_eq_rank_map_int :
    Module.finrank R (jamesModule (R := R) μ) =
      ((spechtGramMatrix ℤ (YoungDiagram.ofPartition μ)).map (algebraMap ℤ R)).rank := by
  rw [finrank_jamesModule, map_spechtGramMatrix]

end Partition

end TauCeti
