/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.Functoriality
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

/-!
# Group actions on the symmetric, exterior and tensor algebras

A representation `ρ` of a group `G` on a module `M` extends to actions of `G` by algebra
automorphisms on the symmetric algebra `Sym(M)`, the exterior algebra `Λ(M)` and the tensor
algebra `T(M)`: the element `g` acts by the automorphism induced by the linear map `ρ g` on the
generators, with inverse the automorphism induced by `ρ g⁻¹`. These are the monoid homomorphisms
`Representation.symmetricAlgebraAut`, `Representation.exteriorAlgebraAut` and
`Representation.tensorAlgebraAut`. On `Sym(M)` the automorphism attached to `g` is the map of the
induced representation `Representation.symmetricAlgebra`.

For a finite-dimensional representation `V : FDRep k G` the resulting actions are instances, which
define Mathlib's skew monoid algebras `SkewMonoidAlgebra (SymmetricAlgebra k V) G`,
`SkewMonoidAlgebra (ExteriorAlgebra k V) G` and `SkewMonoidAlgebra (TensorAlgebra k V) G`, written
`Sym(V) ⋊ G`, `Λ(V) ⋊ G` and `T(V) ⋊ G`, with multiplication
`single g a * single h b = single (g * h) (a * g • b)`. The instance on `Sym(V)` is the bundled
action `Representation.symmetricAlgebraMulSemiringAction`. Each action commutes with scalars of
`k`, so these skew group algebras are `k`-algebras; with the scalar instances
`SkewMonoidAlgebra.smulCommClass_self` and `SkewMonoidAlgebra.isScalarTower_self_of_isScalarTower`,
every corner of them is a `k`-algebra (`IsIdempotentElem.Corner.instAlgebra`).

For a finite subgroup of `SL₂(ℂ)` acting on `V = ℂ²`, suitable corners of `Sym(V) ⋊ G` and
`Λ(V) ⋊ G` are the preprojective and zigzag algebras of its McKay graph, and quotients of
`T(V) ⋊ G` give the deformed preprojective algebras.

## Main definitions

* `Representation.symmetricAlgebraAut`, `Representation.exteriorAlgebraAut`,
  `Representation.tensorAlgebraAut`: the extensions of `ρ` to algebra automorphisms.
* `FDRep.symmetricAlgebraAction`, `FDRep.exteriorAlgebraAction`, `FDRep.tensorAlgebraAction`: the
  corresponding actions of `G` on `Sym(V)`, `Λ(V)` and `T(V)` for `V : FDRep k G`.

## Main results

* `Representation.symmetricAlgebraAut_ι`, `Representation.exteriorAlgebraAut_ι`,
  `Representation.tensorAlgebraAut_ι`: on degree one the extension of `ρ g` is `ρ g`.
* `Representation.toLinearMap_symmetricAlgebraAut`: as a linear map, the automorphism of `Sym(M)`
  attached to `g` is the action of `g` in the induced representation.
* `FDRep.symmetricAlgebraAction_smul`, `FDRep.exteriorAlgebraAction_smul`,
  `FDRep.tensorAlgebraAction_smul`: `g • p` is the automorphism attached to `g` applied to `p`.
* `FDRep.symmetricAlgebraAction_smulCommClass`, `FDRep.exteriorAlgebraAction_smulCommClass`,
  `FDRep.tensorAlgebraAction_smulCommClass`: the actions commute with scalars, so that the skew
  group algebras are `k`-algebras.

## References

* W. Crawley-Boevey and M. P. Holland, *Noncommutative deformations of Kleinian singularities*,
  Duke Math. J. **92** (1998), 605–635, §1.
* R. S. Huerfano and M. Khovanov, *A category for the adjoint representation*, J. Algebra **246**
  (2001), 514–542, §6.2.
-/

public section

namespace Representation

variable {R G M : Type*} [Group G]

section CommSemiring

variable [CommSemiring R] [AddCommMonoid M] [Module R M] (ρ : Representation R G M)

/-- The action of `G` on the symmetric algebra `Sym(M)` by algebra automorphisms extending `ρ`:
the element `g` acts by the automorphism induced by `ρ g`, with inverse the one induced by
`ρ g⁻¹`. -/
noncomputable def symmetricAlgebraAut :
    G →* (SymmetricAlgebra R M ≃ₐ[R] SymmetricAlgebra R M) where
  toFun g := AlgEquiv.ofAlgHom (SymmetricAlgebra.map R (ρ g)) (SymmetricAlgebra.map R (ρ g⁻¹))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun m ↦ by simp)
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun m ↦ by simp)
  map_one' := AlgEquiv.coe_toAlgHom_injective <| SymmetricAlgebra.algHom_ext <|
    LinearMap.ext fun m ↦ by simp
  map_mul' g h := AlgEquiv.coe_toAlgHom_injective <| SymmetricAlgebra.algHom_ext <|
    LinearMap.ext fun m ↦ by simp

/-- The automorphism of `Sym(M)` attached to `g` is the algebra map induced by `ρ g`. -/
@[simp]
theorem symmetricAlgebraAut_apply (g : G) (p : SymmetricAlgebra R M) :
    ρ.symmetricAlgebraAut g p = SymmetricAlgebra.map R (ρ g) p :=
  (rfl)

/-- As a linear map, the automorphism of `Sym(M)` attached to `g` is the action of `g` in the
induced representation `Representation.symmetricAlgebra`. -/
@[simp]
theorem toLinearMap_symmetricAlgebraAut (g : G) :
    (ρ.symmetricAlgebraAut g).toLinearMap = ρ.symmetricAlgebra g :=
  LinearMap.ext fun p ↦ by simp

/-- On degree one, the automorphism of `Sym(M)` attached to `g` is `ρ g`. -/
theorem symmetricAlgebraAut_ι (g : G) (m : M) :
    ρ.symmetricAlgebraAut g (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R M (ρ g m) := by
  simp

/-- The inverse of the automorphism of `Sym(M)` attached to `g` is the one attached to `g⁻¹`. -/
@[simp]
theorem symm_symmetricAlgebraAut (g : G) :
    (ρ.symmetricAlgebraAut g).symm = ρ.symmetricAlgebraAut g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

/-- The action of `G` on the tensor algebra `T(M)` by algebra automorphisms extending `ρ`: the
element `g` acts by the automorphism induced by `ρ g`, with inverse the one induced by `ρ g⁻¹`. -/
noncomputable def tensorAlgebraAut : G →* (TensorAlgebra R M ≃ₐ[R] TensorAlgebra R M) where
  toFun g := AlgEquiv.ofAlgHom (TensorAlgebra.map R (ρ g)) (TensorAlgebra.map R (ρ g⁻¹))
    (TensorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp)
    (TensorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp)
  map_one' := AlgEquiv.coe_toAlgHom_injective <| TensorAlgebra.hom_ext <|
    LinearMap.ext fun m ↦ by simp
  map_mul' g h := AlgEquiv.coe_toAlgHom_injective <| TensorAlgebra.hom_ext <|
    LinearMap.ext fun m ↦ by simp

/-- The automorphism of `T(M)` attached to `g` is the algebra map induced by `ρ g`. -/
@[simp]
theorem tensorAlgebraAut_apply (g : G) (p : TensorAlgebra R M) :
    ρ.tensorAlgebraAut g p = TensorAlgebra.map R (ρ g) p :=
  (rfl)

/-- On degree one, the automorphism of `T(M)` attached to `g` is `ρ g`. -/
theorem tensorAlgebraAut_ι (g : G) (m : M) :
    ρ.tensorAlgebraAut g (TensorAlgebra.ι R m) = TensorAlgebra.ι R (ρ g m) := by
  simp

/-- The inverse of the automorphism of `T(M)` attached to `g` is the one attached to `g⁻¹`. -/
@[simp]
theorem symm_tensorAlgebraAut (g : G) :
    (ρ.tensorAlgebraAut g).symm = ρ.tensorAlgebraAut g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

end CommSemiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R G M)

/-- The action of `G` on the exterior algebra `Λ(M)` by algebra automorphisms extending `ρ`: the
element `g` acts by the automorphism induced by `ρ g`, with inverse the one induced by `ρ g⁻¹`. -/
noncomputable def exteriorAlgebraAut : G →* (ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M) where
  toFun g := AlgEquiv.ofAlgHom (ExteriorAlgebra.map (ρ g)) (ExteriorAlgebra.map (ρ g⁻¹))
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp)
    (ExteriorAlgebra.hom_ext <| LinearMap.ext fun m ↦ by simp)
  map_one' := AlgEquiv.coe_toAlgHom_injective <| ExteriorAlgebra.hom_ext <|
    LinearMap.ext fun m ↦ by simp
  map_mul' g h := AlgEquiv.coe_toAlgHom_injective <| ExteriorAlgebra.hom_ext <|
    LinearMap.ext fun m ↦ by simp

/-- The automorphism of `Λ(M)` attached to `g` is the algebra map induced by `ρ g`. -/
@[simp]
theorem exteriorAlgebraAut_apply (g : G) (p : ExteriorAlgebra R M) :
    ρ.exteriorAlgebraAut g p = ExteriorAlgebra.map (ρ g) p :=
  (rfl)

/-- On degree one, the automorphism of `Λ(M)` attached to `g` is `ρ g`. -/
theorem exteriorAlgebraAut_ι (g : G) (m : M) :
    ρ.exteriorAlgebraAut g (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (ρ g m) := by
  simp

/-- The inverse of the automorphism of `Λ(M)` attached to `g` is the one attached to `g⁻¹`. -/
@[simp]
theorem symm_exteriorAlgebraAut (g : G) :
    (ρ.exteriorAlgebraAut g).symm = ρ.exteriorAlgebraAut g⁻¹ := by
  rw [map_inv, AlgEquiv.aut_inv]

end CommRing

end Representation

namespace FDRep

open Representation

variable {k G : Type*} [Field k] [Group G] (V : FDRep k G)

/-- `G` acts on `Sym(V)` by the algebra automorphisms `symmetricAlgebraAut V.ρ`; this is the action
defining the skew group algebra `Sym(V) ⋊ G = SkewMonoidAlgebra (SymmetricAlgebra k V) G`. It is
the bundled form `Representation.symmetricAlgebraMulSemiringAction` of the induced
representation. -/
noncomputable instance symmetricAlgebraAction : MulSemiringAction G (SymmetricAlgebra k V) :=
  symmetricAlgebraMulSemiringAction V.ρ

/-- `g` acts on `Sym(V)` by the automorphism `symmetricAlgebraAut V.ρ g`. -/
@[simp]
theorem symmetricAlgebraAction_smul (g : G) (p : SymmetricAlgebra k V) :
    g • p = symmetricAlgebraAut V.ρ g p := by
  rw [symmetricAlgebraAut_apply, ← symmetricAlgebra_apply]
  exact symmetricAlgebraMulSemiringAction_smul V.ρ g p

/-- The action of `G` on `Sym(V)` commutes with scalars, which makes `Sym(V) ⋊ G` a
`k`-algebra. -/
instance symmetricAlgebraAction_smulCommClass : SMulCommClass G k (SymmetricAlgebra k V) :=
  smulCommClass_symmetricAlgebraMulSemiringAction V.ρ

/-- `G` acts on `Λ(V)` by the algebra automorphisms `exteriorAlgebraAut V.ρ`; this is the action
defining the skew group algebra `Λ(V) ⋊ G = SkewMonoidAlgebra (ExteriorAlgebra k V) G`. -/
noncomputable instance exteriorAlgebraAction : MulSemiringAction G (ExteriorAlgebra k V) :=
  MulSemiringAction.compHom (ExteriorAlgebra k V) (exteriorAlgebraAut V.ρ)

/-- `g` acts on `Λ(V)` by the automorphism `exteriorAlgebraAut V.ρ g`. -/
@[simp]
theorem exteriorAlgebraAction_smul (g : G) (p : ExteriorAlgebra k V) :
    g • p = exteriorAlgebraAut V.ρ g p :=
  (rfl)

/-- The action of `G` on `Λ(V)` commutes with scalars, which makes `Λ(V) ⋊ G` a `k`-algebra. -/
instance exteriorAlgebraAction_smulCommClass : SMulCommClass G k (ExteriorAlgebra k V) :=
  ⟨fun g c p ↦ by simp only [exteriorAlgebraAction_smul, map_smul]⟩

/-- `G` acts on `T(V)` by the algebra automorphisms `tensorAlgebraAut V.ρ`; this is the action
defining the skew group algebra `T(V) ⋊ G = SkewMonoidAlgebra (TensorAlgebra k V) G`. -/
noncomputable instance tensorAlgebraAction : MulSemiringAction G (TensorAlgebra k V) :=
  MulSemiringAction.compHom (TensorAlgebra k V) (tensorAlgebraAut V.ρ)

/-- `g` acts on `T(V)` by the automorphism `tensorAlgebraAut V.ρ g`. -/
@[simp]
theorem tensorAlgebraAction_smul (g : G) (p : TensorAlgebra k V) :
    g • p = tensorAlgebraAut V.ρ g p :=
  (rfl)

/-- The action of `G` on `T(V)` commutes with scalars, which makes `T(V) ⋊ G` a `k`-algebra. -/
instance tensorAlgebraAction_smulCommClass : SMulCommClass G k (TensorAlgebra k V) :=
  ⟨fun g c p ↦ by simp only [tensorAlgebraAction_smul, map_smul]⟩

end FDRep
