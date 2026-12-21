/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.BaseChange.AbsoluteSimplicity

/-!
# An irreducible representation over the centre of its endomorphism algebra

Let `ρ` be an irreducible representation of a monoid `G` over a field `k`. By Schur's lemma its
endomorphism algebra `End_G(ρ)`, here the `k[G]`-linear endomorphisms of `ρ.asModule`, is a
division algebra, so its centre `Z(End_G(ρ))` is a field extension of `k`
(`Representation.IsIrreducible.isField_endCenter`). This field acts on `ρ.asModule` by
evaluation, commuting with `G`, so `ρ` is also a representation over `Z(End_G(ρ))`
(`Representation.toEndCenter`), and it is still irreducible there
(`Representation.IsIrreducible.isSimpleOrder_subrepresentation_toEndCenter`).

When `End_G(ρ)` is commutative it is the field `Z(End_G(ρ))` itself, and every equivariant
endomorphism of `ρ.toEndCenter` is a scalar of that field
(`Representation.algebraMap_intertwiningMap_toEndCenter_surjective`). Then `ρ` is absolutely
irreducible over `End_G(ρ)`: it stays irreducible after extension of scalars from `End_G(ρ)` to
every field (`Representation.IsIrreducible.isIrreducible_baseChange_toEndCenter`). No finiteness
of `ρ` is needed. This applies to the irreducible admissible smooth representations of a
`p`-adic group over a finite field, whose endomorphism algebra is a finite field.

The field `Z(End_G(ρ))` is the subalgebra `Subalgebra.center k (Module.End k[G] ρ.asModule)`, with
its commutative ring and `k`-algebra structures; its field structure exists only once `ρ` is
irreducible, so it is provided by a theorem, not an instance.

## Main definitions

* `Representation.toEndCenter`: `ρ` as a representation over the centre of its endomorphism
  algebra.

## Main results

* `Representation.IsIrreducible.isField_endCenter`: for irreducible `ρ`, the centre of the
  endomorphism algebra is a field.
* `Representation.IsIrreducible.isSimpleOrder_subrepresentation_toEndCenter`: `ρ` is irreducible
  over the centre of its endomorphism algebra.
* `Representation.algebraMap_intertwiningMap_toEndCenter_surjective`: if the endomorphism algebra
  is commutative, the equivariant endomorphisms of `ρ.toEndCenter` are its scalars.
* `Representation.IsIrreducible.isIrreducible_baseChange_toEndCenter`: if the endomorphism algebra
  is commutative, `ρ` is absolutely irreducible over it.

## References

* N. Jacobson, *Basic Algebra II*, second edition, W. H. Freeman (1989), §7.7.
* P. Colmez, G. Dospinescu and W. Nizioł, *Factorisation de la cohomologie étale p-adique de la
  tour de Drinfeld*, Forum of Mathematics, Pi 11 (2023), e16, Lemme 1.7 and its proof, p. 12.
-/

public section

open scoped MonoidAlgebra

namespace Representation

section CommSemiring

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- The representation `ρ` over the centre `Z(End_G(ρ))` of its endomorphism algebra, which acts
on `ρ.asModule` by evaluation: `g` acts by `MonoidAlgebra.of k G g`, which is `ρ g`. -/
noncomputable def toEndCenter :
    Representation (Subalgebra.center k (Module.End k[G] ρ.asModule)) G ρ.asModule where
  toFun g :=
    { toFun v := MonoidAlgebra.of k G g • v
      map_add' := smul_add _
      map_smul' c v := ((c : Module.End k[G] ρ.asModule).map_smul _ v).symm }
  map_one' := LinearMap.ext fun v ↦ by
    simp only [map_one, one_smul, LinearMap.coe_mk, AddHom.coe_mk, one_apply_eq_self]
  map_mul' g h := LinearMap.ext fun v ↦ by
    simp only [map_mul, mul_smul, LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]

@[simp]
theorem toEndCenter_apply (g : G) (v : ρ.asModule) :
    ρ.toEndCenter g v = MonoidAlgebra.of k G g • v := (rfl)

/-- `ρ.toEndCenter` has the same operators as `ρ`, read through `ρ.asModuleEquiv`. -/
theorem asModuleEquiv_toEndCenter_apply (g : G) (v : ρ.asModule) :
    ρ.asModuleEquiv (ρ.toEndCenter g v) = ρ g (ρ.asModuleEquiv v) := by
  rw [toEndCenter_apply, asModuleEquiv_map_smul, asAlgebraHom_of]

variable {ρ}

/-- The elements of `k[G]` act on `ρ.asModule` through `k`-linear combinations of the operators
`ρ.toEndCenter g`, so a `Z(End_G(ρ))`-submodule stable under these operators is stable under
`k[G]`. -/
private theorem smul_mem_of_toEndCenter_mem
    (p : Submodule (Subalgebra.center k (Module.End k[G] ρ.asModule)) ρ.asModule)
    (hp : ∀ g, ∀ v ∈ p, ρ.toEndCenter g v ∈ p) (a : k[G]) {v : ρ.asModule} (hv : v ∈ p) :
    a • v ∈ p := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa [add_smul] using p.add_mem ha hb
  | single g c =>
    rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, ← MonoidAlgebra.of_apply,
      smul_assoc, ← algebraMap_smul (Subalgebra.center k (Module.End k[G] ρ.asModule))]
    exact p.smul_mem _ (hp g v hv)

/-- **Scalar commutant over the centre.** If the endomorphism algebra `End_G(ρ)` is commutative,
every equivariant endomorphism of `ρ` over `Z(End_G(ρ))` is a scalar from `Z(End_G(ρ))`. -/
theorem algebraMap_intertwiningMap_toEndCenter_surjective
    (hcomm : ∀ f g : Module.End k[G] ρ.asModule, Commute f g) :
    Function.Surjective (algebraMap (Subalgebra.center k (Module.End k[G] ρ.asModule))
      (IntertwiningMap ρ.toEndCenter ρ.toEndCenter)) := by
  intro f
  -- `f` commutes with the action of `k[G]`, spanned over `k` by the operators of `ρ.toEndCenter`.
  have hf (a : k[G]) (v : ρ.asModule) : f (a • v) = a • f v := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [add_smul, ha, hb]
    | single g c =>
      rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, ← MonoidAlgebra.of_apply,
        smul_assoc, smul_assoc,
        ← algebraMap_smul (Subalgebra.center k (Module.End k[G] ρ.asModule)) c,
        ← algebraMap_smul (Subalgebra.center k (Module.End k[G] ρ.asModule)) c, map_smul,
        ← toEndCenter_apply, ← toEndCenter_apply, IntertwiningMap.isIntertwining]
  let φ : Module.End k[G] ρ.asModule := { toFun := f, map_add' := map_add f, map_smul' := hf }
  refine ⟨⟨φ, Subalgebra.mem_center_iff.2 fun ψ ↦ (hcomm ψ φ).eq⟩, ?_⟩
  ext v
  simp [φ, Subalgebra.smul_def]

end CommSemiring

section Field

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- **The Schur field.** The centre of the endomorphism algebra of an irreducible representation
is a field. -/
theorem IsIrreducible.isField_endCenter [ρ.IsIrreducible] :
    IsField (Subalgebra.center k (Module.End k[G] ρ.asModule)) :=
  Field.toIsField (Subring.center (Module.End k[G] ρ.asModule))

/-- An irreducible representation is irreducible over the centre of its endomorphism algebra:
its subrepresentations over `Z(End_G(ρ))` are `k[G]`-submodules. This is
`ρ.toEndCenter.IsIrreducible` for the field structure of
`Representation.IsIrreducible.isField_endCenter`. -/
theorem IsIrreducible.isSimpleOrder_subrepresentation_toEndCenter [ρ.IsIrreducible] :
    IsSimpleOrder (Subrepresentation ρ.toEndCenter) := by
  have : Nontrivial ρ.asModule := (inferInstance : ρ.IsIrreducible).nontrivial
  refine ⟨fun W ↦ ?_⟩
  let N : Submodule k[G] ρ.asModule :=
    { carrier := W
      add_mem' := W.toSubmodule.add_mem
      zero_mem' := W.toSubmodule.zero_mem
      smul_mem' a v hv := smul_mem_of_toEndCenter_mem W.toSubmodule
        (fun g _ hv ↦ W.apply_mem_toSubmodule g hv) a hv }
  refine (IsSimpleOrder.eq_bot_or_eq_top N).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
  · refine Subrepresentation.toSubmodule_injective (Submodule.ext fun v ↦ ?_)
    simpa [N] using congrArg (v ∈ ·) h

/-- **Absolute irreducibility over the endomorphism field.** Let `ρ` be an irreducible
representation, of any dimension, whose endomorphism algebra `End_G(ρ)` is commutative, hence a
field. Then `ρ`, as a representation over `Z(End_G(ρ)) = End_G(ρ)`, stays irreducible after
extension of scalars to every field `L`. -/
theorem IsIrreducible.isIrreducible_baseChange_toEndCenter [ρ.IsIrreducible]
    (hcomm : ∀ f g : Module.End k[G] ρ.asModule, Commute f g) (L : Type*) [Field L]
    [Algebra (Subalgebra.center k (Module.End k[G] ρ.asModule)) L] :
    (baseChange L ρ.toEndCenter).IsIrreducible := by
  -- The field structure of the centre, compatible with its ring structure.
  let : Field (Subalgebra.center k (Module.End k[G] ρ.asModule)) := isField_endCenter.toField
  exact IsIrreducible.isIrreducible_baseChange_of_algebraMap_intertwiningMap_surjective
    isSimpleOrder_subrepresentation_toEndCenter
    (algebraMap_intertwiningMap_toEndCenter_surjective hcomm)

end Field

end Representation
