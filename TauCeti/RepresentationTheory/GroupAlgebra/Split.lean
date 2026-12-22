/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Irreducible.Absolute
public import TauCeti.RingTheory.Semisimple.Wedderburn.Split
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RingTheory.Semisimple.CentralCharacter
import TauCeti.RepresentationTheory.Simple.OfModule
import Mathlib.RepresentationTheory.Maschke

/-!
# Split group algebras and scalar Schur

For a finite group whose order is invertible in the coefficient field, scalar Schur
means that every simple finite-dimensional representation has a one-dimensional
endomorphism space. This condition can be checked on the simple left ideals of the
group algebra, and it yields a product decomposition into full matrix algebras over
the coefficient field.

The representation and module conditions are compared using the native group-algebra
module of a representation. Conversely, a simple left ideal gives a finite-dimensional
representation; shrinking its carrier permits independent universes for the group
and the field. Maschke supplies semisimplicity independently of scalar Schur.

These results do not require algebraic closure or characteristic zero. They separate
the splitting condition from the invertibility of the group order.
The converse recovers scalar Schur from any split presentation, so the two conditions are equivalent
when the group order is invertible. Without that hypothesis, scalar Schur still gives a
one-dimensional endomorphism space for every simple module of the group algebra
(`TauCeti.finrank_end_eq_one_of_scalarSchur`, with converse
`TauCeti.scalarSchur_of_finrank_end_eq_one`) and of any quotient algebra of it
(`TauCeti.finrank_end_eq_one_of_scalarSchur_of_surjective`); so every irreducible
finite-dimensional representation is absolutely irreducible
(`Representation.IsIrreducible.isAbsolutelyIrreducible_of_scalarSchur`), and the centre of `k[G]`
acts on an irreducible representation through a `k`-algebra homomorphism `Z(k[G]) → k`
(`Representation.IsIrreducible.exists_algHom_asAlgebraHom_eq_algebraMap`). In particular it still
presents `k[G] / rad k[G]` as a product of full matrix algebras over `k`
(`TauCeti.nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur`).

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §§12–13.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and
  Associative Algebras*, §25.
-/

public section

namespace TauCeti

open CategoryTheory
open scoped MonoidAlgebra

universe u v

variable (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]

variable {k G} in
/-- **Scalar Schur for simple modules.** If every simple finite-dimensional representation of
`G` over `k` has a one-dimensional endomorphism space, then so does every simple `k[G]`-module,
as a module over the group algebra. No finite-dimensionality hypothesis on the module is needed. -/
theorem finrank_end_eq_one_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1)
    (M : Type*) [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
    [IsSimpleModule k[G] M] :
    Module.finrank k (Module.End k[G] M) = 1 := by
  have : Module.Finite k M := Module.Finite.trans k[G] M
  obtain ⟨V, _, ⟨e⟩⟩ := FDRep.exists_simple_nonempty_asModule_linearEquiv (k := k) (G := G) M
  calc
    Module.finrank k (Module.End k[G] M) =
        Module.finrank k (Module.End k[G] (_root_.Representation.asModule V.ρ)) :=
      (e.symm.conjAlgEquiv k).toLinearEquiv.finrank_eq
    _ = Module.finrank k (V ⟶ V) := (FDRep.finrank_end_eq_finrank_moduleEnd V).symm
    _ = 1 := hk V inferInstance

omit [Finite G] in
variable {k G} in
/-- **Scalar Schur from simple modules**, the converse of
`TauCeti.finrank_end_eq_one_of_scalarSchur`: if every simple `k[G]`-module whose carrier lies in
the universe of `k` has a one-dimensional endomorphism space, then so does every simple
finite-dimensional representation of `G` over `k`. -/
theorem scalarSchur_of_finrank_end_eq_one
    (h : ∀ (M : Type u) [AddCommGroup M] [Module k[G] M] [Module k M] [IsScalarTower k k[G] M]
      [IsSimpleModule k[G] M], Module.finrank k (Module.End k[G] M) = 1) :
    ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1 := by
  intro V _
  have : IsSimpleModule k[G] (_root_.Representation.asModule V.ρ) :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule V.ρ).1
      ((FDRep.simple_iff_isIrreducible V).1 inferInstance)
  rw [FDRep.finrank_end_eq_finrank_moduleEnd]
  exact h _

variable {k G} in
/-- **Irreducible representations over a splitting field are absolutely irreducible**: if every
simple finite-dimensional representation of `G` over `k` has a one-dimensional endomorphism space,
then every irreducible representation of `G` over `k` is absolutely irreducible. -/
theorem _root_.Representation.IsIrreducible.isAbsolutelyIrreducible_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : _root_.Representation k G V} (hρ : ρ.IsIrreducible) :
    ρ.IsAbsolutelyIrreducible := by
  have : IsSimpleModule k[G] ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).1 hρ
  have : Module.Finite k ρ.asModule := Module.Finite.trans k[G] _
  have : FiniteDimensional k V := .of_surjective ρ.asModuleEquiv.toLinearMap
    ρ.asModuleEquiv.surjective
  exact hρ.isAbsolutelyIrreducible_of_finrank_end_eq_one
    (finrank_end_eq_one_of_scalarSchur hk ρ.asModule)

variable {k G} in
/-- **The central character over a splitting field.** If every simple finite-dimensional
representation of `G` over `k` has a one-dimensional endomorphism space, a central element of `k[G]`
acts on an irreducible representation by a scalar, given by a `k`-algebra homomorphism
`Z(k[G]) → k`. -/
theorem _root_.Representation.IsIrreducible.exists_algHom_asAlgebraHom_eq_algebraMap
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {V : Type*} [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible) :
    ∃ ψ : Subalgebra.center k k[G] →ₐ[k] k,
      ∀ z : Subalgebra.center k k[G],
        ρ.asAlgebraHom (z : k[G]) = algebraMap k (Module.End k V) (ψ z) := by
  have hc := bijective_algebraMap_center_of_bijective
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1
      (finrank_end_eq_one_of_scalarSchur hk ρ.asModule))
  refine ⟨centralCharacterOfBijectiveAlgebraMap k k[G] ρ.asModule hc,
    fun z ↦ LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨m, rfl⟩ := ρ.asModuleEquiv.surjective v
  rw [← Representation.asModuleEquiv_map_smul,
    smul_eq_centralCharacterOfBijectiveAlgebraMap_smul k k[G] ρ.asModule hc, map_smul,
    Module.algebraMap_end_apply]

variable {k G} in
/-- **Simple modules of a quotient of `k[G]` over a splitting field.** If every simple
finite-dimensional representation of `G` over `k` has a one-dimensional endomorphism space, and
`φ : k[G] → A` is a surjective `k`-algebra homomorphism, then every simple `A`-module has a
one-dimensional space of `A`-linear endomorphisms. -/
theorem finrank_end_eq_one_of_scalarSchur_of_surjective
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {A : Type*} [Ring A]
    [Algebra k A] (φ : k[G] →ₐ[k] A) (hφ : Function.Surjective φ) (M : Type*)
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] [IsSimpleModule A M] :
    Module.finrank k (Module.End A M) = 1 := by
  -- `M` as a `k[G]`-module along `φ`, with `x • m = φ x • m`.
  let _ : Module k[G] M := Module.compHom M φ.toRingHom
  have hsmul (x : k[G]) (m : M) : x • m = φ x • m := rfl
  have : IsScalarTower k k[G] M :=
    ⟨fun c x m ↦ by rw [hsmul, hsmul, map_smul, smul_assoc]⟩
  have : RingHomSurjective φ.toRingHom := ⟨hφ⟩
  let l : M →ₛₗ[φ.toRingHom] M := { AddMonoidHom.id M with map_smul' := hsmul }
  have : IsSimpleModule k[G] M :=
    (l.isSimpleModule_iff_of_bijective Function.bijective_id).2 inferInstance
  -- `A`-linear and `k[G]`-linear endomorphisms of `M` agree.
  let e : Module.End A M ≃ₗ[k] Module.End k[G] M :=
    { toFun f := { f.toAddMonoidHom with map_smul' x m := by simp [hsmul] }
      invFun f := { f.toAddMonoidHom with
        map_smul' a m := by
          obtain ⟨x, rfl⟩ := hφ a
          simpa [hsmul] using f.map_smul x m }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [e.finrank_eq]
  exact finrank_end_eq_one_of_scalarSchur hk M

variable {k G} in
/-- **The radical quotient over a splitting field.** If every simple finite-dimensional
representation of `G` over `k` has a one-dimensional endomorphism space, then
`k[G] / rad k[G]` is a product of full matrix algebras over `k`. No hypothesis on the
characteristic of `k` is needed. -/
theorem nonempty_splitWedderburnAlgebraPresentation_quotient_jacobson_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    Nonempty (SplitWedderburnAlgebraPresentation k (k[G] ⧸ Ring.jacobson k[G])) := by
  have := IsArtinianRing.of_finite k k[G]
  exact IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_of_finrank_end_eq_one k _
    fun S _ ↦ finrank_end_eq_one_of_scalarSchur_of_surjective hk (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _) S

/-- Scalar Schur for finite-dimensional representations is equivalent to the
one-dimensionality of the endomorphism algebras of simple left ideals of the group
algebra, when the group order is invertible in the coefficient field. -/
theorem forall_finrank_end_eq_one_iff_forall_ideal_finrank_end_eq_one
    (hG : IsUnit (Nat.card G : k)) :
    (∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) ↔
      ∀ S : Ideal k[G], IsSimpleModule k[G] S →
        Module.finrank k (Module.End k[G] S) = 1 := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  constructor
  · exact fun h S _ => finrank_end_eq_one_of_scalarSchur h S
  · intro h V hV
    have : Simple V := hV
    obtain ⟨S, ⟨e⟩⟩ :=
      _root_.IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule k[G]
        (_root_.Representation.asModule V.ρ)
    have : IsSimpleModule k[G] S := .congr e.symm
    calc
      Module.finrank k (V ⟶ V) =
          Module.finrank k (Module.End k[G] (_root_.Representation.asModule V.ρ)) :=
        FDRep.finrank_end_eq_finrank_moduleEnd V
      _ = Module.finrank k (Module.End k[G] S) := (e.conjAlgEquiv k).toLinearEquiv.finrank_eq
      _ = 1 := h S inferInstance

/-- A finite group algebra is a product of full matrix algebras over the coefficient
field if its order is invertible and every simple finite-dimensional representation
has only scalar endomorphisms. The matrix blocks all have positive size. -/
theorem nonempty_splitWedderburnAlgebraPresentation_of_scalarSchur
    (hG : IsUnit (Nat.card G : k))
    (hSplitG : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) :
    Nonempty (SplitWedderburnAlgebraPresentation k k[G]) := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  exact IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_of_finrank_end_eq_one k k[G]
    ((forall_finrank_end_eq_one_iff_forall_ideal_finrank_end_eq_one k G hG).mp hSplitG)

/-- A finite group algebra is split if and only if every simple finite-dimensional
representation has a one-dimensional endomorphism space, provided that the group
order is invertible in the coefficient field. No algebraic closure or
characteristic-zero hypothesis is needed. -/
theorem nonempty_splitWedderburnAlgebraPresentation_iff_scalarSchur
    (hG : IsUnit (Nat.card G : k)) :
    Nonempty (SplitWedderburnAlgebraPresentation k k[G]) ↔
      ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1 := by
  have : NeZero (Nat.card G : k) := ⟨hG.ne_zero⟩
  exact (IsSemisimpleRing.nonempty_splitWedderburnAlgebraPresentation_iff_finrank_end_eq_one
    k k[G]).trans
      (forall_finrank_end_eq_one_iff_forall_ideal_finrank_end_eq_one k G hG).symm

end TauCeti
