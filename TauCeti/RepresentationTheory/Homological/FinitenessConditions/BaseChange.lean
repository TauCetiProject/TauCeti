/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.FinitenessConditions.Basic
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.ScalarExtension
import TauCeti.Algebra.Module.FiniteFreeResolution.IsBaseChange
import TauCeti.Algebra.Module.PseudoCoherent.IsBaseChange
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Change of coefficients for the finiteness types of a group

Let `G` be a group and `R → R'` a homomorphism of commutative rings. If `G` is of type `FP_n`
(`FP`, `FL`) over `R`, then it is of that type over `R'`.

A resolution of the trivial module `R` by finitely generated free `R[G]`-modules consists of free
`R`-modules, and ends in the free `R`-module `R`. Its kernels are therefore flat over `R`, so
tensoring with `R'` over `R` keeps it exact; and `R' ⊗[R] R[G]ᵏ = R'[G]ᵏ`, `R' ⊗[R] R = R'`. This
is `TauCeti.Huber.IsPseudoCoherentOver.of_isBaseChange`, `TauCeti.Module.IsFPD.of_isBaseChange`
and `TauCeti.Module.HasFiniteFreeResolution.of_isBaseChange` for `A = R[G]` and `B = R'[G]`. No
flatness of `R'` over `R` is needed.

## Main results

* `TauCeti.IsOfTypeFPn.baseChange`: a group of type `FP_n` over `R` is of type `FP_n` over `R'`.
* `TauCeti.IsOfTypeFP.baseChange`: a group of type `FP` over `R` is of type `FP` over `R'`.
* `TauCeti.IsOfTypeFL.baseChange`: a group of type `FL` over `R` is of type `FL` over `R'`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter VIII, §5.
-/

public section

open MonoidAlgebra TensorProduct

namespace TauCeti

universe u

variable {R G : Type u} [CommRing R] [Group G] {n : ℕ∞} (R' : Type u) [CommRing R'] [Algebra R R']

/-- The trivial module `R'` is the base change `R' ⊗[R] R` of the trivial module `R`. -/
private noncomputable def trivialBaseChangeEquiv :
    R' ⊗[R] (Representation.trivial R G R).asModule ≃ₗ[R']
      (Representation.trivial R' G R').asModule :=
  AlgebraTensorModule.congr (.refl R' R') (Representation.trivial R G R).asModuleEquiv ≪≫ₗ
    AlgebraTensorModule.rid R R' R' ≪≫ₗ (Representation.trivial R' G R').asModuleEquiv.symm

/-- The identification `R' ⊗[R] R ≃ R'` of trivial modules is compatible with `R[G] → R'[G]`. -/
private theorem trivialBaseChangeEquiv_one_tmul_smul (a : MonoidAlgebra R G)
    (x : (Representation.trivial R G R).asModule) :
    trivialBaseChangeEquiv R' (1 ⊗ₜ (a • x)) =
      mapAlgHom G (Algebra.ofId R R') a • trivialBaseChangeEquiv R' (1 ⊗ₜ x) := by
  apply (Representation.trivial R' G R').asModuleEquiv.injective
  have : augmentation R' G (mapAlgHom G (Algebra.ofId R R') a) =
      algebraMap R R' (augmentation R G a) :=
    augmentation_mapRingHom (R := R) (K := G) (algebraMap R R') a
  simp [trivialBaseChangeEquiv, Representation.trivial_asModule_smul, this, smul_tmul',
    Algebra.smul_def, mul_comm]

/-- **Change of coefficients for type `FP_n`.** For a homomorphism of commutative rings `R → R'`,
a group of type `FP_n` over `R` is of type `FP_n` over `R'` (Brown, *Cohomology of Groups*,
VIII.5). -/
theorem IsOfTypeFPn.baseChange (h : IsOfTypeFPn R G n) : IsOfTypeFPn R' G n :=
  have : Module.Flat R (Representation.trivial R G R).asModule :=
    .of_linearEquiv (Representation.trivial R G R).asModuleEquiv
  (isOfTypeFPn_iff R' G n).mpr <| ((isOfTypeFPn_iff R G n).mp h).of_isBaseChange
    (mapAlgHom G (Algebra.ofId R R')) (isBaseChange_mapAlgHom_ofId R R' G)
    (trivialBaseChangeEquiv R') (trivialBaseChangeEquiv_one_tmul_smul R')

/-- **Change of coefficients for type `FP`.** For a homomorphism of commutative rings `R → R'`, a
group of type `FP` over `R` is of type `FP` over `R'` (Brown, *Cohomology of Groups*, VIII.5). -/
theorem IsOfTypeFP.baseChange (h : IsOfTypeFP R G) : IsOfTypeFP R' G :=
  have : Module.Flat R (Representation.trivial R G R).asModule :=
    .of_linearEquiv (Representation.trivial R G R).asModuleEquiv
  have ⟨m, hm⟩ := (isOfTypeFP_iff R G).mp h
  (isOfTypeFP_iff R' G).mpr ⟨m, hm.of_isBaseChange (mapAlgHom G (Algebra.ofId R R'))
    (isBaseChange_mapAlgHom_ofId R R' G) (trivialBaseChangeEquiv R')
    (trivialBaseChangeEquiv_one_tmul_smul R')⟩

/-- **Change of coefficients for type `FL`.** For a homomorphism of commutative rings `R → R'`, a
group of type `FL` over `R` is of type `FL` over `R'` (Brown, *Cohomology of Groups*, VIII.5). -/
theorem IsOfTypeFL.baseChange (h : IsOfTypeFL R G) : IsOfTypeFL R' G :=
  have : Module.Flat R (Representation.trivial R G R).asModule :=
    .of_linearEquiv (Representation.trivial R G R).asModuleEquiv
  (isOfTypeFL_iff R' G).mpr <| ((isOfTypeFL_iff R G).mp h).of_isBaseChange
    (mapAlgHom G (Algebra.ofId R R')) (isBaseChange_mapAlgHom_ofId R R' G)
    (trivialBaseChangeEquiv R') (trivialBaseChangeEquiv_one_tmul_smul R')

end TauCeti
