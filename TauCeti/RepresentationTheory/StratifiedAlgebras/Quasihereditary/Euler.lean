/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.GlobalDimension
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Numerical
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.ArtinAlgebra
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.GrothendieckGroup
public import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.Orthogonality
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual
import TauCeti.RepresentationTheory.StratifiedAlgebras.Costandard.Standard.Hom
import TauCeti.RepresentationTheory.StratifiedAlgebras.Quasihereditary.GlobalDimension

/-!
# Euler pairing of standards and costandards

For a finite-dimensional quasihereditary algebra, pairing a virtual module with
the costandard at `j` reads its standard coordinate at `j`, weighted by the
dimension of the endomorphism algebra of the corresponding simple. In the split
case the costandard classes form the integral basis dual to the standard classes
for this pairing, with standards in the first argument.

We use `TauCeti.extEulerBilinear` on the exact Grothendieck group, the standard
basis of `HasDivisionStandardEnds.standardClassBasis` and the duality criterion
`Module.Basis.dualBases_of_toDual_eq`.
-/

public section

open CategoryTheory CategoryTheory.Abelian
open scoped ModuleCat.Algebra

namespace TauCeti.StratifiedAlgebras.IsQuasihereditary

universe t u v w

variable {A : Type u} [Ring A] {I : Type w} [PartialOrder I]
  (k : Type*) [Field k] [Algebra k A]

section Evaluation

variable {D : LabelledCovers.{u, v} A I} {E : I → ModuleCat.{v} A}
  {ι : ∀ i, D.L i ⟶ E i} [∀ i, Injective (E i)] [HasExt.{t} (ModuleCat.{v} A)]
  (h : IsQuasihereditary D) (hι : ∀ i, IsEssentialMono (ι i))

include h hι in
/-- The Euler characteristic of an admissible standard/costandard pair is zero
off the diagonal and the dimension of the simple endomorphism algebra on it. -/
theorem extEuler_standardQuotient_costandard (i j : I) [Decidable (i = j)]
    (ha : IsEulerAdmissible.{t} k (standardQuotient D.P i) (costandard E j)) :
    extEuler k ha = if i = j then (Module.finrank k (Module.End A (D.L j)) : ℤ) else 0 := by
  have hb : IsExtBoundedBy.{t} (standardQuotient D.P i) (costandard E j) 1 := by
    constructor
    rintro (_ | n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    · exact subsingleton_of_forall_eq 0 (h.ext_standardQuotient_costandard_eq_zero hι)
  rw [extEuler_eq k ha hb, truncatedExtEuler_succ, truncatedExtEuler_zero,
    (Ext.linearEquiv₀ (R := k) (X := standardQuotient D.P i) (Y := costandard E j)).finrank_eq]
  split
  next hij =>
    subst i
    have hd := ((isQuasihereditary_def D).mp h).2
    let e := (Linear.homCongr k (Iso.refl (standardQuotient D.P j))
      (hd.properCostandardIsoCostandard hι j).symm).trans
      (standardProperCostandardHomLinearEquiv (hι j) k)
    rw [e.finrank_eq, (ModuleCat.homLinearEquiv (S := k) (M := D.L j) (N := D.L j)).finrank_eq]
    simp
  next hij =>
    have := subsingleton_of_forall_eq 0 (hom_standardQuotient_costandard_eq_zero hι hij)
    simp [Module.finrank_zero_of_subsingleton]

end Evaluation

variable [Module.Finite k A] {D : LabelledCovers.{u, u} A I}

/-- Quasiheredity supplies Euler-admissibility for every pair of finite modules. -/
theorem isEulerAdmissibleOn_isFG (h : IsQuasihereditary D) :
    IsEulerAdmissibleOn.{u} k (ModuleCat.isFG A) (ModuleCat.isFG A) := by
  have := IsArtinianRing.of_finite k A
  exact isEulerAdmissibleOn_isFG_of_globalDimension_le h.globalDimension_le_two_mul_natCard_sub_two

variable (h : IsQuasihereditary D) {E : I → ModuleCat.{u} A} {ι : ∀ i, D.L i ⟶ E i}
  [∀ i, Injective (E i)] (hι : ∀ i, IsEssentialMono (ι i))

/-- The costandard at `j` extracts the weighted standard coordinate of any
virtual class, including classes of modules without a standard flag. -/
theorem extEulerPairing_costandard (x : ExactK0 (finiteModulesExactStructure A)) (j : I) :
    have := IsArtinianRing.of_finite k A
    have := (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (isFiniteLength_costandard k E j ((ModuleCat.isEssentialMono_iff _).mp (hι j)).2)).1
    extEulerPairing.{u} (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (h.isEulerAdmissibleOn_isFG k) (finiteModulesExactK0Equiv A x)
        (ExactK0.of (FGModuleCat.of A (costandard E j))) =
      ((isQuasihereditary_def D).mp h).2.standardClassBasis.repr x j *
        (Module.finrank k (Module.End A (D.L j)) : ℤ) := by
  classical
  intro hA hj
  let b := ((isQuasihereditary_def D).mp h).2.standardClassBasis
  let χ := extEulerBilinear.{u} (isExtensionClosed_finiteModules A)
    (isExtensionClosed_finiteModules A) (h.isEulerAdmissibleOn_isFG k)
  let c := ExactK0.of (E := (ExactStructure.abelian (ModuleCat.{u} A)).fullSubcategory _
    (isExtensionClosed_finiteModules A)) (FGModuleCat.of A (costandard E j))
  have he : (χ.flip c).comp (finiteModulesExactK0Equiv A).toIntLinearEquiv.toLinearMap =
      (Module.finrank k (Module.End A (D.L j)) : ℤ) • b.coord j := by
    refine b.ext fun i ↦ ?_
    rw [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
    simp [χ, b, c, h.extEuler_standardQuotient_costandard k hι]
  simpa [χ, c, b, mul_comm] using DFunLike.congr_fun he x

/-- For split simples, the costandard classes form an integral basis whose
coordinate functionals pair with the standard classes on the left. -/
theorem dualBases_costandard_of_surjective_algebraMap
    (hs : ∀ i, Function.Surjective (algebraMap k (Module.End A (D.L i)))) :
    have : ∀ i, IsNoetherian A (costandard E i) := fun i ↦
      (isFiniteLength_iff_isNoetherian_isArtinian.mp
        (isFiniteLength_costandard k E i ((ModuleCat.isEssentialMono_iff _).mp (hι i)).2)).1
    Module.DualBases (fun j ↦ ExactK0.of (FGModuleCat.of A (costandard E j))) fun i ↦
      extEulerBilinear.{u} (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (h.isEulerAdmissibleOn_isFG k)
        (ExactK0.of (FGModuleCat.of A (standardQuotient D.P i))) := by
  classical
  intro hfin
  have := D.finite
  have := IsArtinianRing.of_finite k A
  let b := D.simpleClassBasis.map (finiteModulesExactK0Equiv A).toIntLinearEquiv
  let f (i : I) := extEulerBilinear.{u} (isExtensionClosed_finiteModules A)
    (isExtensionClosed_finiteModules A) (h.isEulerAdmissibleOn_isFG k)
    (ExactK0.of (FGModuleCat.of A (standardQuotient D.P i)))
  -- Represent each Euler functional by a vector for the coordinate dot product.
  choose u hu using fun i ↦ b.toDualEquiv.surjective (f i)
  simp only [Module.Basis.toDualEquiv_apply, f] at hu
  rw [← funext hu]
  refine b.dualBases_of_toDual_eq fun i j ↦ ?_
  have hj := Module.finrank_of_bijective_algebraMap
    (R := k) (S := Module.End A (D.L j)) ⟨(algebraMap k _).injective, hs j⟩
  rw [hu]
  simp only [extEulerBilinear_apply, extEulerPairing_of_of]
  rw [h.extEuler_standardQuotient_costandard k hι i j, hj, Nat.cast_one]

end TauCeti.StratifiedAlgebras.IsQuasihereditary
