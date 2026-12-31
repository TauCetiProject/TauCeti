/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Center
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Ext between smooth characters

For smooth representations the two actions of the smooth centre on Ext agree by
`CategoryTheory.CatCenter.mk₀_app_comp` and `CategoryTheory.CatCenter.comp_mk₀_app`.
In particular `CategoryTheory.CatCenter.sub_smul_ext_eq_zero` applies to any two smooth
representations on which a smooth central endomorphism acts by scalars.

Each central group element gives such an endomorphism on character lines. Consequently two
smooth characters have vanishing Ext in every degree if their values differ by a unit at some
central element. For an abelian group over a field it suffices that they be distinct.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*,
  arXiv:1207.4224v2, §9.2.1, proof of Lemma 9.12, p. 91.
-/

public section

open CategoryTheory CategoryTheory.Abelian Representation

universe w u

namespace TauCeti

section Group

variable {A : Type u} [CommRing A] {G : Type*} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {χ : G →* Aˣ}

/-- A central element of the group algebra acts on a smooth character line by evaluation
at the character. -/
@[simp] theorem SmoothCenter.ofCenter_app_smoothRep (c : Subalgebra.center A (MonoidAlgebra A G))
    (hχ : IsSmoothCharacter χ) :
    (SmoothCenter.ofCenter c).app hχ.smoothRep =
      MonoidAlgebra.lift A A G ((Units.coeHom A).comp χ) c.val • 𝟙 hχ.smoothRep := by
  ext
  exact (ofCenter_app_hom_hom_apply c hχ.smoothRep 1).trans
    (asAlgebraHom_ofLinearCharacter_apply χ c.val 1)

/-- Two smooth characters of a group have vanishing Ext in every degree if their values at some
central element differ by a unit. -/
theorem IsSmoothCharacter.subsingleton_ext_of_isUnit_sub [HasExt.{w} (SmoothRep.{u} A G)]
    {ψ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (hψ : IsSmoothCharacter ψ) {t : G}
    (htc : t ∈ Subgroup.center G) (ht : IsUnit ((χ t : A) - (ψ t : A))) (n : ℕ) :
    Subsingleton (Ext.{w} hχ.smoothRep hψ.smoothRep n) := by
  let c : Subalgebra.center A (MonoidAlgebra A G) :=
    ⟨MonoidAlgebra.single t 1, Subalgebra.mem_center_iff.mpr fun f ↦
      (MonoidAlgebra.single_commute (fun s ↦ (Subgroup.mem_center_iff.1 htc s).symm)
        (fun _ ↦ Commute.one_left _) f).symm⟩
  apply (SmoothCenter.ofCenter c).subsingleton_ext_of_isUnit_sub _ _ ht n <;> simp [c]

end Group

namespace IsSmoothCharacter

variable {T : Type*} [CommGroup T] [TopologicalSpace T] [SeparatelyContinuousMul T]

/-- Over a field, distinct smooth characters of an abelian group have vanishing Ext. -/
theorem subsingleton_ext_of_ne {K : Type u} [Field K] [HasExt.{w} (SmoothRep.{u} K T)]
    {χ ψ : T →* Kˣ} (hχ : IsSmoothCharacter χ) (hψ : IsSmoothCharacter ψ)
    (hne : χ ≠ ψ) (n : ℕ) : Subsingleton (Ext.{w} hχ.smoothRep hψ.smoothRep n) := by
  obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp hne
  exact hχ.subsingleton_ext_of_isUnit_sub hψ (Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ t)
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (mt Units.ext ht))) n

end IsSmoothCharacter

end TauCeti
