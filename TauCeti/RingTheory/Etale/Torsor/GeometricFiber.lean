/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
public import TauCeti.RingTheory.Etale.Torsor.Basic
import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.Etale.Torsor.Descent
import TauCeti.RingTheory.Etale.Torsor.GaloisMap
import TauCeti.RingTheory.TotallySplit

/-!
# Geometric fiber criterion for finite étale torsors

A finite étale algebra over a field is a torsor under a finite group precisely when its fibre
over a separably closed extension is nonempty and the right action on the fibre is simply
transitive. The action on points is precomposition with the action on the algebra.

* `AlgHom.comp_toAlgHom_bijective_of_isFiniteEtaleTorsor` identifies the fibre of a torsor with
  the group using any point with values in a domain. It uses the Galois isomorphism,
  `AlgHom.sigmaEquivPi`, and `AlgHom.exists_eq_comp_piEvalAlgHom`.
* `TauCeti.Algebra.IsFiniteEtaleTorsor.nonempty_algHom`: a torsor has a point with values in every
  ring without nonsplit finite étale covers, by `TauCeti.IsFiniteEtaleSplit.nonempty_algHom`.
* `TauCeti.Algebra.isFiniteEtaleTorsor_iff_exists_bijective_comp_toAlgHom` recognizes a torsor
  from this orbit map. It uses `TauCeti.Algebra.IsFiniteEtaleTorsor.nonempty_algHom` to obtain a
  point, `TauCeti.Algebra.IsFiniteSplit.tensorProductEquivPi` to split the algebra, and
  `TauCeti.Algebra.IsFiniteEtaleTorsor.of_baseChange_algEquiv_pi` to descend the torsor.

The fibre criterion is the geometric description of Galois algebras in Merkurjev–Scavia,
*Galois representations modulo p that do not lift modulo p²*, §1.2.
-/

public section

open scoped TensorProduct

namespace AlgHom

open TauCeti.Algebra (IsFiniteEtaleTorsor)
open TauCeti.Algebra.IsFiniteEtaleTorsor (galoisMap galoisMap_tmul)

variable {G R A D : Type*}
variable [Group G] [_root_.Finite G] [CommRing R] [CommRing A] [Algebra R A]
  [MulSemiringAction G A] [SMulCommClass G R A] [CommSemiring D] [Algebra R D]
  [Nontrivial D] [NoZeroDivisors D]

/-- Given a point `x : A →ₐ[R] D` of a finite étale torsor with values in a domain, every
`D`-valued point is obtained by precomposing `x` with a unique group element. -/
theorem comp_toAlgHom_bijective_of_isFiniteEtaleTorsor (x : A →ₐ[R] D)
    [IsFiniteEtaleTorsor G R A] :
    Function.Bijective (fun g : G ↦ x.comp (MulSemiringAction.toAlgHom R A g)) := by
  let e := (galoisMap G R A).restrictScalars R
  have he (a b : A) (g : G) : e (a ⊗ₜ[R] b) g = a * g • b := by
    simpa only [e, AlgEquiv.restrictScalars_apply] using galoisMap_tmul a b g
  constructor
  · intro g k hgk
    have hproj : x.comp (Pi.evalAlgHom R (fun _ : G ↦ A) g) =
        x.comp (Pi.evalAlgHom R (fun _ : G ↦ A) k) := by
      apply (AlgHom.cancel_right (f := e.toAlgHom) e.surjective).mp
      apply Algebra.TensorProduct.ext'
      intro a b
      have hb : x (g • b) = x (k • b) := AlgHom.congr_fun hgk b
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Pi.evalAlgHom_apply, he, map_mul, hb]
    exact congrArg Sigma.fst
      ((AlgHom.sigmaEquivPi (fun _ : G ↦ A) D).injective
        (a₁ := ⟨g, x⟩) (a₂ := ⟨k, x⟩)
        (by simpa only [AlgHom.sigmaEquivPi_apply] using hproj))
  · intro y
    let f := Algebra.TensorProduct.lift x y (fun _ _ ↦ Commute.all _ _)
    obtain ⟨g, q, hq⟩ := (f.comp e.symm.toAlgHom).exists_eq_comp_piEvalAlgHom
    -- Evaluating on the two tensor factors recovers the first point and its translate.
    have hpair (a b : A) : x a * y b = q (a * g • b) := by
      have hab := AlgHom.congr_fun hq (e (a ⊗ₜ[R] b))
      simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply,
        f, Algebra.TensorProduct.lift_tmul, Pi.evalAlgHom_apply, he] using hab
    have hfirst (a : A) : x a = q a := by
      simpa only [map_one, smul_one, mul_one] using hpair a 1
    refine ⟨g, AlgHom.ext fun b ↦ ?_⟩
    simpa only [AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply, map_one, one_mul, ← hfirst]
      using (hpair 1 b).symm

end AlgHom

namespace TauCeti.Algebra

/-- **A finite étale torsor has points in every ring without nonsplit finite étale covers**, for
instance in every separably closed field over the base. -/
theorem IsFiniteEtaleTorsor.nonempty_algHom (G : Type*) {R A : Type*} [Group G] [_root_.Finite G]
    [CommRing R] [CommRing A] [Algebra R A] [MulSemiringAction G A] [SMulCommClass G R A]
    [IsFiniteEtaleTorsor G R A] (S : Type*) [CommRing S] [Algebra R S] [IsFiniteEtaleSplit S] :
    Nonempty (A →ₐ[R] S) :=
  have := (inferInstance : IsFiniteEtaleTorsor G R A).etale
  have := (inferInstance : IsFiniteEtaleTorsor G R A).finite
  have := (inferInstance : IsFiniteEtaleTorsor G R A).faithfullyFlat
  IsFiniteEtaleSplit.nonempty_algHom S A

variable {G K A : Type*}
variable [Group G] [_root_.Finite G] [Field K] [CommRing A] [Algebra K A]
  [MulSemiringAction G A] [SMulCommClass G K A]

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

/-- A finite étale algebra over a field is a torsor under a finite group if and only if its
geometric fibre has a point whose right orbit map is bijective. The existence of the point
excludes the zero algebra. -/
theorem isFiniteEtaleTorsor_iff_exists_bijective_comp_toAlgHom (Ω : Type*) [Field Ω] [Algebra K Ω]
    [IsSepClosed Ω] [Algebra.Etale K A] :
    IsFiniteEtaleTorsor G K A ↔
      ∃ x : A →ₐ[K] Ω,
        Function.Bijective (fun g : G ↦ x.comp (MulSemiringAction.toAlgHom K A g)) := by
  constructor
  · intro h
    obtain ⟨x⟩ := IsFiniteEtaleTorsor.nonempty_algHom G (R := K) (A := A) Ω
    exact ⟨x, AlgHom.comp_toAlgHom_bijective_of_isFiniteEtaleTorsor x⟩
  · rintro ⟨x, hx⟩
    let p := Equiv.ofBijective (fun g : G ↦ x.comp (MulSemiringAction.toAlgHom K A g)) hx
    let e := (IsFiniteSplit.tensorProductEquivPi K Ω A).trans
      (AlgEquiv.piCongrLeft' Ω (fun _ ↦ Ω) p.symm)
    refine IsFiniteEtaleTorsor.of_baseChange_algEquiv_pi Ω e ?_
    intro g z k
    have he (z : Ω ⊗[K] A) (k : G) :
        e z k = IsFiniteSplit.tensorProductEquivPi K Ω A z
          (x.comp (MulSemiringAction.toAlgHom K A k)) := by
      simp only [e, AlgEquiv.trans_apply, AlgEquiv.piCongrLeft'_apply,
        Equiv.piCongrLeft'_apply, Equiv.symm_symm, p, Equiv.ofBijective_apply]
    induction z using TensorProduct.inductionOn with
    | tmul ω a =>
      simp only [he, Algebra.TensorProduct.rightMulSemiringAction_smul_def,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IsFiniteSplit.tensorProductEquivPi_tmul,
        AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply, mul_smul]
    | add z w hz hw =>
      simp only [smul_add, map_add, Pi.add_apply, hz, hw]

end TauCeti.Algebra
