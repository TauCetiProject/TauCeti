/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.NilCoxeter.ChangeCoefficients
public import TauCeti.RepresentationTheory.KLR.PolynomialNilCoxeter.Content

/-!
# Restricting the polynomial–nilCoxeter model to the support of the content

Restricting the colour type to any subset containing the support of a content preserves
the polynomial–nilCoxeter algebra. The comparison reindexes the coefficient families by
restriction of sequence labels and leaves the standard nilCoxeter elements unchanged
after identifying the strand counts.
-/

public section

noncomputable section

namespace TauCeti.KLR

open _root_.MvPolynomial

variable {k : Type*} [CommSemiring k]

private def relabelPolynomialNilCoxeter {X Y : Type*} {m m' : ℕ}
    (h : m = m') {ρ : Equiv.Perm (Fin m) →* Equiv.Perm X}
    {ρ' : Equiv.Perm (Fin m') →* Equiv.Perm Y} (f : X ≃ Y)
    (hf : ∀ w i, f (ρ w i) = ρ' ((finCongr h).permCongr w) (f i)) :
    (permCoxeterSystem m).skewNilCoxeterAlgebra (labelPolynomialAction k X m ρ) ≃ₐ[k]
      (permCoxeterSystem m').skewNilCoxeterAlgebra (labelPolynomialAction k Y m' ρ') := by
  subst m'
  let F := AlgEquiv.piCongrLeft' k (fun _ : X => MvPolynomial (Fin m) k) f
  refine (permCoxeterSystem m).skewNilCoxeterCoefficientEquiv F fun w a => ?_
  have hF (b : X → MvPolynomial (Fin m) k) (j : Y) : F b j = b (f.symm j) := rfl
  ext1 j
  rw [hF, labelPolynomialAction_apply, labelPolynomialAction_apply, hF]
  congr 2
  have hj := hf w ((ρ w).symm (f.symm j))
  have hw : (finCongr (rfl : m = m)).permCongr w = w := by ext i; rfl
  rw [hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hj
  simpa only [Equiv.symm_apply_apply] using
    (congrArg f.symm ((ρ' w).symm_apply_eq.mpr hj)).symm

private theorem relabelPolynomialNilCoxeter_T {X Y : Type*} {m m' : ℕ}
    (h : m = m') {ρ : Equiv.Perm (Fin m) →* Equiv.Perm X}
    {ρ' : Equiv.Perm (Fin m') →* Equiv.Perm Y} (f : X ≃ Y)
    (hf : ∀ w i, f (ρ w i) = ρ' ((finCongr h).permCongr w) (f i))
    (w : Equiv.Perm (Fin m)) :
    relabelPolynomialNilCoxeter (k := k) h f hf
        ((permCoxeterSystem m).skewNilCoxeterT (labelPolynomialAction k X m ρ) w) =
      (permCoxeterSystem m').skewNilCoxeterT (labelPolynomialAction k Y m' ρ')
        ((finCongr h).permCongr w) := by
  subst m'
  have hw : (finCongr (rfl : m = m)).permCongr w = w := by ext i; rfl
  rw [hw]
  simp [relabelPolynomialNilCoxeter]

private theorem relabelPolynomialNilCoxeter_coeff {X Y : Type*} {m m' : ℕ}
    (h : m = m') {ρ : Equiv.Perm (Fin m) →* Equiv.Perm X}
    {ρ' : Equiv.Perm (Fin m') →* Equiv.Perm Y} (f : X ≃ Y)
    (hf : ∀ w i, f (ρ w i) = ρ' ((finCongr h).permCongr w) (f i))
    (a : X → MvPolynomial (Fin m) k) :
    relabelPolynomialNilCoxeter h f hf
        ((permCoxeterSystem m).skewNilCoxeterCoeff (labelPolynomialAction k X m ρ) a) =
      (permCoxeterSystem m').skewNilCoxeterCoeff (labelPolynomialAction k Y m' ρ')
        (fun j => rename (finCongr h) (a (f.symm j))) := by
  subst m'
  simp [relabelPolynomialNilCoxeter]
  rfl

variable {I : Type*} (ν : I →₀ ℕ) (p : I → Prop) (hp : ∀ c ∈ ν.support, p c)

/-- Restricting the colours to a subset containing the support of the content induces
an equivalence of polynomial–nilCoxeter models. -/
def contentPolynomialNilCoxeterRestrictEquiv :
    contentPolynomialNilCoxeterAlgebra ν k ≃ₐ[k]
      contentPolynomialNilCoxeterAlgebra (ν.subtypeDomain p) k :=
  relabelPolynomialNilCoxeter (ν.degree_subtypeDomain_of_support_subset p hp).symm
    (Seq.restrictEquiv p hp) (Seq.restrictEquiv_smul p hp)

/-- The restriction equivalence takes the standard generator of a permutation to the
standard generator of that permutation on the identified strand set. -/
@[simp]
theorem contentPolynomialNilCoxeterRestrictEquiv_T (w : Equiv.Perm (Fin ν.degree)) :
    contentPolynomialNilCoxeterRestrictEquiv (k := k) ν p hp
        ((permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k) w) =
      (permCoxeterSystem (ν.subtypeDomain p).degree).skewNilCoxeterT
        (contentSequencePolynomialAction (ν.subtypeDomain p) k)
        ((finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm).permCongr w) :=
  relabelPolynomialNilCoxeter_T _ _ _ w

/-- The restriction equivalence reindexes coefficient families by restricting their sequence
labels and renames the variables along the equality of strand counts. -/
@[simp]
theorem contentPolynomialNilCoxeterRestrictEquiv_coeff
    (a : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialNilCoxeterRestrictEquiv ν p hp
        ((permCoxeterSystem ν.degree).skewNilCoxeterCoeff
          (contentSequencePolynomialAction ν k) a) =
      (permCoxeterSystem (ν.subtypeDomain p).degree).skewNilCoxeterCoeff
        (contentSequencePolynomialAction (ν.subtypeDomain p) k)
        (fun j => rename (finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm)
          (a ((Seq.restrictEquiv p hp).symm j))) :=
  relabelPolynomialNilCoxeter_coeff _ _ _ a

end TauCeti.KLR
