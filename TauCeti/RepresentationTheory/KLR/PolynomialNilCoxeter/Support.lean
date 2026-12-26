/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
  have hF (b : X → MvPolynomial (Fin m) k) (j : Y) : F b j = b (f.symm j) := by
    simp only [F, AlgEquiv.piCongrLeft'_apply, Equiv.piCongrLeft'_apply]
  ext1 j
  rw [hF, labelPolynomialAction_apply, labelPolynomialAction_apply, hF]
  congr 2
  have hj := hf w ((ρ w).symm (f.symm j))
  simp only [finCongr_refl, Equiv.permCongr_def, Equiv.refl_symm,
    Equiv.refl_trans, Equiv.trans_refl, Equiv.apply_symm_apply] at hj
  simpa only [Equiv.symm_apply_apply] using
    (congrArg f.symm ((ρ' w).symm_apply_eq.mpr hj)).symm

private theorem relabelPolynomialNilCoxeter_skewNilCoxeterT {X Y : Type*} {m m' : ℕ}
    (h : m = m') {ρ : Equiv.Perm (Fin m) →* Equiv.Perm X}
    {ρ' : Equiv.Perm (Fin m') →* Equiv.Perm Y} (f : X ≃ Y)
    (hf : ∀ w i, f (ρ w i) = ρ' ((finCongr h).permCongr w) (f i))
    (w : Equiv.Perm (Fin m)) :
    relabelPolynomialNilCoxeter (k := k) h f hf
        ((permCoxeterSystem m).skewNilCoxeterT (labelPolynomialAction k X m ρ) w) =
      (permCoxeterSystem m').skewNilCoxeterT (labelPolynomialAction k Y m' ρ')
        ((finCongr h).permCongr w) := by
  subst m'
  rw [finCongr_refl, Equiv.permCongr_def, Equiv.refl_symm,
    Equiv.refl_trans, Equiv.trans_refl]
  simp [relabelPolynomialNilCoxeter]

private theorem relabelPolynomialNilCoxeter_skewNilCoxeterCoeff {X Y : Type*} {m m' : ℕ}
    (h : m = m') {ρ : Equiv.Perm (Fin m) →* Equiv.Perm X}
    {ρ' : Equiv.Perm (Fin m') →* Equiv.Perm Y} (f : X ≃ Y)
    (hf : ∀ w i, f (ρ w i) = ρ' ((finCongr h).permCongr w) (f i))
    (a : X → MvPolynomial (Fin m) k) :
    relabelPolynomialNilCoxeter h f hf
        ((permCoxeterSystem m).skewNilCoxeterCoeff (labelPolynomialAction k X m ρ) a) =
      (permCoxeterSystem m').skewNilCoxeterCoeff (labelPolynomialAction k Y m' ρ')
        (fun j => rename (finCongr h) (a (f.symm j))) := by
  subst m'
  rw [relabelPolynomialNilCoxeter,
    CoxeterSystem.skewNilCoxeterCoefficientEquiv_skewNilCoxeterCoeff]
  congr 1
  ext1 j
  simp only [AlgEquiv.piCongrLeft'_apply, Equiv.piCongrLeft'_apply,
    finCongr_refl, Equiv.coe_refl, rename_id, AlgHom.id_apply]

private theorem relabelPolynomialNilCoxeter_polynomialNilCoxeterTerm
    {X Y : Type*} {m m' : ℕ} (h : m = m')
    {ρ : Equiv.Perm (Fin m) →* Equiv.Perm X}
    {ρ' : Equiv.Perm (Fin m') →* Equiv.Perm Y} (f : X ≃ Y)
    (hf : ∀ w i, f (ρ w i) = ρ' ((finCongr h).permCongr w) (f i))
    (i : X) (w : Equiv.Perm (Fin m)) (q : MvPolynomial (Fin m) k) :
    relabelPolynomialNilCoxeter h f hf (polynomialNilCoxeterTerm k X m ρ i w q) =
      polynomialNilCoxeterTerm k Y m' ρ' (f i) ((finCongr h).permCongr w)
        (rename (finCongr h) q) := by
  classical
  rw [polynomialNilCoxeterTerm_apply, polynomialNilCoxeterTerm_apply,
    ← CoxeterSystem.skewNilCoxeterCoeff_mul, map_mul,
    relabelPolynomialNilCoxeter_skewNilCoxeterCoeff,
    relabelPolynomialNilCoxeter_skewNilCoxeterT, CoxeterSystem.skewNilCoxeterCoeff_mul]
  congr 1
  ext j
  simp only [Pi.single_apply, Equiv.symm_apply_eq]
  split_ifs <;> simp_all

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
theorem contentPolynomialNilCoxeterRestrictEquiv_skewNilCoxeterT (w : Equiv.Perm (Fin ν.degree)) :
    contentPolynomialNilCoxeterRestrictEquiv (k := k) ν p hp
        ((permCoxeterSystem ν.degree).skewNilCoxeterT (contentSequencePolynomialAction ν k) w) =
      (permCoxeterSystem (ν.subtypeDomain p).degree).skewNilCoxeterT
        (contentSequencePolynomialAction (ν.subtypeDomain p) k)
        ((finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm).permCongr w) :=
  relabelPolynomialNilCoxeter_skewNilCoxeterT _ _ _ w

/-- The restriction equivalence reindexes coefficient families by restricting their sequence
labels and renames the variables along the equality of strand counts. -/
@[simp]
theorem contentPolynomialNilCoxeterRestrictEquiv_skewNilCoxeterCoeff
    (a : Seq ν → MvPolynomial (Fin ν.degree) k) :
    contentPolynomialNilCoxeterRestrictEquiv ν p hp
        ((permCoxeterSystem ν.degree).skewNilCoxeterCoeff
          (contentSequencePolynomialAction ν k) a) =
      (permCoxeterSystem (ν.subtypeDomain p).degree).skewNilCoxeterCoeff
        (contentSequencePolynomialAction (ν.subtypeDomain p) k)
        (fun j => rename (finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm)
          (a ((Seq.restrictEquiv p hp).symm j))) :=
  relabelPolynomialNilCoxeter_skewNilCoxeterCoeff _ _ _ a

/-- Restriction carries a polynomial term to the term on the restricted sequence,
with permutation and variables transported along the strand-count equality. -/
@[simp]
theorem contentPolynomialNilCoxeterRestrictEquiv_polynomialNilCoxeterTerm
    (i : Seq ν) (w : Equiv.Perm (Fin ν.degree)) (q : MvPolynomial (Fin ν.degree) k) :
    contentPolynomialNilCoxeterRestrictEquiv ν p hp
        (polynomialNilCoxeterTerm k (Seq ν) ν.degree (MulAction.toPermHom _ _) i w q) =
      polynomialNilCoxeterTerm k (Seq (ν.subtypeDomain p)) (ν.subtypeDomain p).degree
        (MulAction.toPermHom _ _) (Seq.restrictEquiv p hp i)
        ((finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm).permCongr w)
        (rename (finCongr (ν.degree_subtypeDomain_of_support_subset p hp).symm) q) :=
  relabelPolynomialNilCoxeter_polynomialNilCoxeterTerm _ _ _ i w q

end TauCeti.KLR
