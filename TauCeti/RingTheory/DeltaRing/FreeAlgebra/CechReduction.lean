/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.Cech
public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.Reduction

/-!
# The special fibre of the free delta Čech diagram

Reduce the terms, structure maps and relative Frobenius modulo p. Polynomial
coordinates put the vertex index first, so that every simplex map renames
only the vertices and Frobenius is expansion in all variables.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.FreeDeltaAlgebra

universe u v

variable (p : ℕ) (A : Type u) [CommRing A] (S : Type v)

local notation "M" R:max => Ideal.span {(p : R)}
local notation "q" R:max => Ideal.Quotient.mk (M R)
local notation "R" => A ⧸ M A
local notation "F" U:max => FreeDeltaAlgebra p A U
local notation "V" i:max => Fin (SimplexCategory.len i + 1)

/-- Reduction of the free delta algebra over the reduced coefficient ring. -/
@[expose] def reduced (U : Type v) : CommAlgCat.{max u v} R :=
  letI := (Ideal.quotientMap (M (F U)) (algebraMap A (F U))
    Ideal.span_natCast_le_comap).toAlgebra
  CommAlgCat.of R ((F U) ⧸ M (F U))

variable {S} {T : Type v}

/-- The map of special fibres induced by renaming. -/
@[expose] def reducedRename (v : S → T) : reduced p A S →ₐ[R] reduced p A T where
  toRingHom := Ideal.quotientMap _ (rename p A v).toRingHom Ideal.span_natCast_le_comap
  commutes' a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change (q (F T)) (rename p A v (algebraMap A (F S) a)) = (q (F T)) (algebraMap A (F T) a)
    rw [AlgHom.commutes]

theorem reducedRename_mk (v : S → T) (x : F S) :
    reducedRename p A v ((q (F S)) x) = (q (F T)) (rename p A v x) := rfl

private theorem reduced_ext {D : Type*} [CommRing D] [Algebra R D]
    {f g : reduced p A S →ₐ[R] D} (h : ∀ x : F S, f ((q (F S)) x) = g ((q (F S)) x)) :
    f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := M (F S)) x
  exact h x

variable (S)

/-- The degreewise quotient of the Čech algebra. -/
@[expose] def reducedCech : CosimplicialObject (CommAlgCat.{max u v} R) where
  obj i := reduced p A (V i × S)
  map f := ConcreteCategory.ofHom (C := CommAlgCat (A ⧸ M A))
    (reducedRename p A (Prod.map f.toOrderHom id))
  map_id i := by
    apply CommAlgCat.hom_ext
    apply reduced_ext
    intro x
    exact congrArg (q (F (V i × S))) (DFunLike.congr_fun (rename_id p A) x)
  map_comp {i j l} f g := by
    apply CommAlgCat.hom_ext
    apply reduced_ext
    intro x
    exact congrArg (q (F (V l × S))) (DFunLike.congr_fun
      (rename_comp p A (Prod.map f.toOrderHom (id : S → S)) (Prod.map g.toOrderHom id)).symm x)

/-- Relative Frobenius as an algebra map over the special fibre. -/
def reducedSubst : reduced p A S →ₐ[R] reduced p A S where
  toRingHom := relativeFrobeniusMod p A S
  commutes' a := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change relativeFrobeniusMod p A S ((q (F S)) (algebraMap A (F S) a)) =
      (q (F S)) (algebraMap A (F S) a)
    rw [relativeFrobeniusMod_mk, frobeniusSubst_algebraMap, RingHom.id_apply]

theorem reducedSubst_mk (x : F S) :
    reducedSubst p A S ((q (F S)) x) =
      (q (F S)) (frobeniusSubst p (RingHom.id A) id x) :=
  relativeFrobeniusMod_mk p A S x

/-- Relative Frobenius on the reduced Čech diagram. -/
@[expose] def reducedCechSubst : reducedCech p A S ⟶ reducedCech p A S where
  app i := ConcreteCategory.ofHom (C := CommAlgCat (A ⧸ M A))
    (reducedSubst p A (V i × S))
  naturality i j f := by
    apply CommAlgCat.hom_ext
    apply reduced_ext
    intro x
    let v := Prod.map f.toOrderHom (id : S → S)
    change reducedSubst p A _ (reducedRename p A v ((q (F (V i × S))) x)) =
      reducedRename p A v (reducedSubst p A _ ((q (F (V i × S))) x))
    rw [reducedRename_mk, reducedSubst_mk, reducedSubst_mk, reducedRename_mk]
    apply congrArg
    exact DFunLike.congr_fun (congrArg AlgHom.toRingHom
      (congrArg CommAlgCat.Hom.hom ((cechSubst p A S).naturality f))) x

local notation "W" i:max => MvPolynomial (V i × (S × ℕ)) (A ⧸ M A)

/-- Polynomial coordinates for each term, indexed first by vertices. -/
def reducedCechEquiv (i : SimplexCategory) : (reducedCech p A S).obj i ≃ₐ[R] W i :=
  let e := (equivMvPolynomialMod p A (V i × S)).trans
    (MvPolynomial.renameEquiv R (Equiv.prodAssoc (V i) S ℕ)).toRingEquiv
  AlgEquiv.ofCommutes (A₁ := (reducedCech p A S).obj i) e (by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change MvPolynomial.rename (Equiv.prodAssoc (V i) S ℕ)
      (equivMvPolynomialMod p A (V i × S) ((q (F (V i × S)))
        (algebraMap A (F (V i × S)) a))) = MvPolynomial.C ((q A) a)
    rw [equivMvPolynomialMod_algebraMap, MvPolynomial.rename_C])

theorem reducedCechEquiv_X (i : SimplexCategory) (j : V i) (s : S) (n : ℕ) :
    reducedCechEquiv p A S i ((q (F (V i × S))) (X (j, s) n)) =
      MvPolynomial.X (j, s, n) := by
  change MvPolynomial.rename (Equiv.prodAssoc (V i) S ℕ)
    (equivMvPolynomialMod p A (V i × S) _) = _
  rw [equivMvPolynomialMod_X, MvPolynomial.rename_X]
  rfl

theorem reducedCechEquiv_algebraMap (i : SimplexCategory) (a : A) :
    reducedCechEquiv p A S i ((q (F (V i × S))) (algebraMap A (F (V i × S)) a)) =
      MvPolynomial.C ((q A) a) :=
  (reducedCechEquiv p A S i).commutes ((q A) a)

/-- In these coordinates the whole diagram acts on vertices alone. -/
theorem reducedCechEquiv_map {i j : SimplexCategory} (f : i ⟶ j)
    (x : (reducedCech p A S).obj i) :
    reducedCechEquiv p A S j (((reducedCech p A S).map f).hom x) =
      MvPolynomial.rename (Prod.map f.toOrderHom id) (reducedCechEquiv p A S i x) := by
  let v := Prod.map f.toOrderHom (id : S → S)
  let l := (reducedCechEquiv p A S j).toAlgHom.comp (reducedRename p A v)
  let r := (MvPolynomial.rename (Prod.map f.toOrderHom id)).comp
    (reducedCechEquiv p A S i).toAlgHom
  have e : l.toRingHom.comp (q (F (V i × S))) = r.toRingHom.comp (q (F (V i × S))) := by
    apply ringHom_ext
    · intro a
      change l (algebraMap R _ ((q A) a)) = r (algebraMap R _ ((q A) a))
      rw [AlgHom.commutes, AlgHom.commutes]
    · rintro ⟨k, s⟩ n
      change reducedCechEquiv p A S j (reducedRename p A v ((q (F (V i × S))) (X (k, s) n))) =
        MvPolynomial.rename (Prod.map f.toOrderHom id)
          (reducedCechEquiv p A S i ((q (F (V i × S))) (X (k, s) n)))
      erw [reducedRename_mk, rename_X, reducedCechEquiv_X, reducedCechEquiv_X,
        MvPolynomial.rename_X]
      rfl
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := M (F (V i × S))) x
  exact DFunLike.congr_fun e x

/-- Relative Frobenius corresponds to expansion, simultaneously at every vertex. -/
theorem reducedCechEquiv_subst (i : SimplexCategory) (x : (reducedCech p A S).obj i) :
    reducedCechEquiv p A S i (((reducedCechSubst p A S).app i).hom x) =
      MvPolynomial.expand p (reducedCechEquiv p A S i x) := by
  let v := Equiv.prodAssoc (V i) S ℕ
  change MvPolynomial.rename v (equivMvPolynomialMod p A _
    (relativeFrobeniusMod p A _ x)) =
      MvPolynomial.expand p (MvPolynomial.rename v (equivMvPolynomialMod p A _ x))
  erw [equivMvPolynomialMod_relativeFrobeniusMod]
  exact DFunLike.congr_fun (MvPolynomial.rename_comp_expand p v) _

end TauCeti.FreeDeltaAlgebra
