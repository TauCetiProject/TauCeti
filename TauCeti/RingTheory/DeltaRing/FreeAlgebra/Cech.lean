/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.CoefficientFrobenius

/-!
# The Čech nerve of the free delta algebra

A copy of each generator at every vertex gives the coproduct in each
degree. The cosimplicial structure acts by renaming vertices and commutes
with both coefficient change and Frobenius substitution.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.FreeDeltaAlgebra

universe u v

variable (p : ℕ) (A : Type u) [CommRing A] (S : Type v)

local notation "V" i:max => Fin (SimplexCategory.len i + 1)
local notation "P" i:max => FreeDeltaAlgebra p A (V i × S)

/-- The Čech algebra of the free delta algebra, in vertex coordinates. -/
@[expose] def cech : CosimplicialObject (CommAlgCat.{max u v} A) where
  obj i := CommAlgCat.of A (P i)
  map f := CommAlgCat.ofHom (rename p A (Prod.map f.toOrderHom id))
  map_id _ := CommAlgCat.hom_ext (rename_id _ _)
  map_comp {i j l} f g := by
    apply CommAlgCat.hom_ext
    exact (rename_comp p A (Prod.map f.toOrderHom (id : S → S))
      (Prod.map g.toOrderHom id)).symm

/-- Maps from the algebra at a simplex are tuples of maps from the vertex algebra. -/
def cechHomEquiv (i : SimplexCategory) (D : Type*) [CommRing D] [Algebra A D] :
    (P i →ₐ[A] D) ≃ (V i → FreeDeltaAlgebra p A S →ₐ[A] D) where
  toFun g j := g.comp (rename p A (Prod.mk j))
  invFun h :=
    { toRingHom := eval₂ p (algebraMap A D) fun x n ↦ h x.1 (X x.2 n)
      commutes' := eval₂_algebraMap _ _ _ }
  left_inv g := by
    apply algHom_ext
    rintro ⟨j, s⟩ n
    exact (eval₂_X p (algebraMap A D) (fun x : V i × S ↦ fun n ↦
      g (rename p A (Prod.mk x.1) (X x.2 n))) (j, s) n).trans
        (congrArg g (rename_X p A (Prod.mk j) s n))
  right_inv h := by
    funext j
    apply algHom_ext
    intro s n
    rw [AlgHom.comp_apply, rename_X]
    exact eval₂_X p (algebraMap A D) (fun x : V i × S ↦ fun n ↦
      h x.1 (X x.2 n)) (j, s) n

theorem cechHomEquiv_comp {i j : SimplexCategory} (f : i ⟶ j) {D : Type*}
    [CommRing D] [Algebra A D] (g : P j →ₐ[A] D) :
    cechHomEquiv p A S i D (g.comp ((cech p A S).map f).hom) =
      cechHomEquiv p A S j D g ∘ f.toOrderHom := by
  funext k
  change (g.comp (rename p A (Prod.map f.toOrderHom id))).comp (rename p A (Prod.mk k)) =
    g.comp (rename p A (Prod.mk (f.toOrderHom k)))
  rw [AlgHom.comp_assoc, rename_comp]
  rfl

/-- The relative Frobenius polynomial substitution as a cosimplicial algebra morphism. -/
@[expose] def cechSubst : cech p A S ⟶ cech p A S where
  app i := CommAlgCat.ofHom (show P i →ₐ[A] P i from
    { toRingHom := frobeniusSubst p (RingHom.id A) id
      commutes' := frobeniusSubst_algebraMap _ _ _ })
  naturality i j f := by
    apply CommAlgCat.hom_ext
    apply algHom_ext
    rintro ⟨k, s⟩ n
    let u := Prod.map f.toOrderHom (id : S → S)
    change frobeniusSubst p (RingHom.id A) (@id (V j × S))
        (rename p A u (X (k, s) n)) =
      rename p A u (frobeniusSubst p (RingHom.id A) id (X (k, s) n))
    simp

/-- The underlying cosimplicial ring permits semilinear changes of coefficients. -/
abbrev cechRings := cech p A S ⋙ forget₂ (CommAlgCat A) CommRingCat

variable {A S} {B : Type u} [CommRing B] {T : Type v}

/-- The map of Čech nerves attached to a coefficient and generator map. -/
@[expose] def cechMap (f : A →+* B) (u : S → T) :
    cechRings p A S ⟶ cechRings p B T where
  app _ := CommRingCat.ofHom (map p f (Prod.map id u))
  naturality i j α := by
    apply CommRingCat.hom_ext
    apply ringHom_ext
    · intro a
      change map p f (Prod.map (@id (V j)) u)
          (rename p A (Prod.map α.toOrderHom id) (algebraMap A (P i) a)) =
        rename p B (Prod.map α.toOrderHom id)
          (map p f (Prod.map (@id (V i)) u) (algebraMap A (P i) a))
      rw [AlgHom.commutes, map_algebraMap, map_algebraMap, AlgHom.commutes]
    · rintro ⟨k, s⟩ n
      change map p f (Prod.map (@id (V j)) u)
          (rename p A (Prod.map α.toOrderHom id) (X (k, s) n)) =
        rename p B (Prod.map α.toOrderHom id)
          (map p f (Prod.map (@id (V i)) u) (X (k, s) n))
      rw [rename_X, map_X, map_X, rename_X]
      rfl

@[simp]
theorem cechMap_id : cechMap p (RingHom.id A) (@id S) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  apply CommRingCat.hom_ext
  exact map_id p

theorem cechMap_comp {D : Type u} [CommRing D] {U : Type v}
    (f : A →+* B) (g : B →+* D) (u : S → T) (v : T → U) :
    cechMap p f u ≫ cechMap p g v = cechMap p (g.comp f) (v ∘ u) := by
  apply NatTrans.ext
  funext i
  apply CommRingCat.hom_ext
  exact map_comp p f (Prod.map (@id (V i)) u) g (Prod.map id v)

variable (A S)

/-- The underlying ring map of the Čech Frobenius substitution. -/
abbrev cechSubstRings : cechRings p A S ⟶ cechRings p A S :=
  Functor.whiskerRight (cechSubst p A S) (forget₂ (CommAlgCat A) CommRingCat)

variable {A S}

theorem cechSubst_naturality (f : A →+* B) (u : S → T) :
    cechMap p f u ≫ cechSubstRings p B T = cechSubstRings p A S ≫ cechMap p f u := by
  apply NatTrans.ext
  funext i
  apply CommRingCat.hom_ext
  exact frobeniusSubst_naturality p f (Prod.map (@id (V i)) u)

open DeltaRing

variable (A S) [Fact p.Prime] [DeltaRing p A]

/-- The semilinear coefficient twist acts on the Čech nerve. -/
abbrev cechCoefficientFrobenius : cechRings p A S ⟶ cechRings p A S :=
  cechMap p (DeltaRing.frobenius p A) id

theorem cechCoefficientFrobenius_app (i : SimplexCategory) :
    ((cechCoefficientFrobenius p A S).app i).hom = coefficientFrobenius p A (V i × S) := by
  change map p (DeltaRing.frobenius p A) (@id (V i × S)) = _
  apply ringHom_ext <;> intros <;> simp

/-- The composite acts on the whole algebra at a simplex by its absolute Frobenius lift. -/
theorem cechFrobenius_app (i : SimplexCategory) :
    ((cechCoefficientFrobenius p A S ≫ cechSubstRings p A S).app i).hom =
      DeltaRing.frobenius p (P i) := by
  change (frobeniusSubst p (RingHom.id A) id).comp
    ((cechCoefficientFrobenius p A S).app i).hom = _
  rw [cechCoefficientFrobenius_app]
  exact frobeniusSubst_comp_coefficientFrobenius p A (V i × S)

variable {p A S} [DeltaRing p B]

/-- Naturality of the semilinear coefficient twist under delta base change. -/
theorem cechCoefficientFrobenius_naturality {f : A →+* B} (hf : IsDeltaMap p f) (u : S → T) :
    cechMap p f u ≫ cechCoefficientFrobenius p B T =
      cechCoefficientFrobenius p A S ≫ cechMap p f u := by
  apply NatTrans.ext
  funext i
  apply CommRingCat.hom_ext
  change ((cechCoefficientFrobenius p B T).app i).hom.comp _ =
    RingHom.comp _ ((cechCoefficientFrobenius p A S).app i).hom
  rw [cechCoefficientFrobenius_app, cechCoefficientFrobenius_app]
  exact coefficientFrobenius_naturality f (Prod.map (@id (V i)) u) hf

end TauCeti.FreeDeltaAlgebra
