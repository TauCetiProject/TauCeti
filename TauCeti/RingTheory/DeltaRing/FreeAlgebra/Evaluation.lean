/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Evaluating free delta algebras on underlying rings

For coefficient change and reduction we need ring maps even when the target
does not admit a delta structure. Such maps are determined by the coefficient
map and the images of *all* iterated generators. They respect delta precisely
when the coefficient map does and the images form delta orbits.
-/

public noncomputable section

open TensorProduct

namespace TauCeti.FreeDeltaAlgebra

open DeltaRing

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] {S : Type*}

local notation "F" => FreeDeltaAlgebra p A S

/-- Extensionality allowing the coefficient ring to change. -/
theorem ringHom_ext {f g : F →+* B}
    (hc : ∀ a, f (algebraMap A F a) = g (algebraMap A F a))
    (hx : ∀ s n, f (X s n) = g (X s n)) : f = g := by
  let := (f.comp (algebraMap A F)).toAlgebra
  let f' : F →ₐ[A] B := { toRingHom := f, commutes' := fun _ ↦ rfl }
  let g' : F →ₐ[A] B := { toRingHom := g, commutes' := fun a ↦ (hc a).symm }
  exact congrArg AlgHom.toRingHom (algHom_ext (f := f') (g := g') hx)

/-- Evaluation over an arbitrary coefficient map, with prescribed values of
the iterates. -/
def eval₂ (p : ℕ) (f : A →+* B) (x : S → ℕ → B) : FreeDeltaAlgebra p A S →+* B :=
  letI := f.toAlgebra
  let g := (MvPolynomial.eval₂Hom (Int.castRingHom B) (Function.uncurry x)).comp
    (FreeDeltaRing.equivMvPolynomial p S).toRingHom
  ((Algebra.TensorProduct.lift (Algebra.ofId A B) g.toIntAlgHom fun _ _ ↦
    Commute.all _ _).comp (equivTensorProduct p A S).toAlgHom).toRingHom

variable (f : A →+* B) (x : S → ℕ → B)

variable (p) in
@[simp]
theorem eval₂_algebraMap (a : A) : eval₂ p f x (algebraMap A F a) = f a := by
  let := f.toAlgebra
  unfold eval₂
  exact AlgHom.commutes _ a

variable (p) in
@[simp]
theorem eval₂_X (s : S) (n : ℕ) : eval₂ p f x (X s n) = x s n := by
  simp [eval₂, Function.uncurry]

variable [Fact p.Prime] [DeltaRing p A] [DeltaRing p B]

/-- For a delta coefficient map, evaluation is a delta map exactly when the
values on successive generators agree with delta. -/
theorem isDeltaMap_eval₂_iff (hf : IsDeltaMap p f) :
    IsDeltaMap p (eval₂ p f x) ↔ ∀ s n, x s (n + 1) = delta p (x s n) := by
  constructor
  · intro h s n
    simpa only [delta_X, eval₂_X] using h.map_delta (X s n)
  · intro hx
    let := f.toAlgebra
    have hd : IsDeltaMap p (algebraMap A B) := hf
    let l := lift p A S hd (fun s ↦ x s 0)
    have he : eval₂ p f x = l.val.toRingHom := by
      apply ringHom_ext
      · intro a
        rw [eval₂_algebraMap]
        exact (l.val.commutes a).symm
      · intro s n
        rw [eval₂_X]
        induction n with
        | zero => exact (lift_apply_X hd (fun s ↦ x s 0) s 0).symm
        | succ n ih =>
          rw [hx, ih, ← delta_X]
          exact (l.property.map_delta _).symm
    rw [he]
    exact l.property

end TauCeti.FreeDeltaAlgebra
