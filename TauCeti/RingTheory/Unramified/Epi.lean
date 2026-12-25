/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Basic
public import TauCeti.Algebra.Algebra.Epi

/-!
# Formal unramifiedness and the image of the base ring

Whether an `R`-algebra `T` is formally unramified depends only on the image of `R` in `T`, and
enlarging this image preserves formal unramifiedness.

An epi `R`-algebra `A` (`Algebra.IsEpi R A`) is formally unramified: two `R`-algebra maps out of
`A` into any commutative `R`-algebra agree as soon as they agree on the image of `R`, which they
always do. In particular a monomorphism of affine schemes is formally unramified.

## Main results

* `Algebra.FormallyUnramified.of_range_le`: if `T` is formally unramified over `R'` and the image
  of `R` in `T` contains that of `R'`, then `T` is formally unramified over `R`.
* `Algebra.FormallyUnramified.of_isEpi`: an epi algebra is formally unramified.
-/

public section

namespace Algebra.FormallyUnramified

/-- **Enlarging the image of the base.** If `T` is formally unramified over `R'` and the image of
`R` in `T` contains the image of `R'`, then `T` is formally unramified over `R`. No map between `R`
and `R'` is needed. -/
theorem of_range_le {R R' T : Type*} [CommRing R] [CommRing R'] [CommRing T] [Algebra R T]
    [Algebra R' T] [Algebra.FormallyUnramified R' T]
    (h : (algebraMap R' T).range ≤ (algebraMap R T).range) : Algebra.FormallyUnramified R T := by
  refine iff_comp_injective.mpr fun B _ _ I hI f g hfg ↦ ?_
  -- Two `R`-algebra maps `f, g : T → B` agree on the image of `R'`, so they are `R'`-algebra maps
  -- for the `R'`-algebra structure on `B` given by `f`.
  let := ((f : T →+* B).comp (algebraMap R' T)).toAlgebra
  let f' : T →ₐ[R'] B :=
    { (f : T →+* B) with commutes' _ := by simp [RingHom.algebraMap_toAlgebra] }
  let g' : T →ₐ[R'] B :=
    { (g : T →+* B) with
      commutes' r := by
        obtain ⟨s, hs⟩ := h ⟨r, rfl⟩
        simp [RingHom.algebraMap_toAlgebra, ← hs] }
  -- By definition, `f'` and `g'` have the same underlying functions as `f` and `g`.
  have hf' (x : T) : f' x = f x := rfl
  have hg' (x : T) : g' x = g x := rfl
  have key : f' = g' := ext I ⟨2, hI⟩ fun x ↦ by rw [hf', hg']; exact congr($hfg x)
  exact AlgHom.ext fun x ↦ by rw [← hf', key, hg']

/-- An epi algebra is formally unramified: algebra maps out of it are determined by the structure
map. -/
instance of_isEpi {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsEpi R A] :
    Algebra.FormallyUnramified R A :=
  iff_comp_injective.mpr fun _ _ _ _ _ _ _ _ ↦ AlgHom.toRingHom_injective <|
    Algebra.IsEpi.ringHom_ext <| (AlgHom.comp_algebraMap _).trans (AlgHom.comp_algebraMap _).symm

end Algebra.FormallyUnramified
