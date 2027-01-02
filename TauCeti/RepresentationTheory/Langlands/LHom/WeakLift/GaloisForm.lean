/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Decomposition
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic

/-!
# Weak lifts for the Galois form and for the Weil form of the L-group

Let `F` be a number field and let `φ` be an L-homomorphism from `GL_n` to `GL_m` for the Galois form
of the L-group. The pull-back of `φ` along the homomorphism `W_F → Gal(Fᵃˡᵍ/F)` is an
L-homomorphism for the Weil form, the *inflation* of `φ`. This file proves that the two have the
same weak lifts. For the Galois form the Frobenius elements at a finite place `v` are the arithmetic
Frobenius elements at the primes above `v`. For the Weil form they are the images of the elements of
degree `1` of the local Weil group `W_{F_v}` under the local Weil maps `W_{F_v} → W_F`.

So for general linear groups the functoriality conjecture for the Galois form is the conjecture for
the Weil form, along the L-homomorphisms that are inflations. With complex coefficients inflations
are admissible, by `TauCeti.Langlands.LHom.isAdmissible_of_compactSpace` and
`TauCeti.Langlands.LHom.IsAdmissible.comap`.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_comap_globalWeilToAbsoluteGaloisGroup_iff`: weak lifts along
  an L-homomorphism for the Galois form are the weak lifts along its inflation.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

open CategoryTheory IsDedekindDomain Matrix NumberField TauCeti.ClassFieldTheory
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

variable {F : Type} [Field F] [NumberField F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {n m : ℕ}

/-- **Galois form and Weil form.** Let `φ` be an L-homomorphism from `GL_n` to `GL_m` for the Galois
form of the L-group of a number field `F`. Then `P` is a weak lift of `π` along the inflation of `φ`
to the global Weil group, for the images of the elements of degree `1` of the local Weil groups,
exactly if it is a weak lift of `π` along `φ`, for the arithmetic Frobenius elements of the absolute
Galois group. -/
theorem isWeakLift_comap_globalWeilToAbsoluteGaloisGroup_iff
    {φ : LHom (1 : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m))}
    {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) V}
    {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 F) F)) V'} :
    IsWeakLift (φ.comap (globalWeilToAbsoluteGaloisGroup F))
        (fun v ↦ {w | ∃ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
          ∃ g : WeilGroup (v.adicCompletion F), weilDegree _ g = .ofAdd 1 ∧ j.localWeilMap g = w})
        π P ↔
      φ.IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π P := by
  rw [isWeakLift_comap_iff]
  refine iff_of_eq (congrArg (φ.IsWeakLift · π P) (funext fun v ↦ Set.ext fun σ ↦ ?_))
  rw [mem_frobeniusSet_singleton_iff_exists_localWeilMap]
  aesop

end TauCeti.Langlands.LHom
