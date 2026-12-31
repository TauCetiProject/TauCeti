/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic

import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Module.Equiv.Length

/-!
# Local lengths in affine fibres

The multiplicity at a prime over a base point is the length of the localization at the
corresponding prime of the affine fibre algebra. Its natural-number value is Mathlib's
ramification index. This localization is the one used in the
comparison with the scheme-theoretic fibre in AxiomMath/Mordell at revision
`5678849972bbad0fb58362c61b553f413a33c86a`,
`Mordell/AlgebraicGeometry/Norm/FibreValues.lean`, lines 198–206 (Apache 2.0).

Over a base field the algebra is its own fibre, and the ramification index of a prime is the length
of the localization at it (`Ideal.ramificationIdx_eq_length_of_field`).
-/

public section

namespace Ideal

open PrimeSpectrum (primesOverOrderIsoFiber)

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (p : Ideal R) [p.IsPrime]

/-- The length of the local ring of the fibre algebra at the point corresponding to `q`. -/
noncomputable def primesOverFiberLength (q : p.primesOver S) : ℕ∞ :=
  Module.length (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)
    (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)

/-- The affine fibre length is the length of the corresponding localization. -/
theorem primesOverFiberLength_def (q : p.primesOver S) :
    p.primesOverFiberLength q =
      Module.length (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)
      (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal) := by
  rw [primesOverFiberLength]

/-- The natural-number value of the local fibre length is the ramification index. -/
theorem primesOverFiberLength_toNat (q : p.primesOver S) :
    (p.primesOverFiberLength q).toNat = q.val.ramificationIdx R := by
  let P := (primesOverOrderIsoFiber R S p q).asIdeal
  let Q := P.comap ((Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) : S →+* p.Fiber S)
  have hQ : Q = q.val := p.comap_includeRight_primesOverOrderIsoFiber_apply q
  have : Q.LiesOver p := by
    rw [hQ]
    infer_instance
  -- Rewrite the index before introducing the localization, whose type depends on the prime.
  rw [← congrArg (fun I : Ideal S => I.ramificationIdx R) hQ]
  rw [primesOverFiberLength_def, ramificationIdx_eq p]
  have h := (Fiber.algEquivAux₂ p P).toRingEquiv.length_self_eq
  rw [map_map, ← IsScalarTower.algebraMap_eq] at h
  rw [h, Module.length_eq_of_surjective
    (R := Localization.AtPrime Q ⧸ p.map (algebraMap R (Localization.AtPrime Q)))
    Quotient.mk_surjective]

/-- The length at a point of an affine fibre is finite if its local ring is Artinian. -/
theorem primesOverFiberLength_ne_top (q : p.primesOver S)
    [IsArtinianRing (Localization.AtPrime (primesOverOrderIsoFiber R S p q).asIdeal)] :
    p.primesOverFiberLength q ≠ ⊤ := by
  rw [primesOverFiberLength_def]
  exact Module.length_ne_top

/-- All local lengths in an Artinian affine fibre are finite. -/
theorem primesOverFiberLength_ne_top_of_isArtinianRing [IsArtinianRing (p.Fiber S)]
    (q : p.primesOver S) : p.primesOverFiberLength q ≠ ⊤ := by
  let P := primesOverOrderIsoFiber R S p q
  have : IsArtinianRing (Localization.AtPrime P.asIdeal) :=
    IsArtinianRing.localization_artinian P.asIdeal.primeCompl _
  exact primesOverFiberLength_ne_top p q

/-- The local length is positive at each prime in the fibre, independently of finiteness. -/
theorem primesOverFiberLength_pos (q : p.primesOver S) : 0 < p.primesOverFiberLength q := by
  rw [primesOverFiberLength_def]
  exact Module.length_pos

/-- **Ramification indices over a field are lengths of local rings**: for a prime `P` of an algebra
`A` over a field `k`, the ramification index of `P` over `k` is the length of `A_P` as a module over
itself, read as zero if it is infinite. -/
theorem ramificationIdx_eq_length_of_field (k : Type*) {A : Type*} [Field k] [CommRing A]
    [Algebra k A] (P : Ideal A) [P.IsPrime] :
    P.ramificationIdx k =
      (Module.length (Localization.AtPrime P) (Localization.AtPrime P)).toNat := by
  have h : P.under k = ⊥ := eq_bot_of_prime _
  rw [ramificationIdx_def, h, map_bot]
  exact congrArg ENat.toNat (Submodule.quotEquivOfEqBot _ rfl).length_eq

/-- **Ramification indices can be computed in the fibre**: for a prime `q` of `S` over `p`, the
ramification index over `κ(p)` of the corresponding prime of the fibre algebra is that of `q` over
`R`. -/
theorem ramificationIdx_primesOverOrderIsoFiber (q : p.primesOver S) :
    (primesOverOrderIsoFiber R S p q).asIdeal.ramificationIdx p.ResidueField =
      q.val.ramificationIdx R := by
  rw [ramificationIdx_eq_length_of_field, ← primesOverFiberLength_def, primesOverFiberLength_toNat]

end Ideal
