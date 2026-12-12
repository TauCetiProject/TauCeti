/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.RingTheory.LocalRing.RingHom.Basic

/-!
# Counting nilpotent elements and units along a nil kernel

Let `f : R →+* S` be a surjective homomorphism of (not necessarily commutative) rings whose kernel
consists of nilpotent elements, for instance the quotient map of a finite ring by its Jacobson
radical. Then an element of `R` is nilpotent exactly when its image is, and it is a unit exactly
when its image is. So the nilpotent elements of `R` and the units of `R` are full preimages under
`f`, and each fibre of `f` is a coset of its kernel. Hence

`#Nil(R) = #Nil(S) · #ker f` and `#Rˣ = #Sˣ · #ker f`,

and the ratio `#Nil(R) / #Rˣ` equals `#Nil(S) / #Sˣ`: the common radical factor `#ker f`
cancels. Applied to the endomorphism ring of a coherent sheaf and its semisimple quotient, this is
the step reducing Schiffmann's count of nilpotent endomorphisms against automorphisms to a product
of matrix rings over finite fields.

The identities are stated for `Nat.card`, so they hold without finiteness hypotheses; they say
something only when the sets involved are finite.

## Main results

* `RingHom.isNilpotent_map_iff`: along a ring homomorphism with nil kernel, `f a` is nilpotent iff
  `a` is.
* `RingHom.natCard_isNilpotent_eq_mul_natCard_ker`: `#Nil(R) = #Nil(S) · #ker f`.
* `RingHom.natCard_isNilpotent_mul_natCard_units`: the cross-multiplied ratio identity
  `#Nil(R) · #Sˣ = #Rˣ · #Nil(S)`, combining the nilpotent count with the unit count
  `RingHom.natCard_units_eq_natCard_ker_mul` along the local homomorphism given by
  `RingHom.isLocalHom_of_surjective_of_isNilpotent_ker`.

## References

* O. Schiffmann, *Indecomposable vector bundles and stable Higgs bundles over smooth projective
  curves*, Ann. of Math. **183** (2016), 297–362, §2.2, proof of Corollary 2.5.
-/

public section

namespace RingHom

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)

/-- Along a ring homomorphism whose kernel consists of nilpotent elements, an element is nilpotent
exactly when its image is: if `f a ^ n = 0` then `a ^ n` lies in the kernel, so it is nilpotent. -/
theorem isNilpotent_map_iff (hf : ∀ x ∈ ker f, IsNilpotent x) {a : R} :
    IsNilpotent (f a) ↔ IsNilpotent a := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ h.map f⟩
  obtain ⟨m, hm⟩ := hf (a ^ n) (by rwa [mem_ker, map_pow])
  exact ⟨n * m, by rwa [pow_mul]⟩

end Semiring

variable {R S : Type*} [Ring R] [Ring S] (f : R →+* S)

/-- **Nilpotents along a nil kernel.** For a surjective ring homomorphism `f : R →+* S` whose
kernel consists of nilpotent elements, `#Nil(R) = #Nil(S) · #ker f`: the nilpotent elements of `R`
are the preimage of those of `S`, and each fibre of `f` is a coset of its kernel. -/
theorem natCard_isNilpotent_eq_mul_natCard_ker (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) :
    Nat.card {a : R // IsNilpotent a} = Nat.card {b : S // IsNilpotent b} * Nat.card (ker f) := by
  have hker : Nat.card (ker f) = Nat.card f.toAddMonoidHom.ker :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by simp [mem_ker]
  rw [hker]
  calc Nat.card {a : R // IsNilpotent a}
      = Nat.card (f.toAddMonoidHom ⁻¹' {b | IsNilpotent b}) :=
        Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ (f.isNilpotent_map_iff hf).symm
    _ = Nat.card {b : S // IsNilpotent b} * Nat.card f.toAddMonoidHom.ker :=
        AddMonoidHom.natCard_preimage_of_surjective f.toAddMonoidHom hfs _

/-- **The radical factor cancels.** For a surjective ring homomorphism `f : R →+* S` whose kernel
consists of nilpotent elements, `#Nil(R) · #Sˣ = #Rˣ · #Nil(S)`; when `R` is finite this says
`#Nil(R) / #Rˣ = #Nil(S) / #Sˣ`. -/
theorem natCard_isNilpotent_mul_natCard_units (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) :
    Nat.card {a : R // IsNilpotent a} * Nat.card Sˣ =
      Nat.card Rˣ * Nat.card {b : S // IsNilpotent b} := by
  have := f.isLocalHom_of_surjective_of_isNilpotent_ker hfs fun x hx ↦ hf x (mem_ker.2 hx)
  rw [f.natCard_isNilpotent_eq_mul_natCard_ker hfs hf, f.natCard_units_eq_natCard_ker_mul hfs]
  ring

end RingHom
