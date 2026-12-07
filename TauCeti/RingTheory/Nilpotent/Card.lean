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
import TauCeti.RingTheory.Jacobson.Basic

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
* `RingHom.isLocalHom_of_forall_mem_ker_isNilpotent`: a surjective ring homomorphism with nil
  kernel is local, so units lift along it.
* `RingHom.natCard_isNilpotent_eq_mul_natCard_ker`: `#Nil(R) = #Nil(S) · #ker f`.
* `RingHom.natCard_units_eq_mul_natCard_ker`: `#Rˣ = #Sˣ · #ker f` for a surjective local ring
  homomorphism.
* `RingHom.natCard_isNilpotent_mul_natCard_units`: the cross-multiplied ratio identity
  `#Nil(R) · #Sˣ = #Rˣ · #Nil(S)`.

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

/-- A surjective ring homomorphism whose kernel consists of nilpotent elements is local: its
kernel, a nil left ideal, lies in the Jacobson radical. -/
theorem isLocalHom_of_forall_mem_ker_isNilpotent (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) : IsLocalHom f :=
  TauCeti.Ring.isLocalHom_of_ker_le_jacobson hfs fun _ hx ↦
    TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ hf _ ((ker f).mul_mem_left y hx)

/-- The kernel of a ring homomorphism, read as an ideal or as the kernel of the underlying additive
homomorphism, has the same cardinality. -/
private theorem natCard_ker_toAddMonoidHom :
    Nat.card f.toAddMonoidHom.ker = Nat.card (ker f) :=
  Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by simp [mem_ker]

/-- **Nilpotents along a nil kernel.** For a surjective ring homomorphism `f : R →+* S` whose
kernel consists of nilpotent elements, `#Nil(R) = #Nil(S) · #ker f`: the nilpotent elements of `R`
are the preimage of those of `S`, and each fibre of `f` is a coset of its kernel. -/
theorem natCard_isNilpotent_eq_mul_natCard_ker (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) :
    Nat.card {a : R // IsNilpotent a} = Nat.card {b : S // IsNilpotent b} * Nat.card (ker f) := by
  rw [← natCard_ker_toAddMonoidHom]
  calc Nat.card {a : R // IsNilpotent a}
      = Nat.card (f.toAddMonoidHom ⁻¹' {b | IsNilpotent b}) :=
        Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ (f.isNilpotent_map_iff hf).symm
    _ = Nat.card {b : S // IsNilpotent b} * Nat.card f.toAddMonoidHom.ker :=
        AddMonoidHom.natCard_preimage_of_surjective f.toAddMonoidHom hfs _

/-- **Units along a local surjection.** For a surjective local ring homomorphism `f : R →+* S`,
`#Rˣ = #Sˣ · #ker f`: the units of `R` are the preimage of those of `S`, and each fibre of `f` is a
coset of its kernel. -/
theorem natCard_units_eq_mul_natCard_ker [IsLocalHom f] (hfs : Function.Surjective f) :
    Nat.card Rˣ = Nat.card Sˣ * Nat.card (ker f) := by
  rw [← natCard_ker_toAddMonoidHom]
  calc Nat.card Rˣ
      = Nat.card (f.toAddMonoidHom ⁻¹' IsUnit.submonoid S) :=
        Nat.card_congr <| Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans <|
          Equiv.subtypeEquivRight fun a ↦ by simp [IsUnit.mem_submonoid_iff, isUnit_map_iff]
    _ = Nat.card (IsUnit.submonoid S) * Nat.card f.toAddMonoidHom.ker :=
        AddMonoidHom.natCard_preimage_of_surjective f.toAddMonoidHom hfs _
    _ = Nat.card Sˣ * Nat.card f.toAddMonoidHom.ker := by
        rw [Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv]

/-- **The radical factor cancels.** For a surjective ring homomorphism `f : R →+* S` whose kernel
consists of nilpotent elements, `#Nil(R) · #Sˣ = #Rˣ · #Nil(S)`; when `R` is finite this says
`#Nil(R) / #Rˣ = #Nil(S) / #Sˣ`. -/
theorem natCard_isNilpotent_mul_natCard_units (hfs : Function.Surjective f)
    (hf : ∀ x ∈ ker f, IsNilpotent x) :
    Nat.card {a : R // IsNilpotent a} * Nat.card Sˣ =
      Nat.card Rˣ * Nat.card {b : S // IsNilpotent b} := by
  have := f.isLocalHom_of_forall_mem_ker_isNilpotent hfs hf
  rw [f.natCard_isNilpotent_eq_mul_natCard_ker hfs hf, f.natCard_units_eq_mul_natCard_ker hfs]
  ring

end RingHom
