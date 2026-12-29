/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.Twisted.Teichmuller

import TauCeti.RingTheory.Flat.NonZeroDivisors

/-!
# Uniqueness by naturality for twisted Witt vectors

Over an algebra with uniformizer torsion, equality of ghosts need not imply equality of
vectors. Naturality allows one to compare proposed constructions over a polynomial algebra
first, where the uniformizer is regular.

* `Equiv.algEquivOfGhostMap` shows that the coordinate identification
  is an algebra equivalence if `π` is regular on the source coefficient algebra `P`,
  the source ghosts form an algebra map, and specialization is a surjective algebra map
  acting coordinatewise.
* `TwistedRamifiedWittVector.eq_ramifiedEquiv_of_naturality` characterizes the comparison
  with ordinary ramified Witt vectors by its ghosts and naturality.
* `RamifiedWittVector.eq_twistedTeichmuller_of_naturality` similarly characterizes the
  twisted representatives, without requiring multiplicativity or a zero constant term.

See Fargues and Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
§1.2.1, Propositions 1.2.4 and 1.2.7.
-/

public section

namespace TauCeti

open IsLocalRing MvPolynomial

variable {O : Type*} [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] {π : O}
  [Fact (maximalIdeal O = Ideal.span {π})] [Fact (π ∈ nonZeroDivisors O)] {Q : Polynomial O}
  [Fact (Q.map (Ideal.Quotient.mk (Ideal.span {π})) = Polynomial.X ^ Nat.card (ResidueField O))]
  {A : Type*} [CommRing A] [Algebra O A]

local notation "TW" => TwistedRamifiedWittVector π Q
local notation "W" => RamifiedWittVector π

namespace TwistedRamifiedWittVector

section Algebra

variable {P : Type*} [CommRing P] [Algebra O P] {B C : Type*}
  [Semiring B] [Algebra O B] [Semiring C] [Algebra O C]
  (e : B ≃ TwistedRamifiedWittVector π Q A) (u : C → TwistedRamifiedWittVector π Q P)
  (g : C →ₐ[O] (ℕ → P))
  (f : P →ₐ[O] A) (p : C →ₐ[O] B)
  (hπ : algebraMap O P π ∈ nonZeroDivisors P)
  (hg : ∀ x, ghostMap (u x) = g x)
  (hp : Function.Surjective p) (hnat : ∀ x, e (p x) = map f (u x))

/-- Uniqueness of the natural twisted Witt algebra structure in given coordinates.

Let `C` and `B` be proposed models over `P` and `A`, with coordinate maps `u` and `e`.
Suppose `π` is regular on `P`, the ghosts of `u` form an algebra map, and specialization
`p : C →ₐ[O] B` is surjective and acts coordinatewise via `f`. Then `e` preserves the algebra
operations, even when `π` is a zero divisor in `A`.

For a natural structure on sequences take `P = MvPolynomial A O` and evaluate each
variable at its index. The resulting map on sequences is surjective by lifting each
coordinate to the corresponding variable. No ghost condition on `B` is necessary. -/
noncomputable def _root_.Equiv.algEquivOfGhostMap : B ≃ₐ[O] TW A where
  toEquiv := e
  map_add' a b := by
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    have hu : u (x + y) = u x + u y := by
      apply ghostMap_injective hπ
      simp only [hg, map_add]
    rw [← map_add]
    simp only [Equiv.toFun_as_coe, hnat, hu]
    exact map_add _ _ _
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := hp a
    obtain ⟨y, rfl⟩ := hp b
    have hu : u (x * y) = u x * u y := by
      apply ghostMap_injective hπ
      simp only [hg, map_mul]
    rw [← map_mul]
    simp only [Equiv.toFun_as_coe, hnat, hu]
    exact map_mul _ _ _
  map_smul' r a := by
    obtain ⟨x, rfl⟩ := hp a
    have hu : u (r • x) = r • u x := by
      apply ghostMap_injective hπ
      simp only [hg, map_smul]
    rw [← map_smul]
    simp only [Equiv.toFun_as_coe, hnat, hu]
    exact map_smul _ _ _

@[simp]
theorem _root_.Equiv.algEquivOfGhostMap_apply (x : B) :
    e.algEquivOfGhostMap u g f p hπ hg hp hnat x = e x :=
  (rfl)

@[simp]
theorem _root_.Equiv.algEquivOfGhostMap_symm_apply (x : TW A) :
    (e.algEquivOfGhostMap u g f p hπ hg hp hnat).symm x = e.symm x :=
  (rfl)

end Algebra

/-- A natural comparison to ramified Witt vectors preserving universal ghosts must be
`ramifiedEquiv`. It suffices to check ghosts on the vector of independent variables
and naturality for its specializations. -/
theorem eq_ramifiedEquiv_of_naturality
    (c : TW A → W A) (v : W (MvPolynomial ℕ O))
    (hghost : ∀ n, RamifiedWittVector.ghostComponent n v = twistedGhost π Q n X)
    (hnat : ∀ f : MvPolynomial ℕ O →ₐ[O] A,
      c (map f (mk X)) = RamifiedWittVector.map f v) :
    c = ⇑ramifiedEquiv := by
  simp only [RamifiedWittVector.ghostComponent_apply] at hghost
  have hv := eq_ramifiedOfTwistedPoly (π := π) (Q := Q) (s := v.coeff) hghost
  funext x
  have hx : map (aeval x.coeff) (mk X : TW (MvPolynomial ℕ O)) = x := by
    ext n
    simp
  have hc := hnat (aeval x.coeff)
  rw [hx] at hc
  rw [hc]
  ext n
  rw [RamifiedWittVector.coeff_map, hv, coeff_ramifiedEquiv]

end TwistedRamifiedWittVector

namespace RamifiedWittVector

/-- A natural lift whose ghosts on the universal input are the iterates of `Q`
is the twisted Teichmüller lift on every coefficient algebra, including torsion inputs. -/
theorem eq_twistedTeichmuller_of_naturality (t : A → W A) (v : W (MvPolynomial Unit O))
    (hghost : ∀ n, ghostComponent n v = (fun b ↦ Polynomial.aeval b Q)^[n] (X ()))
    (hnat : ∀ f : MvPolynomial Unit O →ₐ[O] A, t (f (X ())) = map f v) :
    t = twistedTeichmuller Q := by
  have hv := eq_twistedTeichmuller_of_ghostComponent
    (Module.Flat.algebraMap_mem_nonZeroDivisors Fact.out) hghost
  funext a
  simpa only [hv, map_twistedTeichmuller, aeval_X] using hnat (aeval fun _ ↦ a)

end RamifiedWittVector

end TauCeti
