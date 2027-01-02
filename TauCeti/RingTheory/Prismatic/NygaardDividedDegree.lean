/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowerAlgebra.RankOneFiltration
public import TauCeti.RingTheory.Prismatic.Nygaard

/-!
# The graded Nygaard comparison with finite divided power degrees

Suppose that an embedding of the ordinary divided power algebra into the reduction
identifies its finite degrees with the images of divided Frobenius. Then each graded
piece is linearly isomorphic to the corresponding finite degree, with the scalar
action specified by the coefficient map. These identifications respect products.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal DividedPowerAlgebra

variable {B S : Type*} [CommRing B] [CommRing S] (φ : B →+* B) {d : B}
  (hd : IsRegular d) [Algebra S (B ⧸ span {d})] (ρ : B →+* S)
  (hρ : ∀ b, algebraMap S (B ⧸ span {d}) (ρ b) = Ideal.Quotient.mk _ (φ b))
  (F : DividedPowerAlgebra S S →ₐ[S] B ⧸ span {d}) (hi : Function.Injective F)

local notation "J" => span {(d : B)}
local notation "R" => B ⧸ J
local notation "D" => DividedPowerAlgebra S S

include hρ hi in
/-- Lifting the divided Frobenius image through an injective divided power map
gives a linear identification, determined by its composite with the embedding. -/
theorem exists_grEquivDegreeLE (n : ℕ)
    (h : (↑(Submodule.map F.toLinearMap (degreeLE S n)) : Set R) =
      Set.range (grDividedFrobenius φ hd n)) :
    letI : Module B (degreeLE S n) := Module.compHom _ ρ
    ∃ E : gr φ J n ≃ₗ[B] degreeLE S n,
      ∀ x, F (E x) = grDividedFrobenius φ hd n x := by
  let : Module B (degreeLE S n) := Module.compHom _ ρ
  have hval : ∀ x, ∃ z : degreeLE S n, F z = grDividedFrobenius φ hd n x := by
    intro x
    have hx := Set.mem_range_self (f := grDividedFrobenius φ hd n) x
    rw [← h] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact ⟨⟨y, hy⟩, he⟩
  choose e he using hval
  let L : gr φ J n →ₗ[B] degreeLE S n :=
    { toFun := e
      map_add' := fun x y ↦ by
        apply Subtype.ext
        apply hi
        rw [Submodule.coe_add, map_add, he, he, he, map_add]
      map_smul' := fun a x ↦ by
        apply Subtype.ext
        apply hi
        change F (e (a • x)) = F (ρ a • (e x : D))
        rw [he, map_smulₛₗ, map_smul, he, Algebra.smul_def, Algebra.smul_def, hρ,
          Ideal.Quotient.algebraMap_eq] }
  have hL : Function.Bijective L := by
    constructor
    · intro x y hxy
      exact grDividedFrobenius_injective φ hd n
        ((he x).symm.trans ((congrArg (fun z : degreeLE S n ↦ F z) hxy).trans (he y)))
    intro y
    have hy : F y ∈ Set.range (grDividedFrobenius φ hd n) := by
      rw [← h]
      exact ⟨y, y.property, rfl⟩
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext (hi ((he x).trans hx))⟩
  exact ⟨LinearEquiv.ofBijective L hL, he⟩

include hi in
/-- Compatibility on homogeneous representatives is forced by injectivity of
the embedding, even when several distinct grades have overlapping images. -/
theorem grDegreeLE_mul (E : ∀ n, gr φ J n → D)
    (hE : ∀ n x, F (E n x) = grDividedFrobenius φ hd n x)
    {i j : ℕ} {x y : B} (hx : x ∈ fil φ J i) (hy : y ∈ fil φ J j) :
    E (i + j) (Submodule.Quotient.mk ⟨x * y, mul_mem_fil hx hy⟩) =
      E i (Submodule.Quotient.mk ⟨x, hx⟩) * E j (Submodule.Quotient.mk ⟨y, hy⟩) := by
  apply hi
  rw [map_mul, hE, hE, hE, grDividedFrobenius_mk, grDividedFrobenius_mk,
    grDividedFrobenius_mk, dividedFrobenius_mul hd hx hy]
  rfl

include hi in
/-- Lifted coordinates at one degree are unique. -/
theorem grDegreeLE_unique {n : ℕ} {E E' : gr φ J n → D}
    (hE : ∀ x, F (E x) = grDividedFrobenius φ hd n x)
    (hE' : ∀ x, F (E' x) = grDividedFrobenius φ hd n x) : E = E' :=
  funext fun x ↦ hi ((hE x).trans (hE' x).symm)

end TauCeti.Prismatic.Nygaard
