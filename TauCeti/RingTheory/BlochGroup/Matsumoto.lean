/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
public import TauCeti.RingTheory.BlochGroup.Basic
public import TauCeti.RingTheory.MilnorK.SteinbergPairing
import TauCeti.FieldTheory.MilnorK.FiniteField

/-!
# The cokernel of the Bloch boundary is `K₂`

Let `F` be a field and write `U(F) = Additive Fˣ`. The degree-two symbol group
`TauCeti.SymbolGroup F` is the tensor square `U(F) ⊗ U(F)` modulo the Steinberg relations
`a ⊗ (1 - a)`; it is the Milnor group `K₂ᴹ(F)` (`TauCeti.MilnorK.degreeTwoEquiv`), which by
Matsumoto's theorem is `K₂(F)`, so we write `K₂(F)` for it below. Its symbols are skew-symmetric,
`{a, b} + {b, a} = 0`, so `a ∧ b ↦ {a, b}` is a well-defined surjection
`antisymSquare ℤ U(F) → SymbolGroup F` from the antisymmetric tensor cokernel
(`TauCeti.antisymSquare.toSymbolGroup`).

The Steinberg relations are exactly the boundaries `∂[a] = a ∧ (1 - a)` of the symbols of the
pre-Bloch group. Hence the cokernel of the Bloch boundary `∂ : P(F) → antisymSquare ℤ U(F)` is
the symbol group (`TauCeti.preBloch.quotientRangeBoundaryEquiv`), and together with the
definition of the Bloch group `B(F)` as the kernel of `∂`
(`TauCeti.blochGroup.exact_subtype_boundary`) this gives Suslin's exact sequence

`0 → B(F) → P(F) → antisymSquare ℤ U(F) → K₂(F) → 0`.

Since `K₂` of a finite field vanishes, the Bloch boundary of a finite field is
surjective (`TauCeti.preBloch.boundary_surjective`).

Following the diagonal map `Fˣ/Fˣ² → antisymSquare ℤ U(F)`, `a ↦ a ∧ a`, by `toSymbolGroup` gives
the homomorphism `Fˣ/Fˣ² → K₂(F)`, `a ↦ {a, a} = {-1, a}` (`TauCeti.SymbolGroup.negOneSymbol`).

## Main definitions

* `TauCeti.antisymSquare.toSymbolGroup F`: the surjection
  `antisymSquare ℤ (Additive Fˣ) →ₗ[ℤ] SymbolGroup F`, `a ∧ b ↦ {a, b}`.
* `TauCeti.preBloch.quotientRangeBoundaryEquiv F`: the cokernel of the Bloch boundary is
  isomorphic to `SymbolGroup F`.
* `TauCeti.SymbolGroup.negOneSymbol F`: the homomorphism `Fˣ/Fˣ² → K₂(F)`, `a ↦ {-1, a}`.

## Main results

* `TauCeti.preBloch.exact_boundary_toSymbolGroup`: `P(F) → antisymSquare ℤ (Additive Fˣ) → K₂(F)`
  is exact.
* `TauCeti.antisymSquare.toSymbolGroup_surjective`: the map onto `K₂(F)` is surjective.
* `TauCeti.antisymSquare.toSymbolGroup_map`: naturality in field homomorphisms.
* `TauCeti.preBloch.boundary_surjective`: over a finite field, the Bloch boundary is surjective.
* `TauCeti.SymbolGroup.negOneSymbol_elementaryTwoQuotientMk`: `Fˣ/Fˣ² → K₂(F)` sends the class of
  `a` to `{-1, a}`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, Definition 5.1 and the exact sequence following it.
* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. **183** (1991),
  217–239.
-/

public section

open Additive

namespace TauCeti

/-! ### The map onto the symbol group -/

namespace antisymSquare

variable (F : Type*) [Field F]

/-- The map `antisymSquare ℤ (Additive Fˣ) → SymbolGroup F`, `a ∧ b ↦ {a, b}`, from the
antisymmetric tensor cokernel of the units of a field onto Matsumoto's presentation of `K₂(F)`.
It is well defined because the symbols of a field are skew-symmetric. Its kernel is the range of
the Bloch boundary (`TauCeti.preBloch.exact_boundary_toSymbolGroup`). -/
noncomputable def toSymbolGroup : antisymSquare ℤ (Additive Fˣ) →ₗ[ℤ] SymbolGroup F :=
  lift (LinearMap.mk₂ ℤ (fun a b : Additive Fˣ => SymbolGroup.symbol a.toMul b.toMul)
      (fun _ _ _ => by simp only [toMul_add, SymbolGroup.symbol_mul_left])
      (fun _ _ _ => by simp only [toMul_zsmul, SymbolGroup.symbol_zpow_left])
      (fun _ _ _ => by simp only [toMul_add, SymbolGroup.symbol_mul_right])
      (fun _ _ _ => by simp only [toMul_zsmul, SymbolGroup.symbol_zpow_right]))
    fun a b => by
      rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply]
      exact SymbolGroup.symbol_add_symbol_swap a.toMul b.toMul

variable {F}

/-- The map onto the symbol group sends `a ∧ b` to the symbol `{a, b}`. -/
@[simp]
theorem toSymbolGroup_mk (a b : Fˣ) :
    toSymbolGroup F (mk ℤ _ (ofMul a) (ofMul b)) = SymbolGroup.symbol a b := by
  simp [toSymbolGroup]

/-- Every element of the symbol group is the image of an element of the antisymmetric tensor
cokernel. -/
theorem toSymbolGroup_surjective : Function.Surjective (toSymbolGroup F) := by
  intro x
  induction x using SymbolGroup.induction_on with
  | symbol a b => exact ⟨mk ℤ _ (ofMul a) (ofMul b), toSymbolGroup_mk a b⟩
  | add x y hx hy =>
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨z + w, map_add _ z w⟩

/-- The map onto the symbol group commutes with the maps induced by a field homomorphism
`f : F →+* K`, on the antisymmetric tensor cokernels of the unit groups and on the symbol
groups. -/
theorem toSymbolGroup_comp_map {K : Type*} [Field K] (f : F →+* K) :
    toSymbolGroup K ∘ₗ map (Units.map (f : F →* K)).toAdditive.toIntLinearMap =
      SymbolGroup.map f ∘ₗ toSymbolGroup F := by
  ext a b
  obtain ⟨a, rfl⟩ := ofMul.surjective a
  obtain ⟨b, rfl⟩ := ofMul.surjective b
  simp [MonoidHom.toAdditive_apply_apply]

/-- The map onto the symbol group commutes with the maps induced by a field homomorphism, applied
to an element: see `TauCeti.antisymSquare.toSymbolGroup_comp_map`. -/
theorem toSymbolGroup_map {K : Type*} [Field K] (f : F →+* K)
    (z : antisymSquare ℤ (Additive Fˣ)) :
    toSymbolGroup K (map (Units.map (f : F →* K)).toAdditive.toIntLinearMap z) =
      SymbolGroup.map f (toSymbolGroup F z) :=
  congr($(toSymbolGroup_comp_map f) z)

/-- The diagonal map `G/G² → antisymSquare ℤ (Additive G)` sends the class of `g` to `g ∧ g`. -/
@[simp]
theorem diagModTwo_elementaryTwoQuotientMk {G : Type*} [CommGroup G] (g : G) :
    diagModTwo (Additive G) (elementaryTwoQuotientMk g) = mk ℤ _ (ofMul g) (ofMul g) := by
  rw [elementaryTwoQuotientMk_eq_mkQ, ← diag_apply]
  exact diagModTwo_mkQ (ofMul g)

end antisymSquare

/-! ### The symbol `{-1, a}` -/

section NegOneSymbol

variable (F : Type*) [Field F]

/-- The homomorphism `Fˣ/Fˣ² → K₂(F)`, `a ↦ {-1, a}`, into Matsumoto's presentation
`SymbolGroup F` of `K₂(F)` (`TauCeti.SymbolGroup.negOneSymbol_elementaryTwoQuotientMk`). It is
the diagonal map `a ↦ a ∧ a` followed by `a ∧ b ↦ {a, b}`, since `{a, a} = {-1, a}`. -/
noncomputable def SymbolGroup.negOneSymbol : ElementaryTwoQuotient Fˣ →+ SymbolGroup F :=
  (antisymSquare.toSymbolGroup F).toAddMonoidHom.comp (antisymSquare.diagModTwo (Additive Fˣ))

variable {F}

/-- The homomorphism `Fˣ/Fˣ² → K₂(F)` is the diagonal map followed by the map onto the symbol
group. -/
theorem antisymSquare.toSymbolGroup_diagModTwo (u : ElementaryTwoQuotient Fˣ) :
    antisymSquare.toSymbolGroup F (antisymSquare.diagModTwo (Additive Fˣ) u) =
      SymbolGroup.negOneSymbol F u :=
  (rfl)

/-- The homomorphism `Fˣ/Fˣ² → K₂(F)` sends the class of `a` to the symbol `{-1, a}`. -/
@[simp]
theorem SymbolGroup.negOneSymbol_elementaryTwoQuotientMk (a : Fˣ) :
    SymbolGroup.negOneSymbol F (elementaryTwoQuotientMk a) = SymbolGroup.symbol (-1) a := by
  rw [← antisymSquare.toSymbolGroup_diagModTwo,
    antisymSquare.diagModTwo_elementaryTwoQuotientMk, antisymSquare.toSymbolGroup_mk,
    SymbolGroup.symbol_self, SymbolGroup.isSteinbergPairing_symbol.map_neg_one_left]

end NegOneSymbol

/-! ### The cokernel of the boundary -/

namespace preBloch

variable {F : Type*} [Field F]

/-- The composite `P(F) → antisymSquare ℤ (Additive Fˣ) → K₂(F)` vanishes: the boundary of `[x]`
is `x ∧ (1 - x)`, whose symbol `{x, 1 - x}` is a Steinberg relation. -/
@[simp]
theorem toSymbolGroup_boundary (z : preBloch F) :
    antisymSquare.toSymbolGroup F (boundary F z) = 0 := by
  have h : (antisymSquare.toSymbolGroup F).toAddMonoidHom.comp (boundary F) = 0 :=
    hom_ext fun x hx => by
      obtain ⟨⟨X, rfl⟩, P, hP⟩ := mem_exceptionalUnits.1 hx
      have hXP : (X : F) + P = 1 := by rw [hP]; ring
      simp [boundary_preBlochSymbol_coe hXP, SymbolGroup.symbol_eq_zero_of_add_eq_one hXP]
  simpa using DFunLike.congr_fun h z

/-- The class of `a ∧ b` in the cokernel of the Bloch boundary, as a Steinberg pairing: it is
bimultiplicative, and for `a + b = 1` the wedge `a ∧ b` is the boundary of `[a]`. -/
private theorem isSteinbergPairing_mk_mk :
    IsSteinbergPairing fun a b : Fˣ =>
      (QuotientAddGroup.mk (antisymSquare.mk ℤ _ (ofMul a) (ofMul b)) :
        antisymSquare ℤ (Additive Fˣ) ⧸ (boundary F).range) where
  map_mul_left a₁ a₂ b := by simp
  map_mul_right a b₁ b₂ := by simp
  map_one_left b := by simp
  map_one_right a := by simp
  map_add_eq_one a b hab :=
    (QuotientAddGroup.eq_zero_iff _).2 ⟨preBlochSymbol (a : F), boundary_preBlochSymbol_coe hab⟩

variable (F) in
/-- **Matsumoto exactness of the Bloch boundary.** The cokernel of the Bloch boundary
`∂ : P(F) → antisymSquare ℤ (Additive Fˣ)` of a field is Matsumoto's presentation
`SymbolGroup F` of `K₂(F)`: the class of `a ∧ b` corresponds to the symbol `{a, b}`. -/
noncomputable def quotientRangeBoundaryEquiv :
    antisymSquare ℤ (Additive Fˣ) ⧸ (boundary F).range ≃+ SymbolGroup F where
  toFun := QuotientAddGroup.lift _ (antisymSquare.toSymbolGroup F).toAddMonoidHom <| by
    rintro _ ⟨z, rfl⟩
    exact toSymbolGroup_boundary z
  invFun := SymbolGroup.lift _ isSteinbergPairing_mk_mk
  left_inv x := by
    induction x using QuotientAddGroup.induction_on with | H z =>
    have h : (SymbolGroup.lift _ isSteinbergPairing_mk_mk) ∘ₗ antisymSquare.toSymbolGroup F =
        (QuotientAddGroup.mk' (boundary F).range).toIntLinearMap := by
      ext a b
      obtain ⟨a, rfl⟩ := ofMul.surjective a
      obtain ⟨b, rfl⟩ := ofMul.surjective b
      simp
    simpa using congr($h z)
  right_inv x := by
    induction x using SymbolGroup.induction_on with
    | symbol a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  map_add' := map_add _

/-- The isomorphism from the cokernel of the Bloch boundary sends the class of `z` to its image
under `TauCeti.antisymSquare.toSymbolGroup`. -/
@[simp]
theorem quotientRangeBoundaryEquiv_mk (z : antisymSquare ℤ (Additive Fˣ)) :
    quotientRangeBoundaryEquiv F z = antisymSquare.toSymbolGroup F z := by
  simp [quotientRangeBoundaryEquiv]

/-- The inverse isomorphism sends the symbol `{a, b}` to the class of `a ∧ b` in the cokernel of the
Bloch boundary. -/
@[simp]
theorem quotientRangeBoundaryEquiv_symm_symbol (a b : Fˣ) :
    (quotientRangeBoundaryEquiv F).symm (SymbolGroup.symbol a b) =
      antisymSquare.mk ℤ _ (ofMul a) (ofMul b) :=
  SymbolGroup.lift_symbol _ _ a b

/-- The sequence `P(F) → antisymSquare ℤ (Additive Fˣ) → K₂(F)` is exact: an element of the
antisymmetric tensor cokernel of the units of a field is a Bloch boundary exactly when its symbol
in `K₂(F)` vanishes. -/
theorem exact_boundary_toSymbolGroup :
    Function.Exact (boundary F) (antisymSquare.toSymbolGroup F) := fun z => by
  rw [← quotientRangeBoundaryEquiv_mk, (quotientRangeBoundaryEquiv F).map_eq_zero_iff,
    QuotientAddGroup.eq_zero_iff z]
  exact AddMonoidHom.mem_range

/-- Over a finite field the Bloch boundary is surjective, since `K₂` of a finite field vanishes. -/
theorem boundary_surjective [Finite F] : Function.Surjective (boundary F) := fun z =>
  (exact_boundary_toSymbolGroup z).1 (Subsingleton.elim _ _)

end preBloch

end TauCeti
