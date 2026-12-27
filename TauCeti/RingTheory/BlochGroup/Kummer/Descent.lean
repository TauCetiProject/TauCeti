/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Kummer.Exponent
public import TauCeti.RingTheory.BlochGroup.Exterior
public import TauCeti.RingTheory.BlochGroup.Kummer.Hom
public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Exterior
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.Algebra.Ring.CyclicDilog.ConnectingCocycle
import TauCeti.FieldTheory.Kummer.Degree

/-!
# Descent of the Kummer homomorphism

Let `n` be odd, let `ζ ∈ L` be a primitive `n`-th root of unity and let `E/L` be an extension in
which every unit of `F` has an `n`-th root; for a field `F` and `L = F(ζ)` the smallest such
extension is the Kummer extension `L(a ^ (1 / n) : a ∈ Fˣ)`. The Kummer homomorphism
`TauCeti.preBloch.kummerHom` sends `[X]` to the Kummer value `P_ζ(X) ∈ Eˣ ⧸ (Eˣ) ^ n`. Its values
are fixed by `Gal(E/L)`, and the obstruction to their descent to `Lˣ ⧸ (Lˣ) ^ n` is their image
under the connecting homomorphisms `H⁰(Eˣ ⧸ (Eˣ) ^ n) → H²(μ_n)`. This file computes the
obstruction: it is the cup product realization of the exterior boundary. Write `κ σ a ∈ ℤ/n` for the
Kummer exponent, with `σ (a ^ (1 / n)) = ζ ^ κ σ a * a ^ (1 / n)`, and
`⟨σ, τ⟩(a ∧ b) = κ σ a * κ τ b - κ τ a * κ σ b` on `⋀² Fˣ`
(`IsPrimitiveRoot.kummerExteriorPairing`). Then the value at `z ∈ P(F)` gives the cocycle
`(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(δ z) / 2)` in the sense of `TauCeti.IsConnectingCocycle`, where `δ z` is the
image of the boundary of `z` in `⋀² Fˣ` (`TauCeti.preBloch.isConnectingCocycle_kummerHom`). For a
symbol `[X]` this is the alternating form of the cup product of the Kummer characters of `X` and
`1 - X` (`TauCeti.isConnectingCocycle_kummerValue_of_odd`).

On the exterior Bloch group, and so on the Bloch group, the cocycle is trivial, and for Galois `E/L`
Hilbert 90 lets the values descend to classes of elements of `Lˣ`. If `Gal(E/L)` is commutative,
the vanishing of all the pairings `⟨σ, τ⟩(δ z)` is also necessary for descent. The same holds for
the Kummer homomorphism on the extended pre-Bloch group, for formal combinations of points of the
projective line and the projective exterior Bloch group; there the degenerate symbols
`[1]`, `[0]` and `[∞]` have values `1`, `P_ζ(0) = [D_ζ(1)⁻¹]` and `P_ζ(0)⁻¹`. These are classes of
elements of `Lˣ`, and the three symbols have boundary zero.

The computation for one symbol holds in any extension containing the `n`-th roots of `X` and of
`1 - X`, for instance a finite one. It is compatible with restriction to such witnesses. Let `K` be
a subextension of `E` that is normal over `L`. The cocycles computed in `K` inflate to `E`
(`TauCeti.IsConnectingCocycle.inflation`), and the Kummer exponents of `σ ∈ Gal(E/L)` can be read
off from its restriction to `K` on elements with roots in `K`
(`IsPrimitiveRoot.kummerExponent_eq_iff_restrictNormalHom`). If `K` contains the `n`-th roots of the
units of a subring `F'` of `F`, the cocycle of `z ∈ P(F')` computed in `K`
inflates to the cocycle of the image of `z` in `P(F)`
(`TauCeti.preBloch.kummerExteriorPairing_boundary_restrictNormalHom`).

## Main results

* `TauCeti.isConnectingCocycle_kummerValueOfPow`: the cocycle of a symbol `[u]`, `u + v = 1`, is
  `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(u ∧ v) / 2)`.
* `TauCeti.preBloch.isConnectingCocycle_kummerHom`: the cocycle of the value at `z ∈ P(F)` is
  `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(δ z) / 2)`.
* `TauCeti.preBloch.kummerExteriorPairing_boundary_restrictNormalHom`,
  `TauCeti.preBloch.isConnectingCocycle_kummerHom_map`: the cocycle computed in a normal
  subextension inflates to the cocycle in `E`.
* `TauCeti.preBloch.kummerHom_mem_range_powerClassMap_of_mem_exteriorBlochGroup`,
  `TauCeti.preBloch.kummerHom_mem_range_powerClassMap_of_mem_blochGroup`: descent on the exterior
  Bloch group and on the Bloch group.
* `TauCeti.preBloch.kummerHom_mem_range_powerClassMap_iff`: for commutative `Gal(E/L)`, the
  descent criterion.
* `TauCeti.extendedPreBloch.isConnectingCocycle_kummerHom_mk`,
  `TauCeti.extendedPreBloch.kummerHom_mem_range_powerClassMap_of_mem_projExteriorBlochGroup`,
  `TauCeti.extendedPreBloch.kummerHom_mk_mem_range_powerClassMap_iff`: the same on the projective
  line.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Lemma 2.3 and
  Proposition 2.5.
-/

public section

open Additive OnePoint

namespace TauCeti

open antisymSquare

variable {F L E : Type*} [Field L] [Field E] [Algebra L E] {n : ℕ} [NeZero n] {ζ : Lˣ}

section Ring

variable [CommRing F] [Algebra F L] [Algebra F E] [IsScalarTower F L E]

/-- **The connecting cocycle of a Kummer value is the cup product of its boundary.** Let `n` be odd,
`ζ ∈ L` a primitive `n`-th root of unity and `E/L` an extension in which every unit of `F` has an
`n`-th root. For units `u, v` of `F` with `u + v = 1`, the Kummer value `P_ζ(u)` gives the cocycle
`(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(u ∧ v) / 2)` of the Kummer pairing. -/
theorem isConnectingCocycle_kummerValueOfPow (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) {u v : Fˣ}
    (huv : (u : F) + v = 1) :
    IsConnectingCocycle n (kummerValueOfPow n (algebraMap L E ζ) (u : F)) fun σ τ ↦
      (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ
        (exteriorPower.ιMulti ℤ 2 ![ofMul u, ofMul v]))).toMul := by
  have hv : (v : F) = 1 - u := eq_sub_of_add_eq' huv
  obtain ⟨x, hx⟩ := hE u u.isUnit
  obtain ⟨w, hw⟩ := hE v v.isUnit
  have hw' : w ^ n = 1 - x ^ n := by rw [hw, hx, hv, map_sub, map_one]
  have hX : x ^ n ≠ 1 := fun h ↦ (v.isUnit.map (algebraMap F E)).ne_zero <| by
    rw [← hw, hw', h, sub_self]
  have hx0 : x ≠ 0 := ne_zero_of_pow_eq_algebraMap hx
  rw [kummerValueOfPow_eq_kummerValue hζ.algebraMap_units.pow_eq_one hx (hv ▸ hw)]
  convert isConnectingCocycle_kummerValue_of_odd hn hζ hx0 hX hw'
    (hζ.isLocallyConstant_kummerExponent hE (ofMul u))
    (hζ.isLocallyConstant_kummerExponent hE (ofMul v))
    (fun σ ↦ hζ.apply_eq_rootHom_kummerExponent_mul hE σ hx)
    (fun σ ↦ hζ.apply_eq_rootHom_kummerExponent_mul hE σ hw) using 1
  funext σ τ
  rw [IsPrimitiveRoot.kummerExteriorPairing_ιMulti]

namespace preBloch

/-- **The connecting cocycle of the Kummer homomorphism.** For odd `n`, a primitive `n`-th root of
unity `ζ ∈ L` and an extension `E/L` in which every unit of `F` has an `n`-th root, the value of the
Kummer homomorphism at `z ∈ P(F)` gives the cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(δ z) / 2)`, where `δ z`
is the image in `⋀² Fˣ` of the boundary of `z` and `⟨σ, τ⟩` is the Kummer pairing. -/
theorem isConnectingCocycle_kummerHom (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) (z : preBloch F) :
    IsConnectingCocycle n
      (kummerHom (hζ.algebraMap_units (A := E)).pow_eq_one hE z).toMul fun σ τ ↦
      (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ
        (toExterior ℤ _ (boundary F z)))).toMul := by
  have hζ' : algebraMap L E ζ ^ n = 1 := hζ.algebraMap_units.pow_eq_one
  let H : AddSubgroup (preBloch F) :=
    { carrier := {z | IsConnectingCocycle n (kummerHom hζ' hE z).toMul fun σ τ ↦
        (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ
          (toExterior ℤ _ (boundary F z)))).toMul}
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, map_zero, toMul_zero] using
          hζ.isConnectingCocycle_one_kummerExteriorPairing_zero hE
      add_mem' := fun {a b} ha hb ↦ by
        simpa only [Set.mem_ofPred_eq, map_add, toMul_add] using
          hζ.isConnectingCocycle_mul_kummerExteriorPairing_add hE ha hb
      neg_mem' := fun {a} ha ↦ by
        simpa only [Set.mem_ofPred_eq, map_neg, toMul_neg] using
          hζ.isConnectingCocycle_inv_kummerExteriorPairing_neg hE ha }
  suffices hH : H = ⊤ from (hH ▸ AddSubgroup.mem_top z : z ∈ H)
  refine eq_top_of_forall_preBlochSymbol_mem fun X hX ↦ ?_
  obtain ⟨hX0, hX1⟩ := mem_exceptionalUnits.1 hX
  have huv : (hX0.unit : F) + hX1.unit = 1 := by simp
  simp only [H, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  rw [kummerHom_preBlochSymbol _ _ hX, toMul_ofMul, ← hX0.unit_spec,
    toExterior_boundary_preBlochSymbol_coe huv]
  exact isConnectingCocycle_kummerValueOfPow hn hζ hE huv

/-- **Restriction to a subextension.** Let `K` be an intermediate field of `E/L`, normal over `L`,
and let `f : F' → F` be a homomorphism of rings over `L` such that every unit of `F'` has an `n`-th
root in `K`. For `z ∈ P(F')`, the pairing of the restrictions of `σ, τ ∈ Gal(E/L)` to `K` with the
boundary of `z` is the pairing of `σ` and `τ` with the boundary of the image of `z` in `P(F)`. -/
theorem kummerExteriorPairing_boundary_restrictNormalHom (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) {F' : Type*} [CommRing F']
    [Algebra F' L] {K : IntermediateField L E} [Normal L K] [Algebra F' K] [IsScalarTower F' L K]
    (hK : ∀ a : F', IsUnit a → ∃ x : K, x ^ n = algebraMap F' K a) {f : F' →+* F}
    (hf : (algebraMap F L).comp f = algebraMap F' L) (σ τ : Gal(E/L)) (z : preBloch F') :
    hζ.kummerExteriorPairing hK (AlgEquiv.restrictNormalHom K σ) (AlgEquiv.restrictNormalHom K τ)
        (toExterior ℤ _ (boundary F' z)) =
      hζ.kummerExteriorPairing hE σ τ (toExterior ℤ _ (boundary F (map f z))) := by
  rw [hζ.kummerExteriorPairing_restrictNormalHom hE hK hf, boundary_map, toExterior_map]

/-- **Compatibility with finite witnesses.** In the situation of
`TauCeti.preBloch.kummerExteriorPairing_boundary_restrictNormalHom`, with `n` odd, the inflation of
the connecting cocycle of `z ∈ P(F')` computed in `K` arises from the value of the Kummer
homomorphism at the image of `z` in `P(F)`. -/
theorem isConnectingCocycle_kummerHom_map (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a) {F' : Type*} [CommRing F']
    [Algebra F' L] {K : IntermediateField L E} [Normal L K] [Algebra F' K] [IsScalarTower F' L K]
    (hK : ∀ a : F', IsUnit a → ∃ x : K, x ^ n = algebraMap F' K a) {f : F' →+* F}
    (hf : (algebraMap F L).comp f = algebraMap F' L) (z : preBloch F') :
    IsConnectingCocycle n
      (kummerHom (hζ.algebraMap_units (A := E)).pow_eq_one hE (map f z)).toMul fun σ τ ↦
      (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hK (AlgEquiv.restrictNormalHom K σ)
        (AlgEquiv.restrictNormalHom K τ) (toExterior ℤ _ (boundary F' z)))).toMul := by
  simpa only [kummerExteriorPairing_boundary_restrictNormalHom hζ hE hK hf] using
    isConnectingCocycle_kummerHom hn hζ hE (map f z)

/-- **Descent on the exterior Bloch group.** For odd `n` and a Galois extension `E/L`, the Kummer
homomorphism sends the exterior Bloch group of `F` to classes of elements of `Lˣ`. -/
theorem kummerHom_mem_range_powerClassMap_of_mem_exteriorBlochGroup [IsGalois L E] (hn : Odd n)
    (hζ : IsPrimitiveRoot ζ n) (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)
    {z : preBloch F} (hz : z ∈ exteriorBlochGroup F) :
    (kummerHom (hζ.algebraMap_units (A := E)).pow_eq_one hE z).toMul ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range :=
  hζ.mem_range_of_isConnectingCocycle_kummerExteriorPairing hE
    (isConnectingCocycle_kummerHom hn hζ hE z) fun σ τ ↦ by
      rw [mem_exteriorBlochGroup.1 hz, map_zero]

/-- **Descent on the Bloch group.** For odd `n` and a Galois extension `E/L`, the Kummer
homomorphism sends the Bloch group of `F` to classes of elements of `Lˣ`. -/
theorem kummerHom_mem_range_powerClassMap_of_mem_blochGroup [IsGalois L E] (hn : Odd n)
    (hζ : IsPrimitiveRoot ζ n) (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)
    {z : preBloch F} (hz : z ∈ blochGroup F) :
    (kummerHom (hζ.algebraMap_units (A := E)).pow_eq_one hE z).toMul ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range :=
  kummerHom_mem_range_powerClassMap_of_mem_exteriorBlochGroup hn hζ hE
    (blochGroup_le_exteriorBlochGroup F hz)

/-- **The descent criterion.** For odd `n` and a Galois extension `E/L` with commutative group, the
value of the Kummer homomorphism at `z ∈ P(F)` is the class of an element of `Lˣ` exactly when the
image `δ z` of the boundary of `z` in `⋀² Fˣ` pairs to zero with all `σ, τ ∈ Gal(E/L)`. -/
theorem kummerHom_mem_range_powerClassMap_iff [IsGalois L E] [IsMulCommutative Gal(E/L)]
    (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)
    (z : preBloch F) :
    (kummerHom (hζ.algebraMap_units (A := E)).pow_eq_one hE z).toMul ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range ↔
      ∀ σ τ, hζ.kummerExteriorPairing hE σ τ (toExterior ℤ _ (boundary F z)) = 0 :=
  hζ.mem_range_iff_of_isConnectingCocycle_kummerExteriorPairing hE hn
    (isConnectingCocycle_kummerHom hn hζ hE z)

end preBloch

end Ring

section Field

variable [Field F] [Algebra F L] [Algebra F E] [IsScalarTower F L E]

namespace extendedPreBloch

open FreeAddCommGroup

/-- **The connecting cocycle of the Kummer homomorphism on the projective line.** For odd `n`, a
primitive `n`-th root of unity `ζ ∈ L` and an extension `E/L` in which every nonzero element of `F`
has an `n`-th root, the value of the Kummer homomorphism at the class of `α ∈ ℤ[ℙ¹(F)]` gives the
cocycle `(σ, τ) ↦ ζ ^ (⟨σ, τ⟩(δ α) / 2)`, where `δ α` is the exterior boundary of `α` and `⟨σ, τ⟩`
is the Kummer pairing. -/
theorem isConnectingCocycle_kummerHom_mk (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)
    (α : FreeAddCommGroup (OnePoint F)) :
    IsConnectingCocycle n
      (kummerHom hn (hζ.algebraMap_units (A := E)).pow_eq_one hE (mk F α)).toMul fun σ τ ↦
      (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ (projExteriorBoundary F α))).toMul := by
  have hζ' : algebraMap L E ζ ^ n = 1 := hζ.algebraMap_units.pow_eq_one
  have h0 : IsConnectingCocycle n (kummerValue n (algebraMap L E ζ) 0) fun σ τ ↦
      (hζ.rootHom (2⁻¹ * hζ.kummerExteriorPairing hE σ τ 0)).toMul := by
    simpa only [map_zero, mul_zero, toMul_zero, Pi.one_def] using
      IsConnectingCocycle.one_of_mem_range
        ⟨kummerValue n (ζ : L) 0, by rw [powerClassMap_kummerValue, map_zero]⟩
  induction α using FreeAddCommGroup.induction_on with
  | zero =>
    simpa only [map_zero, toMul_zero] using hζ.isConnectingCocycle_one_kummerExteriorPairing_zero hE
  | of X =>
    rw [kummerHom_mk, lift_apply_of, toMul_ofMul]
    induction X using OnePoint.rec with
    | infty =>
      rw [projKummerValueOfPow_infty, projExteriorBoundary_of_infty]
      simpa only [neg_zero] using hζ.isConnectingCocycle_inv_kummerExteriorPairing_neg hE h0
    | coe X =>
      rw [projKummerValueOfPow_coe]
      by_cases hX : X = 0
      · rw [hX, kummerValueOfPow_zero, projExteriorBoundary_of_coe_zero]
        exact h0
      by_cases hX1 : 1 - X = 0
      · obtain rfl : X = 1 := (sub_eq_zero.1 hX1).symm
        rw [kummerValueOfPow_one hζ', projExteriorBoundary_of_coe_one]
        exact hζ.isConnectingCocycle_one_kummerExteriorPairing_zero hE
      rw [projExteriorBoundary_of_coe_of_ne hX hX1]
      exact isConnectingCocycle_kummerValueOfPow (u := Units.mk0 X hX) (v := Units.mk0 (1 - X) hX1)
        hn hζ hE (by simp)
  | neg X h =>
    simpa only [map_neg, toMul_neg] using hζ.isConnectingCocycle_inv_kummerExteriorPairing_neg hE h
  | add α β hα hβ =>
    simpa only [map_add, toMul_add] using
      hζ.isConnectingCocycle_mul_kummerExteriorPairing_add hE hα hβ

/-- **Descent on the projective exterior Bloch group.** For odd `n` and a Galois extension `E/L`,
the Kummer homomorphism of the extended pre-Bloch group sends the projective exterior Bloch group of
`F` to classes of elements of `Lˣ`. -/
theorem kummerHom_mem_range_powerClassMap_of_mem_projExteriorBlochGroup [IsGalois L E] (hn : Odd n)
    (hζ : IsPrimitiveRoot ζ n) (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)
    {z : extendedPreBloch F} (hz : z ∈ projExteriorBlochGroup F) :
    (kummerHom hn (hζ.algebraMap_units (A := E)).pow_eq_one hE z).toMul ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range := by
  obtain ⟨α, hα, rfl⟩ := mem_projExteriorBlochGroup.1 hz
  exact hζ.mem_range_of_isConnectingCocycle_kummerExteriorPairing hE
    (isConnectingCocycle_kummerHom_mk hn hζ hE α) fun σ τ ↦ by rw [hα, map_zero]

/-- **The descent criterion on the projective line.** For odd `n` and a Galois extension `E/L` with
commutative group, the value of the Kummer homomorphism at the class of `α ∈ ℤ[ℙ¹(F)]` is the class
of an element of `Lˣ` exactly when the exterior boundary of `α` pairs to zero with all
`σ, τ ∈ Gal(E/L)`. -/
theorem kummerHom_mk_mem_range_powerClassMap_iff [IsGalois L E] [IsMulCommutative Gal(E/L)]
    (hn : Odd n) (hζ : IsPrimitiveRoot ζ n)
    (hE : ∀ a : F, IsUnit a → ∃ x : E, x ^ n = algebraMap F E a)
    (α : FreeAddCommGroup (OnePoint F)) :
    (kummerHom hn (hζ.algebraMap_units (A := E)).pow_eq_one hE (mk F α)).toMul ∈
      (powerClassMap n (Units.map (algebraMap L E : L →* E))).range ↔
      ∀ σ τ, hζ.kummerExteriorPairing hE σ τ (projExteriorBoundary F α) = 0 :=
  hζ.mem_range_iff_of_isConnectingCocycle_kummerExteriorPairing hE hn
    (isConnectingCocycle_kummerHom_mk hn hζ hE α)

end extendedPreBloch

end Field

end TauCeti
