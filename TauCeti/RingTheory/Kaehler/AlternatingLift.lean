/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.DeRham.Presentation
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Alternating multiderivations factor through exterior powers of Kähler differentials

Let `A` be a commutative `R`-algebra and `M` an `A`-module. An `R`-alternating map
`f : A [⋀^Fin n]→ₗ[R] M` that satisfies the Leibniz rule in each argument,
`f (…, x y, …) = x • f (…, y, …) + y • f (…, x, …)`, factors uniquely through the `n`-th exterior
power of the Kähler differentials: there is a unique `A`-linear map
`⋀[A]^n Ω[A⁄R] →ₗ[A] M` sending `da₁ ∧ ⋯ ∧ daₙ` to `f (a₁, …, aₙ)`. In degree one this is the
universal property of `Ω[A⁄R]`, `Derivation.liftKaehlerDifferential`.

The lift is read off from the differential-symbol presentation
`TauCeti.DeRham.symbolQuotientEquiv` of `⋀[A]^n Ω[A⁄R]` as an `R`-module: the map
`[c; v] ↦ c • f v` on symbols kills the six relation families, so it descends
(`TauCeti.DeRham.liftSymbols`) to an `R`-linear map on forms, which is `A`-linear as one checks
on the elementary forms `c • da₁ ∧ ⋯ ∧ daₙ`.

## Main results

* `KaehlerDifferential.alternatingMap_ext`: `A`-alternating maps on `Ω[A⁄R]` are determined by
  their values on differentials.
* `KaehlerDifferential.alternatingMultiderivation_update_algebraMap`: an alternating
  multiderivation vanishes when one of its arguments is a constant.
* `KaehlerDifferential.liftExteriorPower`, `KaehlerDifferential.liftExteriorPower_ιMulti_D`: the
  `A`-linear map on `⋀[A]^n Ω[A⁄R]` induced by an alternating multiderivation, with
  `KaehlerDifferential.exteriorPower_hom_ext`.
* `KaehlerDifferential.liftAlternating`, `KaehlerDifferential.liftAlternating_comp_D`: the
  corresponding alternating map on `Ω[A⁄R]`.
-/

public section

noncomputable section

open Function

namespace KaehlerDifferential

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]

/-- Alternating maps on Kähler differentials are determined by their values on differentials. -/
theorem alternatingMap_ext {n : ℕ} {F G : Ω[A⁄R] [⋀^Fin n]→ₗ[A] M}
    (h : ∀ a : Fin n → A, F (D R A ∘ a) = G (D R A ∘ a)) : F = G :=
  AlternatingMap.coe_multilinearMap_injective <|
    MultilinearMap.ext_of_span_eq_top (g := fun _ ↦ D R A)
      (fun _ ↦ span_range_derivation R A) fun a ↦ h a

/-- Linear maps on exterior powers of Kähler differentials are determined by their values on
wedges of differentials. -/
theorem exteriorPower_hom_ext {n : ℕ} {F G : ⋀[A]^n (Ω[A⁄R]) →ₗ[A] M}
    (h : ∀ a : Fin n → A, F (exteriorPower.ιMulti A n (D R A ∘ a)) =
      G (exteriorPower.ιMulti A n (D R A ∘ a))) : F = G :=
  exteriorPower.linearMap_ext (alternatingMap_ext fun a ↦ h a)

section Lift

open TauCeti.DeRham

variable [Module R M]

/-- An alternating multiderivation vanishes when one of its arguments is `1`. -/
theorem alternatingMultiderivation_update_one {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    (a : Fin n → A) (i : Fin n) : f (update a i 1) = 0 := by
  simpa only [mul_one, one_smul, left_eq_add] using hf a i 1 1

/-- An alternating multiderivation vanishes when one of its arguments is a constant. -/
theorem alternatingMultiderivation_update_algebraMap {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    (a : Fin n → A) (i : Fin n) (r : R) : f (update a i (algebraMap R A r)) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, f.map_update_smul,
    alternatingMultiderivation_update_one f hf, smul_zero]

/-- The `R`-linear map on differential symbols `[c; v] ↦ c • f v`. -/
private def symbolLift {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M) : Symbols R A n →ₗ[R] M :=
  Finsupp.linearCombination R fun p : A × (Fin n → A) ↦ p.1 • f p.2

private theorem symbolLift_sym {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M) (c : A) (v : Fin n → A) :
    symbolLift f (sym R c v) = c • f v := by
  rw [← single_eq_sym, symbolLift, Finsupp.linearCombination_single, one_smul]

variable [IsScalarTower R A M]

/-- `[c; v] ↦ c • f v` kills the relations among differential symbols. -/
private theorem symbolRelations_le_ker_symbolLift {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    symbolRelations R A n ≤ LinearMap.ker (symbolLift f) := by
  refine symbolRelations_le (fun c e v ↦ ?_) (fun r c v ↦ ?_) (fun c v i x y ↦ ?_)
    (fun c v i x y ↦ ?_) (fun c v i r ↦ ?_) (fun c v i j hv hij ↦ ?_) <;>
    simp only [LinearMap.mem_ker, map_sub, map_smul, symbolLift_sym]
  · rw [add_smul, sub_sub, sub_self]
  · rw [smul_assoc, sub_self]
  · rw [f.map_update_add, smul_add, sub_sub, sub_self]
  · rw [hf, smul_add, mul_smul, mul_smul, sub_sub, sub_self]
  · rw [alternatingMultiderivation_update_algebraMap f hf, smul_zero]
  · rw [f.map_eq_zero_of_eq v hv hij, smul_zero]

/-- The `A`-linear map `⋀[A]^n Ω[A⁄R] →ₗ[A] M` induced by an alternating multiderivation `f`,
sending `da₁ ∧ ⋯ ∧ daₙ` to `f (a₁, …, aₙ)`. -/
noncomputable def liftExteriorPower {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    ⋀[A]^n (Ω[A⁄R]) →ₗ[A] M where
  toFun := liftSymbols (symbolLift f) (symbolRelations_le_ker_symbolLift f hf)
  map_add' := map_add _
  map_smul' x ω := by
    induction ω using induction_elementary with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add ω η hω hη => rw [smul_add, map_add, map_add, hω, hη, smul_add]
    | elem c v =>
      rw [show x • elementary R c v = elementary R (x * c) v by
          rw [elementary_def, elementary_def, smul_smul],
        liftSymbols_elementary, liftSymbols_elementary, symbolLift_sym, symbolLift_sym, mul_smul,
        RingHom.id_apply]

/-- The induced map on exterior powers sends a wedge of differentials to the value of `f`. -/
@[simp]
theorem liftExteriorPower_ιMulti_D {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) (a : Fin n → A) :
    liftExteriorPower f hf (exteriorPower.ιMulti A n (D R A ∘ a)) = f a := by
  rw [show exteriorPower.ιMulti A n (D R A ∘ a) = elementary R 1 a by
    rw [elementary_def, one_smul]; rfl]
  exact (liftSymbols_elementary (symbolLift f) (symbolRelations_le_ker_symbolLift f hf) 1 a).trans
    ((symbolLift_sym f 1 a).trans (one_smul A _))

/-- The `A`-alternating map on `Ω[A⁄R]` lifting an alternating multiderivation `f`, so that
`liftAlternating f hf (da₁, …, daₙ) = f (a₁, …, aₙ)`. -/
noncomputable def liftAlternating {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    Ω[A⁄R] [⋀^Fin n]→ₗ[A] M :=
  (liftExteriorPower f hf).compAlternatingMap (exteriorPower.ιMulti A n)

/-- The lift of an alternating multiderivation takes differentials to the values of `f`. -/
@[simp]
theorem liftAlternating_comp_D {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) (a : Fin n → A) :
    liftAlternating f hf (D R A ∘ a) = f a :=
  liftExteriorPower_ιMulti_D f hf a

/-- The lift of an alternating multiderivation is the only alternating map on `Ω[A⁄R]` restricting
to it along `d`. -/
theorem eq_liftAlternating {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    {F : Ω[A⁄R] [⋀^Fin n]→ₗ[A] M} (hF : ∀ a, F (D R A ∘ a) = f a) :
    F = liftAlternating f hf :=
  alternatingMap_ext fun a ↦ by rw [hF, liftAlternating_comp_D]

end Lift

end KaehlerDifferential
