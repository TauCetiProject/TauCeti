/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Alternating multiderivations factor through exterior powers of Kähler differentials

Let `A` be a commutative `R`-algebra and `M` an `A`-module. An `R`-alternating map
`f : A [⋀^Fin n]→ₗ[R] M` that satisfies the Leibniz rule in each argument,
`f (…, x y, …) = x • f (…, y, …) + y • f (…, x, …)`, factors uniquely through the `n`-th exterior
power of the Kähler differentials: there is a unique `A`-linear map
`⋀[A]^n Ω[A⁄R] →ₗ[A] M` sending `da₁ ∧ ⋯ ∧ daₙ` to `f (a₁, …, aₙ)`. In degree one this is the
universal property of `Ω[A⁄R]`, `Derivation.liftKaehlerDifferential`.

The construction is by induction on `n`. Fixing the first argument gives an alternating
multiderivation in `n` arguments, which lifts by induction; the lifts form a derivation of `A`
with values in alternating maps on `Ω[A⁄R]`, which lifts to `Ω[A⁄R]`. The resulting family is
uncurried by `AlternatingMap.uncurryLeft`: it vanishes when the first two arguments agree, as one
checks on differentials and extends by a polarization argument.

## Main results

* `KaehlerDifferential.alternatingMap_ext`: `A`-alternating maps on `Ω[A⁄R]` are determined by
  their values on differentials.
* `KaehlerDifferential.liftAlternating`, `KaehlerDifferential.liftAlternating_comp_D`: the lift
  of an alternating multiderivation to an alternating map on `Ω[A⁄R]`.
* `KaehlerDifferential.liftExteriorPower`, `KaehlerDifferential.liftExteriorPower_ιMulti_D`: the
  induced `A`-linear map on `⋀[A]^n Ω[A⁄R]`, with `KaehlerDifferential.exteriorPower_hom_ext`.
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

variable [Module R M]

/-- An alternating map in one more argument with the Leibniz rule in every argument restricts,
for each fixed first argument, to one with the Leibniz rule in every remaining argument. -/
private theorem curryLeft_update_mul {n : ℕ} (f : A [⋀^Fin (n + 1)]→ₗ[R] M)
    (hf : ∀ (a : Fin (n + 1) → A) (i : Fin (n + 1)) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    (z : A) (a : Fin n → A) (i : Fin n) (x y : A) :
    f.curryLeft z (update a i (x * y)) =
      x • f.curryLeft z (update a i y) + y • f.curryLeft z (update a i x) := by
  simp only [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, Fin.cons_update]
  exact hf _ _ _ _

/-- The bilinear map `(u, v) ↦ ι_v (g u)` attached to a linear family of alternating maps. -/
private abbrev curryLeftBilin {N : Type*} [AddCommGroup N] [Module A N] {n : ℕ}
    (g : Ω[A⁄R] →ₗ[A] Ω[A⁄R] [⋀^Fin (n + 1)]→ₗ[A] N) :
    Ω[A⁄R] →ₗ[A] Ω[A⁄R] →ₗ[A] Ω[A⁄R] [⋀^Fin n]→ₗ[A] N :=
  AlternatingMap.curryLeftLinearMap ∘ₗ g

/-- A linear family of alternating maps whose interior products are antisymmetric on
differentials and vanish on repeated differentials can be uncurried. -/
private theorem curryLeft_self_eq_zero {N : Type*} [AddCommGroup N] [Module A N] {n : ℕ}
    (g : Ω[A⁄R] →ₗ[A] Ω[A⁄R] [⋀^Fin (n + 1)]→ₗ[A] N)
    (hanti : ∀ x y : A, (g (D R A x)).curryLeft (D R A y) = -(g (D R A y)).curryLeft (D R A x))
    (hsame : ∀ x : A, (g (D R A x)).curryLeft (D R A x) = 0) (u : Ω[A⁄R]) :
    (g u).curryLeft u = 0 := by
  have hB : curryLeftBilin g = -(curryLeftBilin g).flip := by
    refine LinearMap.ext_on_range (span_range_derivation R A) fun x ↦ ?_
    refine LinearMap.ext_on_range (span_range_derivation R A) fun y ↦ ?_
    simpa using hanti x y
  have hB' (v w : Ω[A⁄R]) : (g v).curryLeft w = -(g w).curryLeft v := by
    simpa using congr($hB v w)
  have hu : u ∈ Submodule.span A (Set.range (D R A)) := by
    rw [span_range_derivation]; trivial
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    exact hsame x
  | zero => simp
  | add v w _ _ hv hw =>
    rw [map_add g, AlternatingMap.curryLeft_add, LinearMap.add_apply, map_add, map_add, hv, hw,
      hB' w v]
    abel
  | smul c v _ hv =>
    rw [map_smul g, AlternatingMap.curryLeft_smul, LinearMap.smul_apply, map_smul, hv, smul_zero,
      smul_zero]

variable [IsScalarTower R A M]

/-- The inductive step: if the interior products of an alternating multiderivation in `n + 1`
arguments lift to `Ω[A⁄R]`, then so does the multiderivation. -/
private theorem exists_alternatingMap_comp_D_succ {n : ℕ} (f : A [⋀^Fin (n + 1)]→ₗ[R] M)
    (hf : ∀ (a : Fin (n + 1) → A) (i : Fin (n + 1)) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    (Φ : A → Ω[A⁄R] [⋀^Fin n]→ₗ[A] M) (hΦ : ∀ z a, Φ z (D R A ∘ a) = f.curryLeft z a) :
    ∃ F : Ω[A⁄R] [⋀^Fin (n + 1)]→ₗ[A] M, ∀ a, F (D R A ∘ a) = f a := by
  have hΦadd (x y : A) : Φ (x + y) = Φ x + Φ y := alternatingMap_ext fun a ↦ by
    simp [hΦ]
  have hΦsmul (r : R) (x : A) : Φ (r • x) = r • Φ x := alternatingMap_ext fun a ↦ by
    simp [hΦ]
  have hΦmul (x y : A) : Φ (x * y) = x • Φ y + y • Φ x := alternatingMap_ext fun a ↦ by
    simp only [hΦ, add_apply, smul_apply,
      AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
    simpa only [Fin.update_cons_zero] using hf (Fin.cons 0 a) 0 x y
  have : IsScalarTower R A (Ω[A⁄R] [⋀^Fin n]→ₗ[A] M) :=
    ⟨fun r x F ↦ AlternatingMap.ext fun v ↦ by simp⟩
  let d : Derivation R A (Ω[A⁄R] [⋀^Fin n]→ₗ[A] M) :=
    Derivation.mk' { toFun := Φ, map_add' := hΦadd, map_smul' := hΦsmul } hΦmul
  have hd (x : A) : d.liftKaehlerDifferential (D R A x) = Φ x :=
    d.liftKaehlerDifferential_comp_D x
  cases n with
  | zero =>
    let L : Ω[A⁄R] →ₗ[A] M :=
      { toFun u := d.liftKaehlerDifferential u Fin.elim0
        map_add' u v := by simp
        map_smul' c u := by simp }
    refine ⟨AlternatingMap.ofSubsingleton A _ M (0 : Fin 1) L, fun a ↦ ?_⟩
    rw [AlternatingMap.ofSubsingleton_apply_apply]
    change d.liftKaehlerDifferential (D R A (a 0)) Fin.elim0 = f a
    rw [hd, show (Fin.elim0 : Fin 0 → Ω[A⁄R]) = D R A ∘ Fin.tail a from
      Subsingleton.elim _ _, hΦ, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons,
      Fin.cons_self_tail]
  | succ n =>
    have hanti (x y : A) : (d.liftKaehlerDifferential (D R A x)).curryLeft (D R A y) =
        -(d.liftKaehlerDifferential (D R A y)).curryLeft (D R A x) := by
      refine alternatingMap_ext fun a ↦ ?_
      rw [hd, hd, neg_apply, AlternatingMap.curryLeft_apply_apply,
        AlternatingMap.curryLeft_apply_apply]
      simp only [Matrix.vecCons, ← Fin.comp_cons, hΦ]
      simpa [Matrix.vecCons] using congr($(f.curryLeft_curryLeft_eq_neg x y) a)
    have hsame (x : A) : (d.liftKaehlerDifferential (D R A x)).curryLeft (D R A x) = 0 := by
      refine alternatingMap_ext fun a ↦ ?_
      rw [hd, zero_apply, AlternatingMap.curryLeft_apply_apply]
      simp only [Matrix.vecCons, ← Fin.comp_cons, hΦ]
      exact congr($(f.curryLeft_same x) a)
    refine ⟨AlternatingMap.uncurryLeft d.liftKaehlerDifferential
      (curryLeft_self_eq_zero _ hanti hsame), fun a ↦ ?_⟩
    rw [AlternatingMap.uncurryLeft_apply]
    change d.liftKaehlerDifferential (D R A (a 0)) (D R A ∘ Fin.tail a) = f a
    rw [hd, hΦ, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, Fin.cons_self_tail]

/-- **Alternating multiderivations lift to Kähler differentials.** An `R`-alternating map in `n`
elements of `A` satisfying the Leibniz rule in each argument is the restriction along `d` of an
`A`-alternating map on `Ω[A⁄R]`. -/
theorem exists_alternatingMap_comp_D (n : ℕ) (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    ∃ F : Ω[A⁄R] [⋀^Fin n]→ₗ[A] M, ∀ a, F (D R A ∘ a) = f a := by
  induction n with
  | zero =>
    exact ⟨AlternatingMap.constOfIsEmpty A _ (Fin 0) (f Fin.elim0), fun a ↦
      congrArg f (Subsingleton.elim _ _)⟩
  | succ n ih =>
    choose Φ hΦ using fun z ↦ ih (f.curryLeft z) (curryLeft_update_mul f hf z)
    exact exists_alternatingMap_comp_D_succ f hf Φ hΦ

/-- The `A`-alternating map on `Ω[A⁄R]` lifting an alternating multiderivation `f`, so that
`liftAlternating f hf (da₁, …, daₙ) = f (a₁, …, aₙ)`. -/
noncomputable def liftAlternating {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    Ω[A⁄R] [⋀^Fin n]→ₗ[A] M :=
  (exists_alternatingMap_comp_D n f hf).choose

/-- The lift of an alternating multiderivation takes differentials to the values of `f`. -/
@[simp]
theorem liftAlternating_comp_D {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) (a : Fin n → A) :
    liftAlternating f hf (D R A ∘ a) = f a :=
  (exists_alternatingMap_comp_D n f hf).choose_spec a

/-- The lift of an alternating multiderivation is the only alternating map on `Ω[A⁄R]` restricting
to it along `d`. -/
theorem eq_liftAlternating {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x))
    {F : Ω[A⁄R] [⋀^Fin n]→ₗ[A] M} (hF : ∀ a, F (D R A ∘ a) = f a) :
    F = liftAlternating f hf :=
  alternatingMap_ext fun a ↦ by rw [hF, liftAlternating_comp_D]

/-- The `A`-linear map `⋀[A]^n Ω[A⁄R] →ₗ[A] M` induced by an alternating multiderivation `f`,
sending `da₁ ∧ ⋯ ∧ daₙ` to `f (a₁, …, aₙ)`. -/
noncomputable def liftExteriorPower {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) :
    ⋀[A]^n (Ω[A⁄R]) →ₗ[A] M :=
  exteriorPower.alternatingMapLinearEquiv (liftAlternating f hf)

/-- The induced map on exterior powers sends a wedge of differentials to the value of `f`. -/
@[simp]
theorem liftExteriorPower_ιMulti_D {n : ℕ} (f : A [⋀^Fin n]→ₗ[R] M)
    (hf : ∀ (a : Fin n → A) (i : Fin n) (x y : A),
      f (update a i (x * y)) = x • f (update a i y) + y • f (update a i x)) (a : Fin n → A) :
    liftExteriorPower f hf (exteriorPower.ιMulti A n (D R A ∘ a)) = f a := by
  rw [liftExteriorPower, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    liftAlternating_comp_D]

end Lift

end KaehlerDifferential
