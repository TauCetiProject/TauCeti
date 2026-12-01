/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import TauCeti.RingTheory.DeltaRing.Log.MonoidFrobenius

/-!
# Extending `δ_log` to the group completion

Let `(A, α : M →* A, δ_log)` be a `δ_log`-ring with `p` in the Jacobson radical of `A`. Then
`δ_log` extends in exactly one way to a map `δ_log : M^gp → A` on the group completion of `M`
that still satisfies `δ_log (x * y) = δ_log x + δ_log y + p * δ_log x * δ_log y`
(Koshikawa, Proposition 2.16): on a fraction it is

```text
δ_log (m' / m) = (δ_log m' - δ_log m) / (1 + p * δ_log m).
```

The extension is the coefficient of index one of the extension of `w_log : M →* W₂(A)`,
`m ↦ (1, δ_log m)`, to the group completion: the ghost components of `w_log m` are `1` and the
correction factor `1 + p * δ_log m`, which is a unit since `p` lies in the Jacobson radical, so
`w_log m` is a unit of `W₂(A)`. No integrality of `M` is needed; in particular `δ_log` takes equal
values on elements of `M` with the same image in `M^gp`.

The extension is not a `δ_log`-structure on `M^gp`, as `α` need not extend to `M^gp`; it is the
input for the `δ_log`-structure on `A ⊗_{ℤ[M]} ℤ[N]` for submonoids `M ⊆ N ⊆ M^gp`.

## Main definitions

* `TauCeti.DeltaLogStructure.wittLogGp`: the extension `M^gp →* W₂(A)ˣ` of `w_log`.
* `TauCeti.DeltaLogStructure.deltaLogGp`: the extension `M^gp → A` of `δ_log`.

## Main statements

* `TauCeti.DeltaLogStructure.deltaLogGp_of`: `deltaLogGp` extends `δ_log`.
* `TauCeti.DeltaLogStructure.deltaLogGp_mul`: the cocycle identity on `M^gp`.
* `TauCeti.DeltaLogStructure.deltaLogGp_div_of_mul_correction`: the formula on fractions.
* `TauCeti.DeltaLogStructure.eq_deltaLogGp`: uniqueness of the extension.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, §2, Proposition 2.16.
-/

public section

namespace TauCeti

namespace DeltaLogStructure

open DeltaRing TruncatedWittVector Algebra

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A] [CommMonoid M]
  {α : M →* A}

/-- If `p` lies in the Jacobson radical of `A`, `w_log m = (1, δ_log m)` is a unit of `W₂(A)`: its
ghost components are `1` and the unit `1 + p * δ_log m`. -/
theorem isUnit_wittLog (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A) (m : M) :
    IsUnit (D.wittLog m) :=
  (isUnit_iff_isUnit_ghostComponents _).mpr
    ⟨by simp, by simpa using D.isUnit_correction hp m⟩

/-- The extension `M^gp →* W₂(A)ˣ` of `w_log : M →* W₂(A)`, `m ↦ (1, δ_log m)`, to the group
completion of `M`, for `p` in the Jacobson radical of `A`. Its values are `(1, δ_log x)` for the
extension `deltaLogGp` of `δ_log`. -/
noncomputable def wittLogGp (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A) :
    GrothendieckGroup M →* (TruncatedWittVector p 2 A)ˣ :=
  GrothendieckGroup.lift (IsUnit.liftRight D.wittLog (D.isUnit_wittLog hp))

variable (D : DeltaLogStructure p α) (hp : (p : A) ∈ Ring.jacobson A)

/-- `wittLogGp` extends `w_log`. -/
theorem coe_wittLogGp_of (m : M) :
    (D.wittLogGp hp (GrothendieckGroup.of m) : TruncatedWittVector p 2 A) = D.wittLog m := by
  have h := DFunLike.congr_fun (GrothendieckGroup.lift.symm_apply_apply
    (IsUnit.liftRight D.wittLog (D.isUnit_wittLog hp))) m
  rw [GrothendieckGroup.lift_symm_apply, MonoidHom.comp_apply] at h
  rw [wittLogGp, h, IsUnit.coe_liftRight]

/-- The values of `wittLogGp` have zeroth coordinate `1`. -/
@[simp]
theorem coeff_zero_wittLogGp (x : GrothendieckGroup M) :
    (D.wittLogGp hp x : TruncatedWittVector p 2 A).coeff 0 = 1 := by
  obtain ⟨a, b, h⟩ : ∃ a b : M, x * GrothendieckGroup.of b = GrothendieckGroup.of a :=
    ⟨_, _, (Localization.monoidOf ⊤).sec_spec x⟩
  have h' := congr(((D.wittLogGp hp $h : TruncatedWittVector p 2 A)).coeff 0)
  rwa [map_mul, Units.val_mul, mul_coeff_zero, coe_wittLogGp_of, coe_wittLogGp_of,
    wittLog_coeff_zero, wittLog_coeff_zero, mul_one] at h'

/-- The extension `M^gp → A` of `δ_log` to the group completion of `M`, for `p` in the Jacobson
radical of `A` (Koshikawa, Proposition 2.16). It satisfies the cocycle identity of `δ_log`
(`deltaLogGp_mul`), and it is the only extension that does (`eq_deltaLogGp`). -/
noncomputable def deltaLogGp (x : GrothendieckGroup M) : A :=
  (D.wittLogGp hp x : TruncatedWittVector p 2 A).coeff 1

/-- The first coordinate of `wittLogGp x` is `deltaLogGp x`. -/
@[simp]
theorem coeff_one_wittLogGp (x : GrothendieckGroup M) :
    (D.wittLogGp hp x : TruncatedWittVector p 2 A).coeff 1 = D.deltaLogGp hp x :=
  (rfl)

/-- `deltaLogGp` extends `δ_log`. -/
theorem deltaLogGp_of (m : M) : D.deltaLogGp hp (GrothendieckGroup.of m) = D.deltaLog m := by
  rw [deltaLogGp, coe_wittLogGp_of, wittLog_coeff_one]

@[simp]
theorem deltaLogGp_one : D.deltaLogGp hp 1 = 0 := by
  simp [deltaLogGp]

/-- The cocycle identity of `δ_log` on the group completion. -/
theorem deltaLogGp_mul (x y : GrothendieckGroup M) :
    D.deltaLogGp hp (x * y) =
      D.deltaLogGp hp x + D.deltaLogGp hp y + p * D.deltaLogGp hp x * D.deltaLogGp hp y := by
  simp only [deltaLogGp, map_mul, Units.val_mul, mul_coeff_one, coeff_zero_wittLogGp, one_pow,
    one_mul]
  ring

/-- `deltaLogGp x` multiplied by the correction factor of `b` is `δ_log a - δ_log b` whenever
`x * b = a` in the group completion. -/
theorem deltaLogGp_mul_correction {x : GrothendieckGroup M} {a b : M}
    (h : x * GrothendieckGroup.of b = GrothendieckGroup.of a) :
    D.deltaLogGp hp x * D.correction b = D.deltaLog a - D.deltaLog b := by
  have h' := congrArg (D.deltaLogGp hp) h
  rw [deltaLogGp_mul, deltaLogGp_of, deltaLogGp_of] at h'
  rw [correction_apply, ← h']
  ring

/-- The formula for `deltaLogGp` on fractions:
`δ_log (a / b) * (1 + p * δ_log b) = δ_log a - δ_log b`. -/
theorem deltaLogGp_div_of_mul_correction (a b : M) :
    D.deltaLogGp hp (GrothendieckGroup.of a / GrothendieckGroup.of b) * D.correction b =
      D.deltaLog a - D.deltaLog b :=
  D.deltaLogGp_mul_correction hp (div_mul_cancel _ _)

/-- Uniqueness of the extension of `δ_log` to the group completion: a map `M^gp → A` extending
`δ_log` and satisfying its cocycle identity is `deltaLogGp`. -/
theorem eq_deltaLogGp (f : GrothendieckGroup M → A)
    (hf : ∀ m, f (GrothendieckGroup.of m) = D.deltaLog m)
    (hmul : ∀ x y, f (x * y) = f x + f y + p * f x * f y) : f = D.deltaLogGp hp := by
  funext x
  obtain ⟨a, b, h⟩ : ∃ a b : M, x * GrothendieckGroup.of b = GrothendieckGroup.of a :=
    ⟨_, _, (Localization.monoidOf ⊤).sec_spec x⟩
  refine (D.isUnit_correction hp b).mul_right_cancel ?_
  have hfx := congrArg f h
  rw [hmul, hf, hf] at hfx
  rw [D.deltaLogGp_mul_correction hp h, correction_apply, ← hfx]
  ring

end DeltaLogStructure

end TauCeti
