/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.Induction.Determinant
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Extension

/-!
# The determinant of an induced local Weil–Deligne parameter

Let `L/K` be a finite extension of nonarchimedean local fields, embedded in a separable closure of
`K` by `ι`. The Weil transfer `W_L →* W_K` is injective with image of index `[L : K]`, so the
determinant of the induction `TauCeti.LocalWeilDeligneParameter.ind ι` of a parameter `D'` of `L`
is

`det (Ind_{W_L}^{W_K} D')(w) = sgn_{W_K/W_L}(w) ^ dim V' · det D' (Ver w)`,

with `Ver` the transfer `W_K → W_L` (`TauCeti.LocalWeilDeligneParameter.detChar_ind`).

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508, and §8.4.1,
  p. 568.
-/

public section

noncomputable section

open Module _root_.ValuativeRel

namespace TauCeti

namespace LocalWeilDeligneParameter

open ClassFieldTheory

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  (ι : L →ₐ[K] SeparableClosure K) {E V' : Type*} [Field E] [AddCommGroup V'] [Module E V']

/-- **The determinant of an induced local parameter.** For a finite extension `L/K` embedded by
`ι` and a finite-dimensional parameter `D'` of `L`,
`det (Ind D')(w) = sgn_{W_K/W_L}(w) ^ dim V' · det D' (Ver w)`, where `Ver` is the transfer
`W_K → W_L` along the Weil transfer. -/
theorem detChar_ind (hq : (Nat.card 𝓀[K] : E) ≠ 0) [FiniteDimensional E V']
    (D' : LocalWeilDeligneParameter L E V') :
    (ind ι hq D').detChar =
      (Units.map (Int.castRingHom E).toMonoidHom).comp
          (weilTransfer K L ι).range.quotientSign ^ finrank E V' *
        MonoidHom.transfer (D'.detChar.comp
          (MonoidHom.ofInjective (injective_weilTransfer K L ι)).symm.toMonoidHom) := by
  rw [← WeilDeligneParameter.detChar_r, ind_r,
    Representation.detChar_coind_of_injective _ (injective_weilTransfer K L ι),
    WeilDeligneParameter.detChar_r]

end LocalWeilDeligneParameter

end TauCeti
