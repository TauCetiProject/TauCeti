/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Determinant.Range
public import TauCeti.RepresentationTheory.WeilDeligne.Determinant
public import TauCeti.RepresentationTheory.WeilDeligne.Induction.Basic

/-!
# The determinant of an induced Weil–Deligne parameter

For a raw Weil–Deligne parameter `D' = (V', r', N')` and an injective open map `ι : W' →* W` with
image of finite index, the induced parameter `TauCeti.WeilDeligneParameter.ind` has underlying
representation `Representation.coind ι r'`, so its determinant character is

`det (Ind D')(w) = sgn_{W/ι W'}(w) ^ dim V' · det D' (Ver w)`,

with `Ver` the transfer `W → ι.range ≃* W'` (`TauCeti.WeilDeligneParameter.detChar_ind`). The
monodromy plays no role: the determinant of a parameter has zero monodromy.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508, and §8.4.1,
  p. 568.
-/

public section

noncomputable section

open Module

namespace TauCeti

namespace WeilDeligneParameter

variable {E W W' V : Type*} [Field E] [Group W] [Group W'] [TopologicalSpace W]
  [TopologicalSpace W'] [AddCommGroup V] [Module E V] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- The determinant character of a parameter is the determinant character of its underlying
representation. -/
theorem detChar_r (D : WeilDeligneParameter E W V deg q) : D.r.detChar = D.detChar := by
  ext w
  rw [Representation.coe_detChar_apply, coe_detChar_apply]

variable [SeparatelyContinuousMul W] {V' : Type*} [AddCommGroup V'] [Module E V']
  {deg' : W' →* Multiplicative ℤ} (ι : W' →* W) {f : ℕ}
  {hf : ∀ w, (deg (ι w)).toAdd = f * (deg' w).toAdd} {hq : (q : E) ≠ 0} {hι : IsOpenMap ι}
  [ι.range.FiniteIndex]

/-- **The determinant of an induced parameter.** For `ι` injective,
`det (Ind D')(w) = sgn_{W/ι W'}(w) ^ dim V' · det D' (Ver w)`, where `Ver` is the transfer
`W → ι.range` followed by `ι.range ≃* W'`. -/
theorem detChar_ind (hι' : Function.Injective ι) [FiniteDimensional E V']
    (D' : WeilDeligneParameter E W' V' deg' (q ^ f)) :
    (ind ι f hf hq hι D').detChar =
      (Units.map (Int.castRingHom E).toMonoidHom).comp ι.range.quotientSign ^ finrank E V' *
        MonoidHom.transfer (D'.detChar.comp (MonoidHom.ofInjective hι').symm.toMonoidHom) := by
  rw [← detChar_r, ind_r, Representation.detChar_coind_of_injective ι hι', detChar_r]

end WeilDeligneParameter

end TauCeti
