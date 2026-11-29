/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.SymmetricPower.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Semisimple

/-!
# Frobenius semisimplicity of symmetric powers of Weil–Deligne parameters

A Frobenius-semisimple raw Weil–Deligne parameter over a perfect field has
Frobenius-semisimple symmetric powers.
-/

public section

namespace TauCeti.WeilDeligneParameter

variable {E : Type} [Field E] [PerfectField E] {W V : Type*} [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {D : WeilDeligneParameter E W V deg q}

/-- Symmetric powers preserve Frobenius semisimplicity of raw Weil–Deligne parameters. -/
theorem IsFrobeniusSemisimple.sym (hD : D.IsFrobeniusSemisimple) (m : ℕ) :
    (D.sym m).IsFrobeniusSemisimple := by
  rw [isFrobeniusSemisimple_def]
  intro w hw
  rw [sym_r, Representation.symmetricPower_apply]
  exact (hD.isSemisimple hw).symmetricPower m

end TauCeti.WeilDeligneParameter
