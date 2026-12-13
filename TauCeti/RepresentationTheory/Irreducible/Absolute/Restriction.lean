/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Irreducible.Absolute

/-!
# Absolute irreducibility under restriction and inflation

If the restriction of a representation has operators spanning the full endomorphism algebra,
then the original representation does too. For a surjective homomorphism the two images agree,
so absolute irreducibility is invariant under inflation from a quotient.
-/

public section

namespace Representation

variable {k G H V : Type*} [Field k] [Monoid G] [Monoid H] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {f : H →* G}

/-- If restriction along a monoid homomorphism is absolutely irreducible, then so is the
original representation. -/
theorem IsAbsolutelyIrreducible.of_comp (h : IsAbsolutelyIrreducible (ρ.comp f)) :
    ρ.IsAbsolutelyIrreducible := by
  refine ⟨h.finrank_pos, eq_top_mono (Submodule.span_mono ?_) h.span_range_eq_top⟩
  rw [MonoidHom.coe_comp]
  exact Set.range_comp_subset_range f ρ

/-- Precomposition by a surjective monoid homomorphism preserves and reflects absolute
irreducibility. In particular, absolute irreducibility is invariant under quotient inflation. -/
@[simp]
theorem _root_.MonoidHom.isAbsolutelyIrreducible_comp_surjective_iff
    (f : H →* G) (hf : Function.Surjective f) (ρ : Representation k G V) :
    IsAbsolutelyIrreducible (ρ.comp f) ↔ ρ.IsAbsolutelyIrreducible := by
  refine ⟨IsAbsolutelyIrreducible.of_comp, fun h ↦ ⟨h.finrank_pos, ?_⟩⟩
  rw [MonoidHom.coe_comp, hf.range_comp, h.span_range_eq_top]

end Representation
