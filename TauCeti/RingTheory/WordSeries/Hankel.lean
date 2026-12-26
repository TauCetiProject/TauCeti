/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Recognizable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The Hankel criterion for recognizable word series

The Hankel matrix of a word series `f` has the entry `⟨f, u v⟩` in the row `u` and the column `v`,
so its rows are the left quotients of `f`. The Hankel criterion characterizes the recognizable
series over a field as those whose Hankel matrix has finite rank: `f` is recognizable exactly when
its left quotients span a finite-dimensional space. In that case `f` has a linear representation
with as many states as this dimension.

The criterion holds over every left Noetherian ring, with finitely generated left modules in place
of finite-dimensional spaces. One implication needs no hypothesis on the coefficients.

## Main results

* `TauCeti.WordSeries.isRecognizable_iff_finite_span_range_leftQuotient`: the Hankel criterion.
* `TauCeti.WordSeries.IsRecognizable.exists_linearRepresentation_fin_finrank`: the representation
  on as many states as the dimension of the span of the left quotients.

## References

* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 2.
* M. Fliess, *Matrices de Hankel*, J. Math. Pures Appl. 53 (1974), 197–222.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι R : Type*}

/-- A series over a semiring is recognizable if its left quotients span a finitely generated left
module. -/
theorem isRecognizable_of_finite_span_range_leftQuotient [Semiring R] {f : WordSeries ι R}
    (hf : Module.Finite R (Submodule.span R (Set.range fun u => leftQuotient u f))) :
    IsRecognizable f :=
  isRecognizable_iff_exists_fg.2 ⟨_, Module.Finite.iff_fg.1 hf,
    fun i => span_range_leftQuotient_le_comap f (.of i), mem_span_range_leftQuotient f⟩

/-- **The Hankel criterion**: over a left Noetherian ring, a series is recognizable if and only if
its left quotients span a finitely generated left module. Over a field, this says that the span of
the left quotients is finite-dimensional. -/
theorem isRecognizable_iff_finite_span_range_leftQuotient [Ring R] [IsNoetherianRing R]
    {f : WordSeries ι R} : IsRecognizable f ↔
      Module.Finite R (Submodule.span R (Set.range fun u => leftQuotient u f)) := by
  refine ⟨fun hf => ?_, isRecognizable_of_finite_span_range_leftQuotient⟩
  obtain ⟨V, hV, hi, hfV⟩ := isRecognizable_iff_exists_fg.1 hf
  exact .of_fg (hV.of_le (span_range_leftQuotient_le hi hfV))

/-- Over a division ring, a recognizable series has a linear representation whose number of states
is the dimension of the span of its left quotients. -/
theorem IsRecognizable.exists_linearRepresentation_fin_finrank {K : Type*} [DivisionRing K]
    {f : WordSeries ι K} (hf : IsRecognizable f) :
    ∃ L : LinearRepresentation ι K
      (Fin (Module.finrank K (Submodule.span K (Set.range fun u => leftQuotient u f)))),
      L.toSeries = f := by
  have := isRecognizable_iff_finite_span_range_leftQuotient.1 hf
  obtain ⟨F, hFf, hF, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K
    (Set.range fun u => leftQuotient u f)
  exact LinearRepresentation.exists_toSeries_eq
    (fun i s => hF.symm ▸
      span_range_leftQuotient_le_comap f (.of i) (Submodule.subset_span (hFf s)))
    (hF.symm ▸ mem_span_range_leftQuotient f)

end TauCeti.WordSeries
