/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.CohenMacaulay.Big
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RingHom.Pure
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.BigCohenMacaulay

/-!
# Cohen–Macaulayness descends along pure maps into regular local rings

Let `β : B →+* B'` be a pure ring homomorphism into a regular local ring `B'`, and suppose `β`
sits in a commutative square
```
B  ──→ C
│β     │γ
B' ──→ C'
```
in which `C` is a `B`-algebra and `C'` is a balanced big Cohen–Macaulay `B'`-algebra. Then every
sequence `xs` in `B` which is weakly regular on `C` and generates a proper ideal of `B` is a regular
sequence on `B` itself. In particular, if `B` is a Noetherian local ring and some system of
parameters of `B` is weakly regular on `C`, then `B` is Cohen–Macaulay.

The argument descends each parameter colon ideal: if `x_{i+1} b ∈ (x₁, …, x_i) B`, then
`b ∈ (x₁, …, x_i) C` by weak regularity on `C`, hence `b` lies in the extension of `(x₁, …, x_i)`
to `C'`. Since `C'` is faithfully flat over the regular local ring `B'`
(`Module.IsBalancedBigCohenMacaulay.faithfullyFlat`), the composite `B → B' → C'` is pure, so this
extension contracts back to `(x₁, …, x_i) B`. No finiteness or integrality is assumed of `β`, `C`
or `C'`; the descent step itself is `RingTheory.Sequence.IsWeaklyRegular.of_comap_map_eq`.

This is how André deduces that pure subrings of regular local rings of mixed characteristic are
Cohen–Macaulay, once weakly functorial big Cohen–Macaulay algebras provide the square.

## Main results

* `RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isPure_of_isBalancedBigCohenMacaulay`: a
  sequence weakly regular on `C` and generating a proper ideal is regular on `B`.
* `TauCeti.Ring.IsCohenMacaulay.of_isPure_of_isBalancedBigCohenMacaulay`: if moreover `B` is
  Noetherian local and the sequence is a system of parameters, `B` is Cohen–Macaulay.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §4.4, the argument
  before Théorème 4.4.2.
* M. Hochster and C. Huneke, *Applications of the existence of big Cohen–Macaulay algebras*,
  Adv. Math. 113 (1995), §2.3.
-/

public section

open IsLocalRing RingTheory.Sequence

variable {B B' C C' : Type*} [CommRing B] [CommRing B'] [IsRegularLocalRing B'] [CommRing C]
  [Algebra B C] [CommRing C'] [Algebra B' C'] {xs : List B} {β : B →+* B'}

/-- **Regular sequences descend along pure maps into regular local rings.** Let `β : B →+* B'` be
pure with `B'` a regular local ring, and `γ : C →+* C'` a map from a `B`-algebra `C` to a balanced
big Cohen–Macaulay `B'`-algebra `C'` compatible with `β`. A sequence `xs` in `B` which is weakly
regular on `C` and generates a proper ideal of `B` is a regular sequence on `B`. -/
theorem RingTheory.Sequence.IsWeaklyRegular.isRegular_of_isPure_of_isBalancedBigCohenMacaulay
    (hC : IsWeaklyRegular C xs) (hxs : Ideal.ofList xs ≠ ⊤) (hβ : β.IsPure)
    (hC' : Module.IsBalancedBigCohenMacaulay B' C') (γ : C →+* C')
    (hγ : γ.comp (algebraMap B C) = (algebraMap B' C').comp β) : IsRegular B xs := by
  have : Module.FaithfullyFlat B' C' := hC'.faithfullyFlat
  have hpure : (γ.comp (algebraMap B C)).IsPure := by
    rw [hγ]
    exact hβ.comp (RingHom.faithfullyFlat_algebraMap_iff.2 this).isPure
  exact isRegular_ring_iff.2 ⟨hC.of_comap_map_eq hpure.of_comp.comap_map_eq_self, hxs⟩

/-- **Cohen–Macaulayness descends along pure maps into regular local rings.** Let `B` be a
Noetherian local ring and `β : B →+* B'` a pure map to a regular local ring. Suppose `β` fits in a
commutative square with a `B`-algebra `C`, a balanced big Cohen–Macaulay `B'`-algebra `C'` and a
map `γ : C →+* C'`, such that some system of parameters of `B` is weakly regular on `C`. Then `B`
is Cohen–Macaulay. -/
theorem TauCeti.Ring.IsCohenMacaulay.of_isPure_of_isBalancedBigCohenMacaulay [IsLocalRing B]
    [IsNoetherianRing B] (hxs : IsSystemOfParameters B xs) (hC : IsWeaklyRegular C xs)
    (hβ : β.IsPure) (hC' : Module.IsBalancedBigCohenMacaulay B' C') (γ : C →+* C')
    (hγ : γ.comp (algebraMap B C) = (algebraMap B' C').comp β) : Ring.IsCohenMacaulay B :=
  isCohenMacaulay_iff_of_isLocalRing.2
    (Module.isBigCohenMacaulay_iff_isCohenMacaulay_and_supportDim_eq.1
      (.of_isRegular hxs (hC.isRegular_of_isPure_of_isBalancedBigCohenMacaulay
        (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hxs.ofList_le_maximalIdeal)
        hβ hC' γ hγ))).1
