/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Split.EnoughRootsOfUnity
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# The completions of a number field and their residue fields split a finite group

Let `F` be a number field that contains a primitive `n`-th root of unity and `G` a finite group
whose exponent divides `n`. At every finite place `v` of `F`, the completion `F_v` splits `G`: every
simple finite-dimensional representation of `G` over `F_v` has a one-dimensional endomorphism space.
At a place `v` over the prime `p` the residue field of `F_v`, of characteristic `p`, also splits
`G`: it contains a primitive root of unity of order the prime-to-`p` part of `n`.

As the exponent of a subgroup of `G` divides that of `G`, both fields split all subgroups of `G`.
For `F = ℚ(ζ_n)`, with `n` the exponent of `G`, this is the splitting `p`-modular system of `G` at
`v`, whose other properties are `TauCeti.Cyclotomic.isSplittingModularSystem`.

## Main results

* `TauCeti.finrank_end_eq_one_adicCompletion_of_isPrimitiveRoot`: `F_v` splits `G`.
* `TauCeti.finrank_end_eq_one_residueField_adicCompletionIntegers_of_isPrimitiveRoot`: the residue
  field of `F_v` splits `G`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §9.4, p. 148, for splitting `p`-modular
  systems.
-/

public section

open CategoryTheory IsDedekindDomain IsLocalRing NumberField

namespace TauCeti

variable {F G : Type*} [Field F] [NumberField F] [Group G] [Finite G] {n : ℕ} [NeZero n] {ζ : F}
  (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (v : HeightOneSpectrum (𝓞 F))

include hζ hG

/-- **The completions of a number field with enough roots of unity split a finite group.** If the
number field `F` contains a primitive `n`-th root of unity and the exponent of `G` divides `n`, the
completion of `F` at a finite place splits `G`. -/
theorem finrank_end_eq_one_adicCompletion_of_isPrimitiveRoot
    (V : FDRep (v.adicCompletion F) G) (_ : Simple V) :
    Module.finrank (v.adicCompletion F) (V ⟶ V) = 1 :=
  finrank_end_eq_one_of_isPrimitiveRoot
    (hζ.map_of_injective (algebraMap F (v.adicCompletion F)).injective) hG V

/-- **The residue fields of a number field with enough roots of unity split a finite group.** If the
number field `F` contains a primitive `n`-th root of unity and the exponent of `G` divides `n`, the
residue field of the completion of `F` at a finite place over the prime `p` splits `G`: it contains
a primitive root of unity of order the prime-to-`p` part of `n`. -/
theorem finrank_end_eq_one_residueField_adicCompletionIntegers_of_isPrimitiveRoot {p : ℕ}
    [Fact p.Prime] (hv : (p : 𝓞 F) ∈ v.asIdeal)
    (V : FDRep (ResidueField (v.adicCompletionIntegers F)) G) (hV : Simple V) :
    Module.finrank (ResidueField (v.adicCompletionIntegers F)) (V ⟶ V) = 1 := by
  have hp : p.Prime := Fact.out
  have := v.charP_residueField_adicCompletionIntegers (K := F) p hv
  have : NeZero (ordCompl[p] n) := ⟨(Nat.ordCompl_pos p (NeZero.ne n)).ne'⟩
  -- a power of `ζ` of order the prime-to-`p` part `n'` of `n`, and its image in the residue field
  have hζ' : IsPrimitiveRoot ((hζ.toInteger : 𝓞 F) ^ ordProj[p] n) (ordCompl[p] n) :=
    hζ.toInteger_isPrimitiveRoot.pow (NeZero.pos n) (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hres := (hζ'.map_of_injective
    (FaithfulSMul.algebraMap_injective (𝓞 F) (v.adicCompletionIntegers F))).map_residue
      (v.isUnit_natCast_adicCompletionIntegers (K := F) p hv
        (Nat.not_dvd_ordCompl hp (NeZero.ne n)))
  have : HasEnoughRootsOfUnity (ResidueField (v.adicCompletionIntegers F)) (ordCompl[p] n) :=
    ⟨⟨_, hres⟩, inferInstance⟩
  refine scalarSchur_of_hasEnoughRootsOfUnity (m := ordCompl[p] n) p (fun g hg ↦ ?_) V hV
  -- the order of a `p`-regular element divides `n` and is prime to `p`
  exact (Nat.Coprime.pow_right _ hg.symm).dvd_of_dvd_mul_left
    ((Nat.ordProj_mul_ordCompl_eq_self n p).symm ▸ (Monoid.order_dvd_exponent g).trans hG)

end TauCeti
