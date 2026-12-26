/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation
public import TauCeti.RepresentationTheory.OfGL
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Detection
import TauCeti.RepresentationTheory.OfGL.SpecialLinear

/-!
# Unipotent subgroups detect the trace-zero adjoint `H¹` of an image `SL(2, 𝔽_p)`

Let `p` be an odd prime and `ρ : G →* GL₂(k)` a representation whose image is conjugate to
`SL(2, 𝔽_p)`, possibly only after an injective change of coefficients `f : k →+* K` to an
`𝔽_p`-algebra, such as an algebraic closure of `k`. Let `χ` be an abelian character of `G` and `I`
a subgroup on which `ρ` is nontrivial and unipotent. A class of `H¹(G, ad⁰ ρ)` is zero once it
restricts to zero on `ker ρ ∩ ker χ` and on `I`
(`TauCeti.groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_range_eq_range_mapGL`).

This is the detection theorem for unipotent subgroups
(`TauCeti.groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_isNilpotent`) applied to
`ad⁰ ρ`. The image has order `p (p ^ 2 - 1)`, which `p ^ 2` does not divide, and `ad⁰ ρ` has no
nonzero invariants because the conjugated image contains `[[1, 1], [0, 1]]` and its transpose
(`TauCeti.natCard_range_eq_of_range_eq_range_mapGL`,
`TauCeti.invariants_adZeroRepresentation_eq_bot_of_range_mapGL_le`).

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3.
-/

public section

universe u

open Matrix _root_.groupCohomology
open scoped MatrixGroups

namespace TauCeti

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {p : ℕ} [Fact p.Prime]

/-- **The trace-zero adjoint `H¹` of an image `SL(2, 𝔽_p)` is detected by a unipotent subgroup.**
Let `p` be an odd prime and `ρ : G →* GL₂(k)`. Suppose that, after an injective change of
coefficients `f : k →+* K` to an `𝔽_p`-algebra and conjugation by `Q ∈ GL₂(K)`, the image of `ρ`
is `SL(2, 𝔽_p)`. Let `χ` be an abelian character of `G` and `I` a subgroup on which `ρ` is
nontrivial and unipotent. Then a class of `H¹(G, ad⁰ ρ)` restricting to zero on
`ker ρ ∩ ker χ` and on `I` is zero. -/
theorem eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_range_eq_range_mapGL {K : Type*}
    [CommRing K] [Algebra (ZMod p) K] (hp2 : p ≠ 2) (ρ : G →* GL (Fin 2) k) {f : k →+* K}
    (hf : Function.Injective f) (Q : GL (Fin 2) K)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    {C : Type*} [Group C] [IsMulCommutative C] (χ : G →* C) {I : Subgroup G}
    (hI : I.map ρ ≠ ⊥) (hIu : ∀ g ∈ I, IsNilpotent ((ρ g : Matrix (Fin 2) (Fin 2) k) - 1))
    {x : H1 (Rep.of (adZeroRepresentation ρ))}
    (hj : (resNatTrans k (ρ.ker ⊓ χ.ker).subtype 1).app _ x = 0)
    (hIx : (resNatTrans k I.subtype 1).app _ x = 0) : x = 0 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · -- Over the zero ring every module, and so `H¹`, is zero.
    have : Subsingleton k := hf.subsingleton
    have := Module.subsingleton k (H1 (Rep.of (adZeroRepresentation ρ)))
    exact Subsingleton.elim x 0
  have hpK : (p : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_self, map_zero]
  have : FaithfulSMul (ZMod p) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (ZMod p) K).injective
  -- `2` is a unit of `𝔽_p`, hence of `K`.
  have h2 : IsUnit (algebraMap (ZMod p) K 2) :=
    ((CharP.isUnit_ofNat_iff Fact.out).2
      ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).not.2 hp2)).map _
  rw [map_ofNat] at h2
  refine eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_isNilpotent ρ
    (hf (by rw [map_natCast, hpK, map_zero]))
    (fun g hg ↦ MonoidHom.mem_ker.2 (adZeroRepresentation_eq_one_of_mem_center ρ
      (by rw [MonoidHom.mem_ker.1 hg]; exact one_mem _)))
    (invariants_adZeroRepresentation_eq_bot_of_range_mapGL_le h2.mem_nonZeroDivisors hf hρ.ge)
    (by
      rw [natCard_range_eq_of_range_eq_range_mapGL hf hρ]
      exact not_sq_dvd_natCard_SL_fin_two_zmod p) χ hI hIu hj hIx

end groupCohomology

end TauCeti
