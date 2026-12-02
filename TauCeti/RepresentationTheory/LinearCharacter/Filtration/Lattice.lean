/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Filtration.Basic

/-!
# The character filtration of a lattice and of its finite levels

Let `ρ` be a representation of a group `G` on a module `U` over a commutative ring `R`, and let
`χ : G →* Rˣ` be a linear character. The terms `U_i` of the character filtration
`Representation.charFiltration` are cut out by linear congruences in `U`, so they can be computed
level by level. For a family of `G`-stable submodules `N k` with trivial intersection, `U_i` is the
intersection of the preimages of the corresponding terms for the quotient representations on
`U ⧸ N k`. In particular, if `U` is `I`-adically separated for an ideal `I`, the filtration of `U`
is recovered from those of the finite levels `U ⧸ I ^ m U`, and the filtration of `U` is
exhaustive, `U_i = U`, as soon as it is exhaustive at every level.

The filtration of `U` then controls the filtration of every representation spanned by an image of
`U`: if `S` is an `R`-algebra, `σ` is a representation of `G` over `S` on `V` and `f : U → V` is an
intertwining map from `ρ` to `σ` read over `R` (`Representation.restrictScalars`) whose image spans
`V` over `S`, then `V_i` contains the `S`-span of `f (U_i)`, for the image of `χ` in `Sˣ`. Taking
`R = ℤ_p`, `S = ℚ_p`, `V` a finite-dimensional `p`-adic representation and `U` a `G`-stable lattice
in it, which is `p`-adically separated, an exhaustive filtration on every `U ⧸ p ^ m U` gives an
exhaustive filtration on `V`. Fontaine passes from finite Galois modules of `p`-power order to
`p`-adic representations of the absolute Galois group of `ℚ` by choosing compatible witnesses at the
finite levels, using compactness of inverse limits of finite sets. The argument here avoids that
choice: the defining congruences are linear, so each term is an intersection of preimages.

## Main results

* `Representation.charFiltration_eq_iInf_comap_mkQ`: for `G`-stable submodules `N k` with
  `⨅ k, N k = ⊥`, the filtration of `U` is the intersection of the preimages of the filtrations of
  the quotients `U ⧸ N k`.
* `Representation.charFiltration_eq_iInf_comap_pow_smul_top`: the same for the levels
  `U ⧸ I ^ m U` of an `I`-adically separated module.
* `Representation.charFiltration_eq_top_of_isHausdorff`: exhaustiveness at every finite level
  gives exhaustiveness on an `I`-adically separated module.
* `Representation.span_image_charFiltration_le`,
  `Representation.charFiltration_eq_top_of_span_range_eq_top`: the filtration passes to a
  representation over an `R`-algebra spanned by an image of `U`.
* `Representation.charFiltration_eq_top_of_isHausdorff_of_span_range_eq_top`: the combination,
  from the finite levels of a lattice to the representation it spans.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), 43–56; §2.1, Proposition 1 and §2.2.
-/

public section

namespace Representation

variable {R G U : Type*} [CommRing R] [Monoid G] [AddCommGroup U] [Module R U]
  {ρ : Representation R G U} {χ : G →* Rˣ}

/-! ### Separated families of quotients -/

section Quotient

variable {ι : Type*}

/-- If `G`-stable submodules `N k` of `U` meet in `0`, each term of the character filtration of
`U` is the intersection of the preimages of the corresponding terms for the quotient
representations on the `U ⧸ N k`. -/
theorem charFiltration_eq_iInf_comap_mkQ (N : ι → Submodule R U)
    (hN : ∀ k g, N k ≤ (N k).comap (ρ g)) (hN0 : ⨅ k, N k = ⊥) (n i : ℕ) :
    ρ.charFiltration χ n i =
      ⨅ k, ((ρ.quotient (N k) (hN k)).charFiltration χ n i).comap (N k).mkQ :=
  charFiltration_eq_iInf_comap
    (fun k ↦ (N k).mkQ.intertwiningMap_of_isIntertwiningMap ρ _ fun _ _ ↦ by simp)
    (fun u hu ↦ by
      rw [← Submodule.mem_bot R, ← hN0, Submodule.mem_iInf]
      exact fun k ↦ (Submodule.Quotient.mk_eq_zero _).1 (hu k)) n i

/-- If `G`-stable submodules `N k` of `U` meet in `0` and the character filtration of each
quotient `U ⧸ N k` has `i`-th term everything, then so does the character filtration of `U`. -/
theorem charFiltration_eq_top_of_forall_quotient (N : ι → Submodule R U)
    (hN : ∀ k g, N k ≤ (N k).comap (ρ g)) (hN0 : ⨅ k, N k = ⊥) {n i : ℕ}
    (h : ∀ k, (ρ.quotient (N k) (hN k)).charFiltration χ n i = ⊤) :
    ρ.charFiltration χ n i = ⊤ := by
  simp [charFiltration_eq_iInf_comap_mkQ N hN hN0, h]

end Quotient

/-! ### Adically separated modules -/

section Adic

variable (I : Ideal R)

/-- On an `I`-adically separated module, each term of the character filtration is the
intersection of the preimages of the corresponding terms for the finite levels `U ⧸ I ^ m U`. -/
theorem charFiltration_eq_iInf_comap_pow_smul_top [IsHausdorff I U] (n i : ℕ) :
    ρ.charFiltration χ n i =
      ⨅ m : ℕ, ((ρ.quotient (I ^ m • ⊤) fun g ↦
        Submodule.smul_top_le_comap_smul_top _ (ρ g)).charFiltration χ n i).comap
          (I ^ m • ⊤ : Submodule R U).mkQ :=
  charFiltration_eq_iInf_comap_mkQ _ _ (IsHausdorff.iInf_pow_smul ‹_›) n i

/-- On an `I`-adically separated module, if the character filtration of every finite level
`U ⧸ I ^ m U` has `i`-th term everything, then so does the character filtration of `U`. -/
theorem charFiltration_eq_top_of_isHausdorff [IsHausdorff I U] {n i : ℕ}
    (h : ∀ m : ℕ, (ρ.quotient (I ^ m • ⊤) fun g ↦
      Submodule.smul_top_le_comap_smul_top _ (ρ g)).charFiltration χ n i = ⊤) :
    ρ.charFiltration χ n i = ⊤ :=
  charFiltration_eq_top_of_forall_quotient _ _ (IsHausdorff.iInf_pow_smul ‹_›) h

end Adic

/-! ### Passing to the span over an algebra -/

section Span

variable {S V : Type*} [CommRing S] [Algebra R S] [AddCommGroup V] [Module R V] [Module S V]
  [IsScalarTower R S V] {σ : Representation S G V}

/-- Let `f` be an intertwining map from `ρ` to a representation `σ` over an `R`-algebra `S`, read
over `R`. Then the `S`-span of the image of each term `U_i` of the character filtration of
`χ` lies in the corresponding term of the filtration of `σ` for the image of `χ` in `Sˣ`. -/
theorem span_image_charFiltration_le (f : IntertwiningMap ρ (σ.restrictScalars R)) (n i : ℕ) :
    Submodule.span S (f '' ρ.charFiltration χ n i) ≤
      σ.charFiltration ((Units.map (algebraMap R S : R →* S)).comp χ) n i :=
  Submodule.span_le.2 fun _ ⟨u, hu, hfu⟩ ↦ (Submodule.restrictScalars_mem _ _ _).1
    (map_charFiltration_le_restrictScalars f n i
      (Submodule.mem_map.2 ⟨u, hu, (IntertwiningMap.toLinearMap_apply _ _ f u).trans hfu⟩))

/-- Let `f` be an intertwining map from `ρ` to a representation `σ` over an `R`-algebra `S`, read
over `R`, whose image spans `V` over `S`. If the character filtration of `U` has `i`-th
term everything, then so does the filtration of `V` for the image of `χ` in `Sˣ`. -/
theorem charFiltration_eq_top_of_span_range_eq_top (f : IntertwiningMap ρ (σ.restrictScalars R))
    (hspan : Submodule.span S (Set.range f) = ⊤) {n i : ℕ}
    (h : ρ.charFiltration χ n i = ⊤) :
    σ.charFiltration ((Units.map (algebraMap R S : R →* S)).comp χ) n i = ⊤ := by
  refine eq_top_iff.2 <| hspan ▸
    (Submodule.span_mono ?_).trans (span_image_charFiltration_le f n i)
  simp [h]

/-- **From the finite levels of a lattice to the representation it spans.** Let `U` be
`I`-adically separated and let `f` be an intertwining map from `ρ` to a representation `σ` over
an `R`-algebra `S`, read over `R`, whose image spans `V` over `S`. If the character
filtration of every finite level `U ⧸ I ^ m U` has `i`-th term everything, then so does the
filtration of `V` for the image of `χ` in `Sˣ`. For a `G`-stable `ℤ_p`-lattice in a
finite-dimensional `ℚ_p`-representation this deduces `V_0 = V` from `(U ⧸ p ^ m U)_0 = U ⧸ p ^ m U`
for every `m`. -/
theorem charFiltration_eq_top_of_isHausdorff_of_span_range_eq_top (I : Ideal R) [IsHausdorff I U]
    (f : IntertwiningMap ρ (σ.restrictScalars R)) (hspan : Submodule.span S (Set.range f) = ⊤)
    {n i : ℕ}
    (h : ∀ m : ℕ, (ρ.quotient (I ^ m • ⊤) fun g ↦
      Submodule.smul_top_le_comap_smul_top _ (ρ g)).charFiltration χ n i = ⊤) :
    σ.charFiltration ((Units.map (algebraMap R S : R →* S)).comp χ) n i = ⊤ :=
  charFiltration_eq_top_of_span_range_eq_top f hspan (charFiltration_eq_top_of_isHausdorff I h)

end Span

end Representation
